-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Prologue.Sites
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Ref.Softmax
import Kernels.InklingRelDecode.Proof.Ref.PrologueKit
import Lemmas.V5.Domain.Ops
import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Proof.Ref.Epilogue
import Kernels.InklingRelDecode.Proof.Ref.Mma
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Words
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Kernels.InklingRelDecode.Proof.Common.BarPhasedW
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Kernels.InklingRelDecode.Proof.Common.RoleView.Loader
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.CtaBarrier.CtaBarrierIdSourceCount
import Kernels.InklingRelDecode.Proof.Cert.Shard0
import Lemmas.V5.Cert.ShardLookup
import Lemmas.Step.ExitLast
import Kernels.InklingRelDecode.Proof.Cert.Shard1
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
import Lemmas.V5.Core.Values
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Blk
import Kernels.InklingRelDecode.Proof.Ref.StartupV5
import Lemmas.Isa.Tmpl
import Lemmas.V5.Glue
import Kernels.InklingRelDecode.Proof.Ref.PrologueValsV5
import Lemmas.V5.SiteStep.Sync
import Lemmas.Execution.EventFrameSource
import Kernels.InklingRelDecode.Proof.Common.WorkerRefStep
import Lemmas.Protocol.NamedBarSources
import Lemmas.Step.CtaBarNamed

/-! ## Prologue.BarrierCrossing -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX Control

private def head : Site → Bool
  | .sMax | .ld _ | .el _ | .init _ | .fnc0 | .bar2 => true
  | _ => false

private theorem before (s : Site) : s.pc≤180 → head s := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

theorem crosses_barrier {Q L g d e dn} (step : Control.next Q L g d e=some (some dn))
    (lo : d.site.pc≤180) (hi : 180<dn.site.pc) : d.site=.bar2 := by
  obtain ⟨s,a,b,c,w,v⟩ := d
  have pre := before s lo
  have low : ∀ i, (afterInit i).pc≤180 ∧ (Site.init i).pc≤180 := by decide
  cases s <;> try contradiction
  case sMax => cases step; exfalso; dsimp only at hi; revert hi; decide
  case fnc0 => cases step; exfalso; dsimp only at hi; revert hi; decide
  case bar2 => rfl
  case ld i =>
    fin_cases i <;> simp only [Control.next] at step <;> split at step <;> cases step
    all_goals exfalso; dsimp only at hi; revert hi; decide
  case init i => cases step; exact False.elim ((low i).1.not_gt hi)
  case el i =>
    simp only [Control.next] at step
    split at step <;> try contradiction
    cases step
    split at hi
    · exact False.elim ((low i).2.not_gt hi)
    · exact False.elim ((low i).1.not_gt hi)

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.PacketCrossing -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX Control

@[expose] def packetSite (b : Fin 3) : Option (Fin 4) → Site
  | none => .arr b
  | some j => .ptc b j

private def protects (target s t : Site) : Prop :=
  s.pc≤target.pc → target.pc<t.pc → s=target

private instance (target s t : Site) : Decidable (protects target s t) :=
  inferInstanceAs (Decidable (_ → _ → _))

private def direct (s : Site) (single winner : Bool) : List Site :=
  match s with
  | .bar2 => [.pb 0 0]
  | .pb b 0 => [if single then .arr b else .lb b 0]
  | .pb b 1 => [.psh b]
  | .pb b 2 => [.pel b 1]
  | .pb b 3 => [.pel b 2]
  | .pb b 4 => [.pel b 3]
  | .arr b => [.lb b 0]
  | .lb b 0 => [.pb b 1]
  | .lb b 1 => [.pb b 3]
  | .psh b => [.pel b 0]
  | .pel b j => if winner then [.ptc b j] else []
  | _ => []

private theorem direct_ok (b : Fin 3) (op : Option (Fin 4)) (s : Site) (single winner : Bool)
    (a : op=none → single=true) (p : op.isSome → winner=true) :
    ∀ t ∈ direct s single winner, protects (packetSite b op) s t := by
  have h : (direct s single winner).all (fun t => decide (protects (packetSite b op) s t)) := by
    cases s <;> revert b op single winner
    all_goals repeat' first | decide +kernel | (rename_i i; revert i)
  exact fun t mem => of_decide_eq_true (List.all_eq_true.mp h t mem)

private def after (n : Fin 4) (b : Fin 3) : Fin 4 → Site
  | 0 => .pb b 2
  | 1 => .lb b 1
  | 2 => .pb b 4
  | 3 => if h : b.val+1<3 then
      if (if b.val=0 then n.val≠1 else ¬n.val<3) then .pb ⟨_,h⟩ 0 else .exit
    else .exit

private theorem after_ok (z : Fin 3) (op : Option (Fin 4)) (n : Fin 4) (b : Fin 3) (j : Fin 4)
    (active : z.val<n.val) :
    protects (packetSite z op) (.ptc b j) (after n b j) ∧
      (op=none → protects (packetSite z op) (.pel b j) (after n b j)) := by
  revert z op n b j
  decide +kernel

private theorem after_le (n : Nat) (d : D) (tid : Nat) (b : Fin 3) (j : Fin 4) :
    (afterCopy d tid n b j).pc≤(after ⟨min 3 n,by omega⟩ b j).pc := by
  fin_cases j <;> simp only [afterCopy,after] <;> try rfl
  have one : (min 3 n≠1) ↔ n≠1 := by omega
  have three : (min 3 n<3) ↔ n<3 := by omega
  simp only [one,three]
  split_ifs <;> first | rfl | exact (Site.pc_range _).2

private def packet : Site → Bool
  | .bar2 | .pb .. | .arr .. | .lb .. | .psh .. | .pel .. | .ptc .. => true
  | _ => false

private theorem middle (s : Site) : 180≤s.pc → s.pc≤315 → packet s := by
  cases s <;> repeat' first | decide +kernel | (rename_i i; revert i)

theorem packet_cross {Q L g d e dn} (step : Control.next Q L g d e=some (some dn))
    (z : Fin 3) (op : Option (Fin 4))
    (active : 41<d.site.pc → z.val<preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d)
    (arr : op=none → g%L.block%128=0)
    (copy : op.isSome → g%L.block%128<64 ∧ ∀ mask inst l, e.kind=.elect mask inst l → l=laneOf L g)
    (lo : d.site.pc≤(packetSite z op).pc) (hi : (packetSite z op).pc<dn.site.pc) :
    d.site=packetSite z op := by
  have range : ∀ z op, 180<(packetSite z op).pc ∧ (packetSite z op).pc≤315 := by decide
  obtain ⟨lb,ub⟩ := range z op
  by_cases early : d.site.pc<180
  · have bad := crosses_barrier step (by omega) (by omega)
    rw [bad] at early; exact (Nat.lt_irrefl 180 early).elim
  have mid := middle d.site (by omega) (by omega)
  have act := active (by omega)
  let n := preload Q.splits ((L.ctaidOf (g/L.block)).get .x) d
  have last (b : Fin 3) (j : Fin 4) := after_ok z op ⟨min 3 n,by omega⟩ b j
    (show z.val<min 3 n from by have := z.isLt; change z.val<n at act; omega)
  let single := decide (g%L.block%128=0)
  have single_ok (h : op=none) : single=true := decide_eq_true (arr h)
  obtain ⟨s,f,l,v,w,sh⟩ := d
  change s.pc≤_ at lo
  cases s <;> try contradiction
  case bar2 =>
    simp only [Control.next] at step
    split at step
    · omega
    · cases step
      exact direct_ok z op .bar2 single true single_ok (by simp) _ (by simp [direct]) lo hi
  case pb b i =>
    fin_cases i <;> simp only [Control.next] at step <;> cases step
    all_goals apply direct_ok z op _ single true single_ok (by simp) _ _ lo hi
    all_goals simp [direct,single]
  case arr b =>
    cases step
    exact direct_ok z op (.arr b) single true single_ok (by simp) _ (by simp [direct]) lo hi
  case lb b j =>
    fin_cases j <;> cases step
    all_goals apply direct_ok z op _ single true single_ok (by simp) _ _ lo hi
    all_goals simp [direct]
  case psh b =>
    cases step
    exact direct_ok z op (.psh b) single true single_ok (by simp) _ (by simp [direct]) lo hi
  case ptc b j =>
    cases step
    exact (last b j).1 lo (hi.trans_le (after_le ..))
  case pel b j =>
    simp only [Control.next] at step
    split at step <;> try contradiction
    rename_i mask inst ld kd
    cases step
    split at hi
    · exact direct_ok z op (.pel b j) single true single_ok (by simp) _ (by simp [direct]) lo hi
    · have no : op=none := by
        cases op with
        | none => rfl
        | some i =>
          obtain ⟨tid,win⟩ := copy rfl
          simp [tid,win _ _ _ kd] at *
      exact (last b j).2 no lo (hi.trans_le (after_le ..))

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.QueryAddress -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX.V5.Core (b32)
open PTX PTX.Proof Loader.Word32 Control

set_option maxRecDepth 8192

private theorem swizzle : ∀ t : Fin 256,
    xor32 (andi (shl (W t.val) 4) 2032) (andi (shl (W t.val) 1) 112) = W (Lib.qSwz t.val) ∧
    Lib.qSwz t.val + 16 ≤ 2048 := by decide +kernel

/-- Base of one lane's four consecutive words within the group's query tile. -/
@[expose] def queryAddress (L : Launch) (g : Nat) (i : Fin 8) :=
  L.sharedBase + Lib.qSwz (g%L.block) + (196608 + 2048 * Lib.qGroup i)

theorem queryAddress_range {Q L m} (hp : Pre Q L m) (g : Nat) (i : Fin 8) :
    L.sharedBase+196608 ≤ queryAddress L g i ∧ queryAddress L g i+16 ≤ L.sharedBase+212992 := by
  have ht : g%L.block < 256 := by rw [hp.block]; exact Nat.mod_lt _ (by decide)
  have sw : Lib.qSwz (g%L.block) + 16 ≤ 2048 := (swizzle ⟨_,ht⟩).2
  have gr := Lib.qGroup_lt i i.isLt
  unfold queryAddress
  omega

theorem query_register {Q L m g w d} (hp : Pre Q L m) (i : Fin 8) :
    valueOf Q L g w d (746+5*i.val) = b32 (queryAddress L g i) := by
  have reg : ∀ i : Fin 8, valueOf Q L g w d (746+5*i.val) =
      .bits 32 (addi (queryBase L (g%L.block)) ((196608 + 2048 * Lib.qGroup i : Nat) : Int)) := by
    intro i
    fin_cases i <;> simp only [Lib.qGroup] <;> norm_num1 <;> rfl
  have room := hp.sharedRange
  unfold sharedBytes at room
  have ht : g%L.block < 256 := by rw [hp.block]; exact Nat.mod_lt _ (by decide)
  have sw := swizzle ⟨_,ht⟩
  dsimp only at sw
  have gr := Lib.qGroup_lt i i.isLt
  have bound := (queryAddress_range hp g i).2
  unfold queryAddress at bound ⊢
  rw [reg,queryBase,sw.1,Nat.mod_eq_of_lt (show L.sharedBase < 2^32 by omega),
    add32_W (by omega),addi_W (by omega) (by omega)]
  rfl

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.QueryStoreAt -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

/-- The registers query store `i` writes. -/
@[expose] public def qStoreSrcs (i : Fin 8) : List Opnd :=
  [.reg (747 + 5 * i.val), .reg (748 + 5 * i.val), .reg (749 + 5 * i.val), .reg (750 + 5 * i.val)]

/-- The vector store of the packed words of query store `i`. -/
@[expose] public def qStoreOp (i : Fin 8) : Op := .mem
  { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int .b 32, vec := 4,
    addr := ⟨.reg (746 + 5 * i.val) 32, 0⟩, srcs := qStoreSrcs i }

public theorem qStore_fetch : ∀ i : Fin 8,
    kernel.code[(Site.stq i 0).pc]? = some ⟨none, qStoreOp i⟩ := by
  intro i
  fin_cases i <;> kernel_rfl

/-- **The write of a query store site** is four bytes at its lane's word. -/
public theorem query_store_at {Q L m g w d t ins o e} (hp : Pre Q L m) (i : Fin 8)
    (j : Fin 4) (site : d.site = .stq i j) (ht : Ref.Prologue.AtD Q L g w d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (fire : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ((∃ f, e.kind = .ub f) ∨ ∃ a bs, e.kind = .wr a bs) ∧
      ∀ a bs, e.kind = .wr a bs →
        a.loc = ⟨.shared, g / L.block, queryAddress L g i + 4 * j.val⟩ ∧ a.size = 4 := by
  rw [site] at hc fire
  obtain rfl := Option.some.inj (hc.symm.trans (qStore_fetch i))
  obtain ⟨_,_,sub,_,_,_,_,regs⟩ := ht
  have range := queryAddress_range hp g i
  have room := hp.sharedRange
  change L.sharedBase+213340≤2^18 at room
  have small : queryAddress L g i < 2^32 := by omega
  have found : t.regs (746+5*i.val) = some (b32 (queryAddress L g i)) := by
    obtain ⟨s,a,b,c,e,f⟩ := d
    change s = _ at site
    subst site
    have h := regs.2.2
    rw [Ref.Prologue.rStq] at h
    have eq : Ref.Prologue.qStoreAddr L g i = queryAddress L g i := rfl
    rw [h, Ref.Prologue.u32, eq, Nat.mod_eq_of_lt small]
  generalize Assumptions.all = A at fire
  have shape := V5.Domain.fires_stv32 (A := A) (L := L) (g := g) (pc := (Site.stq i j).pc)
    (e := e) (o := o) (srcs := qStoreSrcs i) (ik := .b) found small (.inr (.inr rfl))
  change t.sub = d.site.sub at sub
  rw [site] at sub
  change t.sub = j.val at sub
  refine ⟨(V5.Domain.fires_stv32_kind (srcs := qStoreSrcs i) (ik := .b) found small
    (.inr (.inr rfl)) fire).symm,
    fun a bs hk => ?_⟩
  obtain ⟨addr,size⟩ := shape fire a bs hk
  rw [sub] at addr
  exact ⟨addr, size⟩

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end

/-! ## Prologue.Export.BarCap -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX

private theorem site_hit (s : Site) : s.pc ∈ Lib.barOneSites ↔ s = .bar18 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem idx_lt (s : Site) : s ≠ .bar18 → s ≠ .exit → allSites.idxOf s < 181 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **A Prologue state's clock against the generations of barrier 1.** -/
public theorem bar_cap (d) :
    Lib.BarCapAt (time d) d.site.pc (publicationPhase d.site) := by
  refine ⟨fun hb => ?_, fun _ => ?_⟩
  · rw [site_hit] at hb
    rw [hb]
    decide
  rw [site_hit]
  obtain ⟨s, a, b, c, w, r⟩ := d
  by_cases h1 : s = .bar18
  · subst h1
    have := last_bar_time a b c w r
    simp [this, publicationPhase, Lib.barCap, Lib.Slots.publish]
  by_cases h2 : s = .exit
  · subst h2
    have ex : allSites.idxOf Site.exit = 182 := by decide +kernel
    have : time (⟨.exit, a, b, c, w, r⟩ : Control.D) = 282 := by
      simp [time, Lib.Slots.prologue, ex]
    simp [this, publicationPhase, Lib.barCap, Lib.Slots.reuse]
  have := idx_lt s h1 h2
  have e : publicationPhase s = 0 := by simp [publicationPhase, h2]
  have c0 : Lib.barCap 0 = 281 := by simp [Lib.barCap, Lib.Slots.publish]
  have t : time (⟨s, a, b, c, w, r⟩ : Control.D) = 100 + allSites.idxOf s := rfl
  simp only [e, c0, t]
  exact ⟨by omega, fun h => absurd h h1, fun _ => by omega⟩

/-- **A Prologue state is later than the generation it has passed.** -/
public theorem bar_low (d) : Lib.BarLow (time d) (publicationPhase d.site) := by
  intro h1 h4
  obtain ⟨s, a, b, c, w, r⟩ := d
  have : s = .exit := by
    by_contra h
    simp [publicationPhase, h] at h1
  subst this
  have ex : allSites.idxOf Site.exit = 182 := by decide +kernel
  simp [time, publicationPhase, Lib.barCap, Lib.Slots.publish, Lib.Slots.prologue, ex]

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end
end

/-! ## Prologue.ValueHist -/

section

public section

/-! # The words and halves along the native prologue value machine

The successor of the native value machine (`Ref.PrologueVals.succ`) keeps the row fact of a
block-table word or is the load of that word, which records it (`pay_succ`). A half of the value
machine is the zero half or a bf16 number, and every half of a group that is on and that the site
has passed is a number (`QHist`): the load of an on group fires, a group before the first load or
between two loads is off. At a store a packed word is the pair of its query elements, or zero
(`qw_word`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Vals
open PTX PTX.Proof Data Ref.Prologue Ref.PrologueVals

/-! ## The row of a block-table word -/

private theorem row_succs : ∀ s, ∀ s' ∈ succs s, ∀ b h,
    Tag.row b h ∈ tags s' → Tag.row b h ∈ tags s ∨ s = .lb b h := by
  intro s
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

private theorem lb_no_row : ∀ b h b' h', Tag.row b h ∉ tags (Site.lb b' h') := by decide +kernel

/-- **The row fact of a successor** is the site's own (the word unchanged), or the site is the
load of the word, and a read event records it. -/
theorem pay_succ {Q : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (h : Ref.PrologueVals.succ Q L g d e = some (some d')) {b : Fin 3} {h' : Fin 2}
    (hr : Tag.row b h' ∈ tags d'.c.site) :
    (Tag.row b h' ∈ tags d.c.site ∧ d'.v.pay b h' = d.v.pay b h') ∨
      (d.c.site = .lb b h' ∧ ∀ a bs, e.kind = .rd a bs → d'.v.pay b h' = loadVal bs) := by
  obtain ⟨c, hn, rfl⟩ := succ_split h
  by_cases hb : Bare d.c.site
  · have := bare_next Q L g hb hn
    simp only [Bare] at this
    rw [this] at hr
    simp at hr
  · obtain ⟨hm, -⟩ := next_succ Q L g hb hn
    rcases row_succs _ _ hm b h' hr with hs | hs
    · left
      refine ⟨hs, ?_⟩
      show (record d e).pay b h' = _
      rw [record_keep (fun b' h'' e => lb_no_row b h' b' h'' (e ▸ hs)) (fun j e => by
        rw [e] at hs; simp [tags, oldTags, pos, qTags, qhs] at hs)]
    · right
      refine ⟨hs, fun a bs hk => ?_⟩
      unfold record
      rw [hs, hk]
      simp

/-! ## The history of the query halves -/

/-- The halves a site has passed: those below a load, all at a store. -/
@[expose] def qpast : Site → Nat
  | .ldq j => j.val
  | .stq _ _ => 64
  | _ => 0

/-- The sites that go to the first query site. -/
@[expose] def entry : Site → Bool
  | .bar2 | .pel _ 3 | .ptc _ 3 => true
  | _ => false

/-- The query sites. -/
@[expose] def isQ : Site → Bool
  | .ldq _ | .stq _ _ => true
  | _ => false

structure QHist (Q : Params) (L : Launch) (g : Nat) (d : D) : Prop where
  half : ∀ j : Fin 64, d.v.q j = .bits 16 0 ∨ ∃ x, d.v.q j = .float .bf16 x
  loaded : ∀ j : Fin 64, j.val < qpast d.c.site → queryOn (g % L.block) (j.val / 16) d.c = true →
    d.v.q j = .float .bf16 (Lib.qElem Q L g j.val)

theorem qHist_init (Q : Params) (L : Launch) (g : Nat) : QHist Q L g {} :=
  ⟨fun _ => .inl rfl, fun _ h _ => absurd h (Nat.not_lt_zero _)⟩

private theorem qpast_qSiteAt {n : Nat} (h : n ≤ 64) : qpast (qSiteAt n) = n := by
  unfold qSiteAt
  split_ifs with h1
  · rfl
  · show 64 = n
    omega

private theorem qpast_succ :
    ∀ s : Site, ∀ s' ∈ succs s, qpast s' = 0 ∨ isQ s = true ∨ entry s = true := by
  intro s
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

private theorem qpast_bare : ∀ s : Site, Bare s → qpast s = 0 := by
  intro s
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

/-- The site after the last copy of block `b`: the next block, or the first query site. -/
private theorem copy3 (c : Control.D) (tid n : Nat) (b : Fin 3) :
    (∃ b' : Fin 3, afterCopy c tid n b 3 = .pb b' 0) ∨
      afterCopy c tid n b 3 = querySite tid c 0 := by
  by_cases h1 : b.val + 1 < 3
  · by_cases h2 : (if b.val = 0 then n ≠ 1 else ¬n < 3)
    · exact .inl ⟨⟨b.val + 1, h1⟩, by simp only [afterCopy, h1, h2, dite_true, ite_true]⟩
    · exact .inr (by simp only [afterCopy, h1, h2, dite_true, ite_false])
  · exact .inr (by simp only [afterCopy, h1, dite_false])

/-- **The first query site** is the first group that is on; the groups before it are off. -/
private theorem entry_off {Q L g} {d c : Control.D} {e : Event}
    (hn : Ref.Prologue.next Q L g d e = some (some c)) (he : entry d.site = true) :
    ∀ n : Fin 64, n.val < qpast c.site → queryOn (g % L.block) (n.val / 16) c = false := by
  have key : qpast c.site = 0 ∨ (c.site = querySite (g % L.block) d 0 ∧
      ∀ n, queryOn (g % L.block) n c = queryOn (g % L.block) n d) := by
    cases hs : d.site <;> simp only [entry, hs, reduceCtorEq] at he
    case bar2 =>
      simp only [Ref.Prologue.next, hs, Option.some.injEq] at hn
      rw [← hn]
      split_ifs
      · exact .inr ⟨rfl, fun _ => rfl⟩
      · exact .inl rfl
    case pel b j =>
      fin_cases j <;> try (simp at he; done)
      simp only [Ref.Prologue.next, hs] at hn
      split at hn
      · obtain rfl := Option.some.inj (Option.some.inj hn)
        split_ifs
        · exact .inl rfl
        · rcases copy3 d (g % L.block) (preload Q.splits ((L.ctaidOf (g / L.block)).get .x) d)
            b with ⟨b', hb'⟩ | hq'
          · exact .inl ((congrArg qpast hb').trans rfl)
          · exact .inr ⟨hq', fun _ => rfl⟩
      · cases hn
    case ptc b j =>
      fin_cases j <;> try (simp at he; done)
      simp only [Ref.Prologue.next, hs, Option.some.injEq] at hn
      rw [← hn]
      rcases copy3 d (g % L.block) (preload Q.splits ((L.ctaidOf (g / L.block)).get .x) d)
        b with ⟨b', hb'⟩ | hq'
      · exact .inl ((congrArg qpast hb').trans rfl)
      · exact .inr ⟨hq', fun _ => rfl⟩
  rcases key with h | ⟨hsite, hq⟩
  · exact fun n hn => absurd (h ▸ hn) (Nat.not_lt_zero _)
  · obtain ⟨hi, h64, -, hs, hoff⟩ := querySite_spec (g % L.block) d 0 (by omega)
    intro n hn
    rw [hq, hoff n (Nat.zero_le _) ?_]
    rw [hsite, hs, qpast_qSiteAt h64] at hn
    exact hn

private theorem isQ_cases : ∀ s, isQ s = true → (∃ j, s = .ldq j) ∨ ∃ i j, s = .stq i j := by
  intro s
  cases s <;> simp [isQ]

private theorem record_q {d : D} {e : Event} (h : ∀ j, d.c.site ≠ .ldq j) :
    (record d e).q = d.v.q := by
  unfold record
  split
  · rfl
  · rename_i heq _
    exact absurd heq (h _)
  · rfl

/-- **The history of the halves is kept by a step.** A query load returns a number. -/
theorem qHist_next {Q L g} {d d' : D} {e : Event}
    (h : Ref.PrologueVals.succ Q L g d e = some (some d')) (hd : QHist Q L g d)
    (rd : ∀ j, d.c.site = .ldq j →
      ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok (.float .bf16 (Lib.qElem Q L g j.val))) :
    QHist Q L g d' := by
  obtain ⟨c, hn, rfl⟩ := succ_split h
  by_cases hq : ∃ j, d.c.site = .ldq j
  · obtain ⟨j, hs⟩ := hq
    obtain ⟨a, bs, hk, hx⟩ := rd j hs
    have hrec : record d e =
        ⟨d.v.pay, Function.update d.v.q j (.float .bf16 (Lib.qElem Q L g j.val))⟩ := by
      have : loadVal bs = .float .bf16 (Lib.qElem Q L g j.val) := by
        simp [loadVal, hx, Except.toOption]
      simp [record, hs, hk, this]
    have hcc : c = {d.c with site := afterQuery d.c (g % L.block) j} := by
      simp only [Ref.Prologue.next, hs, Option.some.injEq] at hn
      exact hn.symm
    obtain ⟨hi, h64, hjh, hsite, hoff⟩ := after_site d.c (g % L.block) j
    have hc' : c.site = qSiteAt hi := by rw [hcc]; exact hsite
    rw [hrec]
    refine ⟨fun k => ?_, fun k hk1 hk2 => ?_⟩
    · by_cases hk : k = j
      · subst hk
        exact .inr ⟨Lib.qElem Q L g k.val, by simp⟩
      · simpa [Function.update, hk] using hd.half k
    · change k.val < qpast c.site at hk1
      rw [hc', qpast_qSiteAt h64] at hk1
      by_cases hkj : k = j
      · subst hkj
        simp
      · have ne : j.val ≠ k.val := fun e => hkj (Fin.ext e.symm)
        by_cases hlt : k.val < j.val
        · have hy := hd.loaded k (by rw [hs]; exact hlt) (by rw [hcc] at hk2; exact hk2)
          simpa [Function.update, hkj] using hy
        · have := hoff k.val (by omega) hk1
          have hk2' : queryOn (g % L.block) (k.val / 16) d.c = true := by
            rw [hcc] at hk2
            exact hk2
          rw [this] at hk2'
          exact absurd hk2' (by simp)
  · have hnl : ∀ j, d.c.site ≠ .ldq j := fun j e => hq ⟨j, e⟩
    have hv : (record d e).q = d.v.q := record_q hnl
    refine ⟨fun k => ?_, fun k hk1 hk2 => ?_⟩
    · exact hv ▸ hd.half k
    · show (record d e).q k = _
      rw [hv]
      by_cases hst : ∃ i j, d.c.site = .stq i j
      · obtain ⟨i, j, hs⟩ := hst
        have hcc : c = {d.c with site := Ref.Prologue.afterStore i j} := by
          simp only [Ref.Prologue.next, hs, Option.some.injEq] at hn
          exact hn.symm
        exact hd.loaded k (by rw [hs]; exact k.isLt) (by rw [hcc] at hk2; exact hk2)
      · exfalso
        by_cases hb : Bare d.c.site
        · have := qpast_bare _ (bare_next Q L g hb hn)
          change k.val < qpast c.site at hk1
          omega
        · obtain ⟨hm, -⟩ := next_succ Q L g hb hn
          rcases qpast_succ _ _ hm with h0 | hQ | he
          · change k.val < qpast c.site at hk1
            omega
          · rcases isQ_cases _ hQ with ⟨j, hj⟩ | ⟨i, j, hj⟩
            · exact hnl j hj
            · exact hst ⟨i, j, hj⟩
          · have := entry_off hn he k hk1
            rw [this] at hk2
            exact absurd hk2 (by simp)

/-- **A packed word of a query store** is the pair of the two query elements it packs when its
group is on (the halves of a pair are in one group), and zero otherwise. -/
theorem qw_word {Q L g} {d : D} (hd : QHist Q L g d) {i : Fin 8} {j : Fin 4}
    (hs : d.c.site = .stq i j) (k : Fin 4) :
    (queryOn (g % L.block) (i.val / 2) d.c = true ∧ tval Q L g d (.qw i k) =
      .pair (.float .bf16 (Lib.qElem Q L g (8 * i.val + 2 * k.val)))
        (.float .bf16 (Lib.qElem Q L g (8 * i.val + 2 * k.val + 1)))) ∨
    (queryOn (g % L.block) (i.val / 2) d.c = false ∧ tval Q L g d (.qw i k) = .bits 32 0) := by
  have h0 := i.isLt
  have h1 := k.isLt
  have g1 : (8 * i.val + 2 * k.val + 1) / 16 = (8 * i.val + 2 * k.val) / 16 := by omega
  have g2 : (8 * i.val + 2 * k.val) / 16 = i.val / 2 := by omega
  have lt : ∀ n : Fin 64, n.val < qpast d.c.site := fun n => by rw [hs]; exact n.isLt
  simp only [tval, qv, g1, g2]
  by_cases on : queryOn (g % L.block) (i.val / 2) d.c = true
  · have hx := hd.loaded ⟨8 * i.val + 2 * k.val, by omega⟩ (lt _) (g2 ▸ on)
    have hy := hd.loaded ⟨8 * i.val + 2 * k.val + 1, by omega⟩ (lt _) (g1 ▸ g2 ▸ on)
    refine .inl ⟨on, ?_⟩
    simp only [on, ↓reduceIte, hx, hy]
    rfl
  · refine .inr ⟨Bool.eq_false_iff.mpr on, ?_⟩
    simp only [on, joinValue]
    rfl

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Vals

end
end

/-! ## Prologue.ValueEvent -/

section

public section

/-! # The value state of the prologue along a trace

The prologue's native value slot records the result of each load. A followed control state
has a value state by `lateThread_stepMap`. The event proof reads the value state with
`proD_event`, and `proD_induct` proves invariants along the lane. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat}

abbrev proValState (w : Value) (d : Prologue.Data.D) (n : Cls → Nat) :
    (lateThread Q L g).D :=
  (.inr ⟨.inl (.prologue w), .inl d⟩, n)

private theorem pro_value_state {X : Execution} {k : Nat} {c : (thread Q L g).D}
    (h : V5.Frame.stateAt (thread Q L) X g k = some (some c)) :
    ∃ s, V5.Frame.stateAt (lateThread Q L) X g k = some (some s) ∧ lateErase Q L g s = c := by
  have hm := Frame5.stateAt_map (lateThread_stepMap (Q := Q) (L := L)) X g k
  rw [h] at hm
  rcases hs : V5.Frame.stateAt (lateThread Q L) X g k with _ | _ | s
  · rw [hs] at hm
    cases hm
  · rw [hs] at hm
    cases hm
  · rw [hs] at hm
    exact ⟨s, rfl, Option.some.inj (Option.some.inj hm)⟩

public theorem proD_shape {s : (lateThread Q L g).D} {w : Value} {c : Prologue.Control.D}
    {n : Cls → Nat} (h : lateErase Q L g s = proState w c n) :
    ∃ d : Prologue.Data.D, d.c = c ∧ s = proValState w d n := by
  obtain ⟨a, m⟩ := s
  rcases a with b | ⟨j | r, x⟩
  · cases h
  · cases j with
    | dispatch w' x' => cases h
    | prologue w' =>
      rcases x with d | ⟨en, y⟩
      · cases h
        exact ⟨d, rfl, rfl⟩
      · rcases y with y | ⟨u, y⟩ <;> cases h
  · cases h

/-- **The value state at an event of the prologue**, with its concrete state and the fired
event (as `prologue_event5` for the control machine). -/
public theorem proD_event {m : Mem0} {X : Execution} {k : Nat} {ev : Event} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some ev)
    (hu : ∀ f, ev.kind ≠ .ub f) (lo : 27 < ev.pc) (hi : ev.pc < 574) :
    ∃ (w : Value) (d : Prologue.Data.D) (n : Cls → Nat) (t : TState) (ins : Instr)
      (u : Option TState),
      V5.Frame.stateAt (lateThread Q L) X g k = some (some (proValState w d n)) ∧
      (Ref.PrologueVals.machine Q L g w).AtD d t ∧ ev.pc = d.c.site.pc ∧
      kernel.code[d.c.site.pc]? = some ins ∧
      Fires d.c.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨c0, hc0, -⟩ := Frame5.good_stateU (J := fun _ _ => True)
    (fun g hg => thread_sound hp hg) hX he (fun _ f h => hu f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  obtain ⟨s, hs, hse⟩ := pro_value_state hc0
  have pc := Frame5.event_pcU (fun g h => thread_sound hp h) hX he hc0 hu
  obtain ⟨w, c, n, rfl⟩ := (pc ▸ state_role c0).prologue lo hi
  obtain ⟨d, rfl, rfl⟩ := proD_shape hse
  obtain ⟨t, ins, o, ht, -, hc, fire⟩ :=
    Frame5.fired_siteU (fun g h => lateThread_sound hp h) hX he hs hu
  exact ⟨w, d, n, t, ins, o, hs, ht, pc, hc, fire⟩

public theorem proD_pred {s : (lateThread Q L g).D} {e : Event} {w : Value} {d : Prologue.Data.D}
    {n : Cls → Nat}
    (hs : (lateThread Q L g).next s e = some (some (proValState w d n))) :
    d = {} ∨ ∃ old cnt, s = proValState w old cnt ∧
      Ref.PrologueVals.succ Q L g old e = some (some d) := by
  obtain ⟨a, -⟩ := V5.SiteMachine.counted_next_some
    (C := V5.SiteMachine.branch (Ref.Startup.machine Q L g).toDeferred (lateFragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g))) (d := s.1) (n := s.2) hs
  obtain ⟨s, cnt⟩ := s
  rcases s with start | ⟨r, old⟩
  · change (Startup.succ L g start e).map _ = _ at a
    rcases hn : Startup.succ L g start e with _ | _ | t <;> rw [hn] at a <;> try solve | cases a
    simp only [Option.map_some, Option.some.injEq] at a
    obtain ⟨site, tm, x, word⟩ := t
    cases site <;> try contradiction
    rename_i entry
    cases entry <;> cases a
    exact .inl rfl
  change ((lateFragV Q L g r).next old e).map _ = _ at a
  rcases hn : (lateFragV Q L g r).next old e with _ | _ | t <;>
    rw [hn] at a <;> try solve | cases a
  simp only [Option.map_some, Option.some.injEq] at a
  cases a
  rcases old with old | ⟨ent, old⟩
  · change (Ref.PrologueVals.succ Q L g old e).map _ = _ at hn
    rcases hv : Ref.PrologueVals.succ Q L g old e with _ | _ | dn <;> rw [hv] at hn <;>
      try solve | cases hn
    simp only [Option.map_some] at hn
    unfold V5.SiteMachine.enter at hn
    split at hn <;> cases hn
    exact .inr ⟨old, cnt, rfl, hv⟩
  · change ((softValCode5 ent L g).next old e).map _ = _ at hn
    rcases hv : (softValCode5 ent L g).next old e with _ | _ | dn <;> rw [hv] at hn <;> cases hn


/-- **An invariant along the value states of the prologue**: it holds at the initial state, and a
state that has it keeps it over every event that is not undefined behavior. -/
public theorem proD_induct {X : Execution} (I : Nat → Prologue.Data.D → Prop)
    (init : ∀ k, I k {})
    (step : ∀ k e (w : Value) old (cnt : Cls → Nat) d', X.get (g, k) = some e →
      (∀ f, e.kind ≠ .ub f) →
      V5.Frame.stateAt (lateThread Q L) X g k = some (some (proValState w old cnt)) → I k old →
      Ref.PrologueVals.succ Q L g old e = some (some d') → I (k + 1) d')
    {k : Nat} {w : Value} {d : Prologue.Data.D} {n : Cls → Nat} (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (lateThread Q L) X g k = some (some (proValState w d n)))
    (nub : Frame5.NoUbBefore X g k) : I k d := by
  have key := Frame5.stateAt_inv (C := lateThread Q L) (X := X) (g := g)
    (fun k s => ∀ w d n, s = proValState w d n → Frame5.NoUbBefore X g k → I k d)
    (by
      intro w d n e
      have h := congrArg Prod.fst e
      simp [V5.SiteMachine.branch, V5.SiteMachine.enter, T5.gatedExit, enterOf_init] at h)
    (by
      intro k e s s' he hs IH hn w' d' n' rfl nub'
      rcases proD_pred hn with rfl | ⟨old, cnt, rfl, hv⟩
      · exact init _
      · have he' : X.get (g, k) = some e := he
        exact step k e w' old cnt d' he' (nub' k (by omega) e he') hs
          (IH w' old cnt rfl fun j hj => nub' j (by omega)) hv) k _ hk hs
  exact key w d n rfl nub

end PTX.Kernels.InklingRelDecode.Proof.Prologue

end
end

/-! ## Prologue.Export.BlockAddress -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX.V5.Core (b32 b64)
open PTX PTX.Proof Control

private theorem lb_site (s : Site) :
    (s.pc = 197 ∨ s.pc = 220 ∨ s.pc = 241 ∨ s.pc = 262 ∨ s.pc = 283 ∨ s.pc = 304) →
    ∃ b h, s = .lb b h := by
  cases s <;> decide +revert

private theorem load_shape_BlockAddress : ∀ (b : Fin 3) (h : Fin 2),
    Lib.globalLoad (Site.lb b h).pc (2071 + 2 * b.val + h.val) 32 = true := by decide +kernel

private theorem blk_eq (Q : Params) (L : Launch) (g : Nat) (b : Fin 3) (h : Fin 2) :
    Ref.Prologue.blkAddr Q L g b h = blockPtr Q ((L.ctaidOf (g / L.block)).get .z % 2 ^ 32)
      ((L.ctaidOf (g / L.block)).get .x) b.val h.val := by
  have e1 : Ref.Prologue.btRowN Q L g = btRow Q ((L.ctaidOf (g / L.block)).get .z % 2 ^ 32) :=
    rfl
  have e2 : ∀ b : Fin 3, Ref.Prologue.blkIdx Q L g b =
      blkIx (blkOff Q ((L.ctaidOf (g / L.block)).get .x) b.val) := by
    intro b; fin_cases b <;> rfl
  have e3 : ∀ n, Ref.Prologue.sx n = Lib.sx n := fun _ => rfl
  fin_cases h
  · show Ref.Prologue.sx _ * 4 + _ = _
    rw [e1, e2, e3]; simp [blockPtr]
  · show Ref.Prologue.sx _ * 4 + _ + 4 = _
    rw [e1, e2, e3]; simp [blockPtr]

/-- The pc of the block-table load of block `b`, half `h`. -/
@[expose] public def lbPcAt (b h : Nat) : Nat :=
  ([[197, 220], [241, 262], [283, 304]].getD b []).getD h 0

/-- A block-table load reads the four bytes of the table entry of a slab of its request. -/
public theorem block_read {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : Occurs L X g k ⟨pc,.rd a bs⟩)
    (site : pc = 197 ∨ pc = 220 ∨ pc = 241 ∨ pc = 262 ∨ pc = 283 ∨ pc = 304) :
    ∃ s < 2 * Q.blocks ((L.ctaidOf (g / L.block)).get .z), a.loc = ⟨.global, 0, Q.btBase +
      4 * (((L.ctaidOf (g / L.block)).get .z) * Q.strideBt + s)⟩ ∧ a.size = 4 ∧
      ∀ (b : Fin 3) (h : Fin 2), pc = lbPcAt b.val h.val →
        s = 2 * ((L.ctaidOf (g / L.block)).get .x + b.val * Q.splits) + h.val := by
  have hg := he.lt hX
  obtain ⟨w,d,t,ins,u,ht,_,pce,hc,fire,_,hist⟩ :=
    Common.RoleView.prologue_occ_view5 hp hX hf he (by simp)
    (by change 27 < pc; omega) (by change pc < 574; omega)
  have pc' : pc = d.site.pc := pce
  subst pc'
  obtain ⟨b,h,hs⟩ := lb_site d.site site
  have gl := load_shape_BlockAddress b h
  obtain ⟨_,_,sub,_,_,_,_,regs⟩ := ht
  have hsub : t.sub = 0 := by change t.sub = d.site.sub at sub; rw [hs] at sub; exact sub
  have reg : t.regs (2071 + 2 * b.val + h.val) =
      some (b64 (Ref.Prologue.blkAddr Q L g b h)) := by
    obtain ⟨s0,a0,b0,c0,e0,f0⟩ := d
    change s0 = _ at hs
    subst hs
    have key := regs.2.2.2.2.2 (.blk b h) (by fin_cases b <;> fin_cases h <;> rfl)
    rw [Ref.Prologue.AKey.reg, Ref.Prologue.rBlk] at key
    exact key
  let req := (L.ctaidOf (g/L.block)).get .z
  let split := (L.ctaidOf (g/L.block)).get .x
  obtain ⟨hx,_,hr⟩ := Lib.coordinate_bounds hp hg
  change split < Q.splits at hx
  change req < Q.b at hr
  have hb32 := hp.bRange
  rw [blk_eq] at reg
  replace reg : t.regs (2071 + 2 * b.val + h.val) =
      some (u64 (blockPtr Q (req % 2 ^ 32) split b.val h.val)) := by
    rw [reg]
    simp only [u64, b64, Option.some.injEq, Value.bits.injEq, true_and]
    apply BitVec.eq_of_toNat_eq
    simp [req, split]
  have hreq : req % 2 ^ 32 = req := Nat.mod_eq_of_lt (by omega)
  rw [hreq] at reg
  have lo : 41 < d.site.pc := by rw [hs]; fin_cases b <;> fin_cases h <;> decide
  have gate := hist.block b (by rw [hs]; rfl)
  have eq := preload_count hp hg (hist.known.first (by omega)) (hist.known.last (by omega))
    (hist.known.seq lo)
  have inc : b.val < Q.numIters req split := by
    have c : Iface.preloadCount Q L (g/L.block) ≤ Q.numIters req split := by
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    have := b.isLt
    omega
  have hlt := Lib.blk_lt (by omega) inc
  have hs2 : 2 * (split + b.val * Q.splits) + h.val < 2 * Q.blocks req := by
    have := h.isLt; omega
  have hidx := hp.btIndexRange req hr _ hs2
  have eqp := block_ptr_eq (hp.seqRange req hr) (b.isLt) (h.isLt) hlt (by omega)
  rw [eqp] at reg
  have gl' : Lib.globalLoad d.site.pc (2071 + 2 * b.val + h.val) 32 = true := by
    rw [hs]; exact gl
  have rd : ∀ j < 4, Q.reads (Q.btBase + 4 * (req * Q.strideBt +
      (2 * (split + b.val * Q.splits) + h.val)) + j) := fun j hj =>
    .inr (.inr (.inr (.inr (.inr ⟨req, hr, _, hs2, j, hj, rfl⟩))))
  have bound := hp.readsRange _ (rd 0 (by omega))
  rw [Nat.add_zero] at bound
  have bmod := Nat.mod_eq_of_lt bound
  obtain ⟨loc, size⟩ := Lib.global_load_loc hc gl' hsub
    (x := (Q.btBase + 4 * (req * Q.strideBt + (2 * (split + b.val * Q.splits) + h.val))) % 2 ^ 64)
    (by simpa [u64, b64, V5.Core.b64] using reg) (Nat.mod_lt _ (by norm_num)) fire rfl
  rw [bmod] at loc
  refine ⟨_, hs2, loc, by simpa using size, fun b' h' hpc => ?_⟩
  have hb : b' = b ∧ h' = h := by
    rw [hs] at hpc
    revert hpc
    fin_cases b <;> fin_cases h <;> fin_cases b' <;> fin_cases h' <;> decide
  obtain ⟨rfl, rfl⟩ := hb
  rfl

/-- A block-table load reads input bytes. -/
public theorem block_address {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : Occurs L X g k ⟨pc,.rd a bs⟩)
    (site : pc = 197 ∨ pc = 220 ∨ pc = 241 ∨ pc = 262 ∨ pc = 283 ∨ pc = 304) :
    Iface.InputAcc Q a := by
  obtain ⟨s, hs, loc, size, -⟩ := block_read hp hX hf he site
  have hr := (Lib.coordinate_bounds hp (he.lt hX)).2.2
  refine ⟨by rw [loc], by rw [loc], fun j hj => ?_⟩
  rw [loc]
  exact .inr (.inr (.inr (.inr (.inr ⟨_, hr, s, hs, j, by omega, rfl⟩))))

/-- **A block-table load returns the page of an existing slab of its request.** -/
public theorem block_page {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.rd a bs⟩)
    (site : pc = 197 ∨ pc = 220 ∨ pc = 241 ∨ pc = 262 ∨ pc = 283 ∨ pc = 304) :
    ∃ s < 2 * Q.blocks ((L.ctaidOf (g / L.block)).get .z),
      rebuild 3 bs = .ok (b32 (Q.page ((L.ctaidOf (g / L.block)).get .z) s)) ∧
      ∀ (b : Fin 3) (h : Fin 2), pc = lbPcAt b.val h.val →
        s = 2 * ((L.ctaidOf (g / L.block)).get .x + b.val * Q.splits) + h.val := by
  obtain ⟨s, hs, loc, size, eq⟩ := block_read hp hX hf (.inl he) site
  have hz := (Lib.coordinate_bounds hp (V5.Frame.lt_of_get hX he)).2.2
  refine ⟨s, hs, ?_, eq⟩
  have ro := LaunchReads.of_forall (hX.asm _ (show Assumptions.inputReadOnly ∈
    Assumptions.all by simp [Assumptions.all]))
  refine LaunchReads.value (v := b32 (Q.page ((L.ctaidOf (g / L.block)).get .z) s)) hX ro he
    (by rcases site with h | h | h | h | h | h <;> rw [h] <;> decide) (by rw [size]; rfl)
    (fun _ _ => trivial) (fun j hj => ?_) (by decide : 0 < 4) rfl
  rw [loc]
  change m ⟨.global, 0, _ + j⟩ = _
  exact hp.btInput _ hz s hs j hj

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.CollLast -/

section

public section

/-! # What follows a blocking event of the prologue

A blocking event of the prologue is followed by a state at no collective, except the five
barriers of each preload block, whose successors are the block's shuffle and elections. The
machine does not stop after them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem blk_sites : ∀ s : Prologue.Site, s ≠ .exit → s.pc ∈ Lib.blockPcs →
    s = .sMax ∨ s = .bar2 ∨ (∃ b j, s = .pb b j) ∨ s = .bar18 := by
  intro s
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem query_site (tid : Nat) (d : Prologue.Control.D) (n : Nat) :
    isWarpAt (Prologue.Control.querySite tid d n).pc = false := by
  unfold Prologue.Control.querySite
  repeat' split
  all_goals decide +kernel

private theorem next_block {Q L g} (d : Prologue.Control.D) (e : Event) (hx : d.site ≠ .exit)
    (hb : d.site.pc ∈ Lib.blockPcs) :
    ∃ d', Prologue.Control.next Q L g d e = some (some d') ∧
      (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs) := by
  rcases blk_sites _ hx hb with h | h | ⟨b, j, h⟩ | h <;> simp only [h, Prologue.Control.next]
  · exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
  · split
    · exact ⟨_, rfl, fun h => absurd h (by simp [query_site])⟩
    · exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
  · fin_cases b <;> fin_cases j <;> dsimp only
    all_goals first
      | exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
      | (split <;> exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩)
  · exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩

public theorem block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 27 ≤ e.pc ∧ e.pc < 574) (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e :=
  Common.RoleView.prologue_block hp hX hf he hu nu hr hb
    (fun d hx hpc => next_block d e hx (hpc ▸ hb))

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end
end

/-! ## Prologue.Export.CopyFoot -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.Proof

private def sites : List Nat := [211,217,226,231,253,259,268,273,295,301,310,315]

private theorem issue_site (s : Site) : s.pc ∈ sites → ∃ b j, s=.ptc b j := by
  cases s <;> first | exact fun _ => ⟨_,_,rfl⟩ |
    (repeat' first | decide +kernel | (rename_i j; revert j))

private theorem preload_core {Q L m X g k pc addr sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨pc,.tensorIssue addr sp⟩)
    (site : pc ∈ [211,217,226,231,253,259,268,273,295,301,310,315]) :
    (⟨sp.outer,sp.descriptor⟩ : (n : Nat) × TensorDescriptor.Descriptor n) =
      ⟨1,mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩ ∧
    (∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
      L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+196608) ∧
    ∃ b : Fin 3, sp.mbar=Iface.kvReadyLoc L (g/L.block) b ∧
      ∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
        l.cta=g/L.block ∧ Iface.InSlot L b.val l.addr := by
  have region : 27<pc ∧ pc<574 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at site
    omega
  obtain ⟨w, d, hs, pos⟩ := Common.RoleView.atPrologue_of_pc hp hX he (by simp) region.1 region.2
  change pc=d.site.pc at pos
  change pc ∈ sites at site
  obtain ⟨b,j,kind⟩ := issue_site d.site (pos ▸ site)
  obtain ⟨-, _, _, _, hat, fetch, step⟩ := Common.RoleView.atPrologue_fired5 hp hX hs he (by simp)
  obtain ⟨_,_,kd,bar,_⟩ := copy_shape hp hat b j kind fetch step rfl
  obtain ⟨-,rfl⟩ := Kind.tensorIssue.inj kd
  obtain ⟨desc,foot,slot,_⟩ := preload_footprint hp hat b j kind fetch step rfl
  exact ⟨desc,foot,b,bar,slot⟩

/-- Every byte of a prologue preload is below the query tile, before either
publication is consumed and independently of all tensor source coordinates. -/
public theorem preload_map {Q L m X g k pc addr sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨pc,.tensorIssue addr sp⟩)
    (site : pc ∈ [211,217,226,231,253,259,268,273,295,301,310,315]) :
    (⟨sp.outer,sp.descriptor⟩ : (n : Nat) × TensorDescriptor.Descriptor n) =
      ⟨1,mapKv Q.kvBase Q.slotStride Q.rows Q.kvClass⟩ ∧
    ∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
    L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+196608 := by
  obtain ⟨desc,foot,_⟩ := preload_core hp hX he site
  exact ⟨desc,foot⟩

/-- **A prologue preload lands in one ring slot**: the copy of a preload site on the ready
barrier of slot `b` of its CTA writes only bytes of that CTA's slot `b`. -/
public theorem preload_dest {Q L m X g k pc addr sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨pc,.tensorIssue addr sp⟩)
    (site : pc ∈ [211,217,226,231,253,259,268,273,295,301,310,315]) :
    ∃ b : Fin 3, sp.mbar=Iface.kvReadyLoc L (g/L.block) b ∧
      ∀ {x y z l}, TensorCopy.writeLoc sp x y z=some l →
        l.cta=g/L.block ∧ Iface.InSlot L b.val l.addr := by
  obtain ⟨_,_,dest⟩ := preload_core hp hX he site
  exact dest

public theorem preload_byte {Q L m X g k pc addr sp x y z l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨pc,.tensorIssue addr sp⟩)
    (site : pc ∈ [211,217,226,231,253,259,268,273,295,301,310,315])
    (byte : TensorCopy.writeLoc sp x y z=some l) :
    L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+196608 :=
  (preload_map hp hX he site).2 byte

/-- **A preload copy site is visited once per thread**: no earlier event of the thread is at
the copy's position. -/
public theorem preload_fresh {Q L m X g k pc addr sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tensorIssue addr sp⟩) (site : pc ∈ Iface.preloadSites) :
    ((X.tr g).take k).countP (fun e => e.pc==pc)=0 := by
  have hg := V5.Frame.lt_of_get hX he
  have region : 27<pc ∧ pc<574 := by
    simp only [Iface.preloadSites,List.mem_cons,List.not_mem_nil,or_false] at site
    omega
  obtain ⟨w, d, hs, pos⟩ := Common.RoleView.atPrologue_of_pc hp hX he (by simp) region.1 region.2
  change pc=d.site.pc at pos
  change pc ∈ sites at site
  obtain ⟨b,j,kind⟩ := issue_site d.site (pos ▸ site)
  obtain ⟨-, hist⟩ :=
    Common.RoleView.atPrologue_history hp hX hf hg (Frame5.noUbBefore_of_get hX he) hs
  have bounds : ∀ b j, 130≤ptcPc b j ∧ ptcPc b j≤315 := by decide +kernel
  have fresh := hist.visits.fresh (ptcPc b j) (bounds b j).1 (bounds b j).2 (by rw [kind]; rfl)
  have : pc=ptcPc b j := by rw [pos,kind]; rfl
  subst this
  exact fresh

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.Init -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 Control

private theorem crossed_Init {Q L X g w k d} (j : Fin 12) (warp : g%L.block<32)
    (wins : ElectLead L g (X.tr g)) (bound : k≤(X.tr g).length)
    (state : Common.RoleView.AtPrologue Q L X g k w d) (later : initPc j<d.site.pc) :
    ∃ u s, u<k ∧ Common.RoleView.AtPrologue Q L X g u w s ∧ s.site=.init j := by
  induction k using Nat.strong_induction_on generalizing d with
  | h k ih =>
    have ne : d≠{} := by
      rintro rfl
      exact (by decide : ∀ j : Fin 12, ¬initPc j<27) j later
    obtain ⟨u,old,ev,eq,prev,get,step⟩ := Common.RoleView.atPrologue_prev bound ne state
    by_cases lo : old.site.pc ≤ initPc j
    · exact ⟨_,_,by omega,prev,crosses_init step (wins ev (List.mem_of_getElem? get))
        warp j lo later⟩
    · obtain ⟨v,s,hv,hs,site⟩ := ih u (by omega) (by omega) prev (by omega)
      exact ⟨v,s,by omega,hs,site⟩

/-- Each initializer has already fired when the elected warp-zero lane reaches a
nonfaulting event at or after the Prologue's publishing barrier at 180. -/
public theorem initialized {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ev)
    (nu : ∀ f, ev.kind≠.ub f) (lo : 180≤ev.pc) (hi : ev.pc<574)
    (warp : g%L.block<32) (wins : ElectLead L g (X.tr g)) (j : Fin 12) :
    ∃ u<k, X.get (g,u)=some ⟨134+4*j.val,.mbInit (MbarRow.loc L g (MbarRow.initOffset j)) 1⟩ := by
  obtain ⟨w, d, hs, pc⟩ := Common.RoleView.atPrologue_of_pc hp hX he nu (by omega) hi
  have len := (List.getElem?_eq_some_iff.mp he).1
  change k<(X.tr g).length at len
  change ev.pc=d.site.pc at pc
  have bound := (by decide : ∀ j : Fin 12, initPc j<180) j
  obtain ⟨u,s,uk,prev,init⟩ := crossed_Init j warp wins len.le hs (by omega)
  have get := List.getElem?_eq_getElem (l := X.tr g) (i := u) (by omega)
  have clean := noUbBefore_of_get hX he u uk _ get
  obtain ⟨pos, t, ins, o, hat, code, fire⟩ :=
    Common.RoleView.atPrologue_fired5 hp hX prev get clean
  have kind := Prologue.init_shape hp hat j init code fire
  change (X.tr g)[u].pc=s.site.pc at pos
  rw [init] at pos
  have eq : (X.tr g)[u]=⟨134+4*j.val,.mbInit (MbarRow.loc L g (MbarRow.initOffset j)) 1⟩ :=
    by generalize (X.tr g)[u]=v at pos kind ⊢; cases v; congr 1
  exact ⟨u,uk,get.trans (congrArg some eq)⟩

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.Mbar -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX Control MbarRow

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event} {l : Loc}

private noncomputable def counts (L : Launch) (X : Execution) (g k : Nat) :=
  Common.RoleView.proTraceCounts L g ((X.tr g).take k)

private theorem observed (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (he : X.get (g,k)=some e) (lo : 27≤e.pc) (hi : e.pc<574)
    (hm : RowCert.MbarOf e l) :
    ∃ d, g%L.block<128 ∧ Inv (g%L.block) d ∧ e.pc=d.site.pc ∧
      History Q L g d (counts L X g k) ∧ Use L g d.site e l := by
  obtain ⟨s,mem,pos,_⟩ := RowCert.region_source prologue_sites hX he hm lo hi
  have lob : ∀ s ∈ prologueSites, 27<s.pc := by decide
  have nonub : ∀ f, e.kind≠.ub f := by
    have := RowCert.objectKind hm
    intro f h; rw [h] at this; exact this.elim
  obtain ⟨w,d,t,ins,u,ht,inv,pc,hc,fire,warp,hist⟩ :=
    Common.RoleView.prologue_event_view5 hp hX hf he nonub (pos ▸ lob s mem) hi
  exact ⟨_,warp,inv,pc,hist,Prologue.use_of_fires hp hX he hm ht pc hi hc fire⟩

private theorem vote {p : Nat} (hX : Consistent L kernel Assumptions.all m X)
    (h : 0<(counts L X g k).vote p) :
    ∃ j inst, j<k ∧ X.get (g,j)=some ⟨p,.elect 4294967295 inst (laneOf L g)⟩ := by
  obtain ⟨⟨pc,kd⟩,mem,won⟩ := List.countP_pos_iff.mp h
  obtain ⟨whereAt,leader⟩ := Bool.and_eq_true_iff.mp won
  obtain rfl := beq_iff_eq.mp whereAt
  cases kd <;> try contradiction
  rename_i mask inst leaderId
  obtain rfl := beq_iff_eq.mp leader
  obtain ⟨j,hj,atJ⟩ := List.getElem_of_mem mem
  have len := List.length_take (l := X.tr g) (i := k)
  have lt : j<k := by omega
  have get : X.get (g,j)=some ⟨pc,.elect mask inst (laneOf L g)⟩ := by
    change (X.tr g)[j]?=_
    rw [←List.getElem?_take_of_lt lt,List.getElem?_eq_getElem hj,atJ]
  have full := Lib.elect_full hX (e := (g,j)) get
  exact ⟨j,inst,lt,full ▸ get⟩

private theorem selected {d b} (hp : Pre Q L m) (hg : g<L.threads)
    (hist : History Q L g d (counts L X g k)) (block : d.site.block=some b) (lo : 41<d.site.pc) :
    b.val<Iface.preloadCount Q L (g/L.block) := by
  have h := hist.block b block
  have eq := preload_count hp hg (hist.known.first (by omega)) (hist.known.last (by omega))
    (hist.known.seq lo)
  rw [←eq]; omega

private theorem copy_elected {d b j} (hX : Consistent L kernel Assumptions.all m X)
    (hist : History Q L g d (counts L X g k)) (hs : d.site=.ptc b j) :
    Elected ((X.tr g).take k) (laneOf L g) := by
  obtain ⟨i,inst,lt,he⟩ := vote hX (hist.won (pelPc b j) (by rw [hs]; rfl))
  have mem : ((X.tr g).take k)[i]? = some ⟨pelPc b j,.elect 4294967295 inst (laneOf L g)⟩ := by
    rw [List.getElem?_take_of_lt lt]; exact he
  exact ⟨_,List.mem_of_getElem? mem,_,_,rfl⟩

private theorem preload (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : Iface.KvPreload Q L X := by
  constructor
  · intro g k pc c b tx n rel sc lo hi get
    obtain ⟨d,warp,inv,pos,hist,use⟩ :=
      observed hp hX hf get lo hi (l := Iface.kvReadyLoc L c b) rfl
    cases use with
    | init _ _ _ kd => cases kd
    | copy _ _ _ _ kd => obtain ⟨_,_,kd,_⟩ := kd; cases kd
    | arr s site loc kd =>
      have cta := congrArg Loc.cta loc
      change c=g/L.block at cta
      subst c
      have addr := congrArg Loc.addr loc
      change L.sharedBase+(213216+8*b.val)=L.sharedBase+(213216+8*s.val) at addr
      obtain rfl : b=s := Fin.ext (by omega)
      obtain ⟨rfl,rfl,rfl,rfl⟩ := by exact (Kind.arrive.inj kd).2
      unfold Control.Inv at inv
      rw [site] at inv pos
      have tid : g%L.block%128=0 := inv
      have hp' : pc=arrPc b := pos
      have ar : ∀ b, 130≤arrPc b ∧ arrPc b≤315 := by decide
      have fresh := hist.visits.fresh (arrPc b) (ar b).1 (ar b).2 (by rw [site]; rfl)
      have value := hist.arrive b
      have small := selected hp (V5.Frame.lt_of_get hX get) hist
        (by rw [site]; rfl : d.site.block=some b)
        (by rw [site]; exact lt_of_lt_of_le (by decide : 41<130) (ar b).1)
      have pcs : ∀ b, arrPc b = ([193,237,279] : List Nat)[b.val]! := by decide
      exact ⟨rfl,by omega,small,hp'.trans (pcs b),rfl,rfl,
        Nat.eq_zero_of_le_zero (value.trans fresh.le)⟩
  · intro g k pc c b a sp lo hi get bar
    obtain ⟨d,warp,inv,pos,hist,use⟩ := observed hp hX hf get lo hi bar
    cases use with
    | init _ _ _ kd => cases kd
    | arr _ _ _ kd => cases kd
    | copy s j site loc kd =>
      have cta := congrArg Loc.cta loc
      change c=g/L.block at cta
      subst c
      have addr := congrArg Loc.addr loc
      change L.sharedBase+(213216+8*b.val)=L.sharedBase+(213216+8*s.val) at addr
      obtain rfl : b=s := Fin.ext (by omega)
      obtain ⟨_,_,kd,_,bytes⟩ := kd
      cases kd
      have lower : ∀ b j, 41<(Site.ptc b j).pc := by decide
      have small := selected hp (V5.Frame.lt_of_get hX get) hist
        (by rw [site]; rfl : d.site.block=some b)
        (site ▸ lower b j)
      unfold Control.Inv at inv
      rw [site] at inv
      have eligible : g%L.block%128<64 := inv.1
      exact ⟨rfl,small,by omega,copy_elected hX hist site,bytes,hist.copy_lt b j site⟩

public theorem mbarRow (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : MbarRow.Prologue Q L X := by
  refine ⟨preload hp hX hf,?_⟩
  intro g k ev l hg he atPc hm
  obtain ⟨d,_,inv,pos,hist,use⟩ := observed hp hX hf he atPc.2.1 atPc.2.2 hm
  cases use with
  | init j site addr kd =>
    have pcs : ∀ j, elPc j = (if j.val=0 then 130 else (Site.init j).pc-3) := by decide
    have bound : ∀ j, 130≤(Site.init j).pc ∧ (Site.init j).pc≤178 := by decide
    unfold Control.Inv at inv
    rw [site] at pos inv
    have item := vote hX (hist.won (elPc j) (by rw [site]; rfl))
    have fresh := hist.visits.fresh ev.pc (by rw [pos]; exact (bound j).1)
      (by rw [pos]; have := (bound j).2; omega) (by rw [site,pos]; rfl)
    have bars := hist.bars (by
      rw [site]; change 4*(Site.init j).pc+0 ≤ _; have := (bound j).2; omega)
    have eq (i) : ((X.tr g).take k).countP (Execution.isBarId i) =
        (Common.RoleView.proTraceCounts L g ((X.tr g).take k)).bars i :=
      List.countP_congr fun ⟨p, k⟩ _ => by cases k <;> rfl
    refine .init j pos addr kd inv.1 ?_ fresh ?_ ?_
    · rwa [pos, ← pcs j]
    · rw [eq 0]; exact bars.1
    · rw [eq 1]; exact bars.2
  | arr b site addr kd =>
    have pcs : ∀ b, arrPc b = ([193,237,279] : List Nat)[b.val]! := by decide
    exact .preloadArrive b (pos.trans ((congrArg Site.pc site).trans (pcs b))) addr kd
  | copy b j site addr kd =>
    have pcs : ∀ b j, ptcPc b j ∈ preloadCopies b := by decide
    exact .preloadCopy b (by rw [pos,site]; exact pcs b j) addr kd

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.Packet -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 Control

private theorem crossed_Packet {Q L m X g w k d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hg : g<L.threads)
    (b : Fin 3) (op : Option (Fin 4)) (active : b.val<Iface.preloadCount Q L (g/L.block))
    (arr : op=none → g%L.block%128=0)
    (copy : op.isSome → g%L.block%128<64 ∧ ElectLead L g (X.tr g))
    (len : k≤(X.tr g).length) (state : Common.RoleView.AtPrologue Q L X g k w d)
    (later : (packetSite b op).pc<d.site.pc) :
    ∃ u s, u<k ∧ Common.RoleView.AtPrologue Q L X g u w s ∧ s.site=packetSite b op := by
  induction k using Nat.strong_induction_on generalizing d with
  | h k ih =>
    have ne : d≠{} := by rintro rfl; exact (by decide : ∀ b op, ¬(packetSite b op).pc<27) b op later
    obtain ⟨u,old,ev,eq,prev,get,step⟩ := Common.RoleView.atPrologue_prev len ne state
    by_cases lo : old.site.pc≤(packetSite b op).pc
    · obtain ⟨_,hist⟩ :=
        Common.RoleView.atPrologue_history hp hX hf hg (noUbBefore_of_get hX get) prev
      apply Exists.intro u
      refine ⟨old,by omega,prev,packet_cross step b op ?_ arr ?_ lo later⟩
      · intro l
        have e := preload_count hp hg (hist.known.first (by omega)) (hist.known.last (by omega))
          (hist.known.seq l)
        rw [←e] at active
        omega
      · intro someOp
        obtain ⟨tid,wins⟩ := copy someOp
        exact ⟨tid,wins _ (List.mem_of_getElem? get)⟩
    · obtain ⟨v,s,hv,hs,site⟩ := ih u (by omega) (by omega) prev (by omega)
      exact ⟨v,s,by omega,hs,site⟩

private theorem seen {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (sync : X.get (g,k)=some ⟨573,.bar 1 none .sync⟩)
    (b : Fin 3) (op : Option (Fin 4)) (active : b.val<Iface.preloadCount Q L (g/L.block))
    (arr : op=none → g%L.block%128=0)
    (copy : op.isSome → g%L.block%128<64 ∧ ElectLead L g (X.tr g)) :
    ∃ j e w d t ins o, X.get (g,j)=some e ∧ d.site=packetSite b op ∧
      Ref.Prologue.AtD Q L g w d t ∧ kernel.code[d.site.pc]?=some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o ∧ e.pc=d.site.pc ∧
      (∀ f, e.kind≠.ub f) := by
  have hg := lt_of_get hX sync
  obtain ⟨w, d, hs, pc⟩ :=
    Common.RoleView.atPrologue_of_pc hp hX sync (by simp) (by decide) (by decide)
  have len := (List.getElem?_eq_some_iff.mp sync).1
  change k<(X.tr g).length at len
  change 573=d.site.pc at pc
  obtain ⟨u,s,uk,prev,site⟩ := crossed_Packet hp hX hf hg
    b op active arr copy len.le hs (pc ▸ (by decide : ∀ b op, (packetSite b op).pc<573) b op)
  have get := List.getElem?_eq_getElem (l := X.tr g) (i := u) (by omega)
  have clean := noUbBefore_of_get hX sync u uk _ get
  obtain ⟨pc', t, ins, o, hat, hc, fire⟩ :=
    Common.RoleView.atPrologue_fired5 hp hX prev get clean
  exact ⟨_,_,_,_,_,_,_,get,site,hat,hc,fire,pc',clean⟩

public theorem preload_arrived {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (sync : X.get (g,k)=some ⟨573,.bar 1 none .sync⟩) (lane : g%L.block%128=0)
    (b : Fin 3) (active : b.val<Iface.preloadCount Q L (g/L.block)) :
    ∃ j e, X.get (g,j)=some e ∧
      e.kind=.arrive (Iface.kvReadyLoc L (g/L.block) b) 65536 1 true .cta := by
  obtain ⟨_,_,_,_,_,_,_,get,site,hat,hc,fire,_,_⟩ :=
    seen hp hX hf sync b none active (fun _ => lane) (by simp)
  exact ⟨_,_,get,Prologue.arrive_shape hp hat b site hc fire⟩

public theorem preload_copied {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (sync : X.get (g,k)=some ⟨573,.bar 1 none .sync⟩) (tid : g%L.block%128<64)
    (wins : ElectLead L g (X.tr g)) (b : Fin 3) (active : b.val<Iface.preloadCount Q L (g/L.block))
    (i : Fin 4) : ∃ j e, X.get (g,j)=some e ∧ e.pc=(MbarRow.preloadCopies b).getD i 0 ∧
      RowCert.Issue e (Iface.kvReadyLoc L (g/L.block) b) 8192 := by
  obtain ⟨j,e,w,d,t,ins,o,get,site,hat,hc,fire,pc,nu⟩ :=
    seen hp hX hf sync b (some i) active (by simp) (fun _ => ⟨tid,wins⟩)
  have hc' := hc
  obtain ⟨guard,dst,cs,fetch⟩ := copy_instr b i
  rw [site] at hc'
  obtain rfl := Option.some.inj (hc'.symm.trans fetch)
  have live : ∃ v, o=some v := by
    cases o with
    | some _ => exact ⟨_,rfl⟩
    | none =>
      rcases V5.fires_none_ends fire with ⟨f,ub⟩|ex
      · exact (nu f ub).elim
      · have ret := Lib.ret_pc' hc fire ex
        rw [site] at ret
        exact (by decide : ∀ b i, (packetSite b (some i)).pc ∉ Lib.retPcs) b i ret |>.elim
  obtain ⟨_,rfl⟩ := live
  obtain ⟨_,sp,ev,_,_⟩ := Lib.fires_tensor_issue fire
  refine ⟨_,_,get,pc.trans ?_,
    Prologue.copy_shape hp hat b i site hc fire (congrArg Event.kind ev)⟩
  rw [site]
  exact (by decide : ∀ b i, (packetSite b (some i)).pc=(MbarRow.preloadCopies b).getD i 0) b i

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.PreloadOrdinal -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- A prologue barrier cannot belong to any later Softmax round. -/
public theorem preload_ordinal_bound {Q L m X g k pc cnt} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.IsBarrier (g,k) 0 cnt pc)
    (lo : 180≤pc) (hi : pc<574) :
    ((X.tr g).take k).countP (Execution.isBarId 0)≤3+5*Iface.preloadCount Q L (g/L.block) :=
  Common.RoleView.prologue_preload_ordinal_bound hp hX get lo hi

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.PreloadSync -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 Control
open PTX.V5.Core (countP_take_mono)

/-- An instruction of code shard 0. -/
private theorem shardAt0 {pc : Nat} {ins : Instr}
    (h : V5.Cert.shardInstr Cert.Shard0.shardCode 0 pc = some ins) :
    kernel.code[pc]? = some ins :=
  V5.Cert.shard_code Cert.Shard0.shardCode_ok h

private theorem crossed_PreloadSync {Q L X g w k d} (bound : k≤(X.tr g).length)
    (state : Common.RoleView.AtPrologue Q L X g k w d) (later : 180<d.site.pc) :
    ∃ u s, u<k ∧ Common.RoleView.AtPrologue Q L X g u w s ∧ s.site=.bar2 := by
  induction k using Nat.strong_induction_on generalizing d with
  | h k ih =>
    have ne : d≠{} := by rintro rfl; exact (by decide : ¬180<27) later
    obtain ⟨u,old,ev,eq,prev,get,step⟩ := Common.RoleView.atPrologue_prev bound ne state
    by_cases lo : old.site.pc≤180
    · exact ⟨_,_,by omega,prev,crosses_barrier step lo later⟩
    · obtain ⟨v,s,hv,hs,site⟩ := ih u (by omega) (by omega) prev (by omega)
      exact ⟨v,s,by omega,hs,site⟩

public theorem preload_phase {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some e)
    (nu : ∀ f, e.kind≠.ub f) (lo : 180<e.pc) (hi : e.pc<574) :
    3≤((X.tr g).take k).countP (Execution.isBarId 0) := by
  obtain ⟨w, d, hs, pc⟩ := Common.RoleView.atPrologue_of_pc hp hX he nu (by omega) hi
  have len : k<(X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  change e.pc=d.site.pc at pc
  obtain ⟨u,s,uk,prev,site⟩ := crossed_PreloadSync len.le hs (by omega)
  have get := List.getElem?_eq_getElem (l := X.tr g) (i := u) (by omega)
  have clean := noUbBefore_of_get hX he u uk _ get
  obtain ⟨-, t, ins, o, -, code, fire⟩ := Common.RoleView.atPrologue_fired5 hp hX prev get clean
  change kernel.code[s.site.pc]?=some ins at code
  rw [site] at code
  obtain rfl := Option.some.inj ((shardAt0 (pc := 180) rfl).symm.trans code)
  have kind := Lib.fires_barSyncN_imm (id := 0) (n := 128) (by decide) (by decide) (by decide)
    (by decide) (by rw [hp.block]; decide) fire
  have before : 2 ≤ ((X.tr g).take u).countP (Execution.isBarId 0) :=
    Common.RoleView.atPrologue_bar0_ge2 hp hX get clean prev
  have mono := countP_take_mono (Execution.isBarId 0) (X.tr g) uk
  rw [List.take_add_one,get,kind,List.countP_append] at mono
  change ((X.tr g).take u).countP (Execution.isBarId 0) + 1 ≤ _ at mono
  omega

/-- **A lane that issues a preload copy has made its shared proxy fence before**: the fence at
the prologue's pc 179, directly before the lane's first rendezvous of the data warps. -/
public theorem preload_fence {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some e)
    (nu : ∀ f, e.kind≠.ub f) (lo : 180<e.pc) (hi : e.pc<574) :
    ∃ uf, uf<k ∧ X.get (g,uf)=some ⟨179,.fenceProxy (.async (some (.shared .cta))) none⟩ := by
  obtain ⟨w, d, hs, pc⟩ := Common.RoleView.atPrologue_of_pc hp hX he nu (by omega) hi
  have len : k<(X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  change e.pc=d.site.pc at pc
  obtain ⟨u,s,uk,prev,site⟩ := crossed_PreloadSync len.le hs (by omega)
  have later : s≠{} := by
    rintro rfl
    cases site
  obtain ⟨uf,old,ev,eq,prevf,getf,step⟩ := Common.RoleView.atPrologue_prev (by omega) later prev
  have fnc : old.site=.fnc0 := barrier_predecessor step site
  have clear := noUbBefore_of_get hX he uf (by omega) _ getf
  obtain ⟨-, t, ins, o, -, code, fire⟩ := Common.RoleView.atPrologue_fired5 hp hX prevf getf clear
  change kernel.code[old.site.pc]?=some ins at code
  rw [fnc] at code
  obtain rfl := Option.some.inj ((shardAt0 (pc := 179) rfl).symm.trans code)
  obtain ⟨shape,_⟩ := Lib.fires_fence_proxy fire
  refine ⟨uf,by omega,?_⟩
  have at179 : old.site.pc = 179 := by rw [fnc]; rfl
  rw [getf, shape, at179]
  rfl

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.Publish -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.Proof

private theorem pair_site (s : Site) : s.pc=571 → ∃ j, s=.st9 j := by
  cases s <;> repeat' first | exact fun _ => ⟨_,rfl⟩ | (rename_i j; revert j)
  all_goals decide +kernel

/-- The writer publishes the preload count and the iteration count at the two
substeps of PC 571. Both values come from the launch arrays. -/
public theorem pair_bytes {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k) = some ⟨571,.wr a bs⟩) :
    ∃ j : Fin 2, a.elem = j.val ∧ a.size = 4 ∧
      a.loc = ⟨.shared,g/L.block,L.sharedBase+212992+4*j.val⟩ ∧
      bs = (V5.Core.b32 (if j=0 then Iface.preloadCount Q L (g/L.block)
        else Q.numIters ((L.ctaidOf (g/L.block)).get .z)
          ((L.ctaidOf (g/L.block)).get .x))).toBytes := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨w, d, hs, pc⟩ := Common.RoleView.atPrologue_of_pc hp hX he (by simp)
    (by decide : 27 < 571) (by decide : 571 < 574)
  obtain ⟨-, t, ins, o, hat, hc, fire⟩ := Common.RoleView.atPrologue_fired5 hp hX hs he (by simp)
  change 571=d.site.pc at pc
  obtain ⟨j,site⟩ := pair_site _ pc.symm
  have known := Common.RoleView.atPrologue_known hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
  change kernel.code[d.site.pc]? = _ at hc
  change Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ⟨571,.wr a bs⟩ o at fire
  rw [←pc] at hc fire
  cases o with
  | none =>
    have ends := V5.fires_none_ends fire
    rcases ends with ⟨_,bad⟩ | bad <;> cases bad
  | some u =>
    have eq := Common.RoleView.pair_store5 hp hg j site hat known hc fire
    obtain ⟨eqA,rfl⟩ := Kind.wr.inj (congrArg Event.kind eq)
    subst a
    refine ⟨j,rfl,rfl,rfl,?_⟩
    fin_cases j <;> rfl

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.Published -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

private theorem previous {Q L X g w d k} (hk : k≤(X.tr g).length) (i : Fin 3)
    (live : Common.RoleView.AtPrologue Q L X g k w d)
    (site : d.site=pubSite i.succ) :
    ∃ u old, u+1=k ∧ Common.RoleView.AtPrologue Q L X g u w old ∧
      old.site=pubSite i.castSucc := by
  have later : d≠{} := by
    rintro rfl
    fin_cases i <;> contradiction
  obtain ⟨u,old,ev,eq,hs,_,step⟩ := Common.RoleView.atPrologue_prev hk later live
  exact ⟨u,old,eq,hs,pub_predecessor i step site⟩

private theorem before_sync {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some ⟨573,.bar 1 none .sync⟩) (i : Fin 3) :
    ∃ u w d, u<k ∧ Common.RoleView.AtPrologue Q L X g u w d ∧
      d.site=pubSite i.castSucc := by
  have hk : k<(X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨w, d, hs, pc⟩ := Common.RoleView.atPrologue_of_pc hp hX he (by simp)
    (by decide : 27 < 573) (by decide : 573 < 574)
  have only (s : Site) : 573=s.pc → s=.bar18 := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain ⟨u₂,d₂,h₂,s₂,t₂⟩ := previous hk.le 2 hs (only _ pc)
  obtain ⟨u₁,d₁,h₁,s₁,t₁⟩ := previous (by omega) 1 s₂ t₂
  obtain ⟨u₀,d₀,h₀,s₀,t₀⟩ := previous (by omega) 0 s₁ t₁
  fin_cases i
  · exact ⟨_,_,_,by omega,s₀,t₀⟩
  · exact ⟨_,_,_,by omega,s₁,t₁⟩
  · exact ⟨_,_,_,by omega,s₂,t₂⟩

private theorem store_fired {Q L m X g k w d u} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨573,.bar 1 none .sync⟩)
    (before : u<k) (hs : Common.RoleView.AtPrologue Q L X g u w d) :
    ∃ ev t ins t', X.get (g,u)=some ev ∧ Ref.Prologue.AtD Q L g w d t ∧
      kernel.code[d.site.pc]?=some ins ∧ Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op)
        ev (some t') := by
  have hk : k<(X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have get := List.getElem?_eq_getElem (l := X.tr g) (i := u) (by omega)
  have clear := Frame5.noUbBefore_of_get hX he u before _ get
  obtain ⟨-, t, ins, o, ht, hc, fire⟩ := Common.RoleView.atPrologue_fired5 hp hX hs get clear
  cases o with
  | some t' => exact ⟨_,t,ins,t',get,ht,hc,fire⟩
  | none =>
    rcases V5.fires_none_ends fire with ⟨f,bad⟩|exit
    · exact (clear f bad).elim
    · have eq : (X.tr g)[u] = ⟨((X.tr g)[u]).pc,.exit⟩ := by
        generalize (X.tr g)[u] = e at exit ⊢
        cases e with | mk pc kd => cases exit; rfl
      have length := Execution.exit_last hX (V5.Frame.lt_of_get hX he) (get.trans (congrArg some
          eq))
      omega

/-- Both substeps have fired before any Prologue lane releases its worker inputs. -/
public theorem published_pair {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨573,.bar 1 none .sync⟩)
    (j : Fin 2) : ∃ u, u<k ∧ X.get (g,u)=some ⟨571,.wr
      (Lib.wordAcc ⟨.shared,g/L.block,L.sharedBase+212992+4*j.val⟩ j.val)
      (b32 (if j=0 then Iface.preloadCount Q L (g/L.block)
        else Q.numIters ((L.ctaidOf (g/L.block)).get .z)
          ((L.ctaidOf (g/L.block)).get .x))).toBytes⟩ := by
  obtain ⟨u,w,d,uk,hs,site⟩ := before_sync hp hX he j.succ
  have st : d.site=.st9 j := by fin_cases j <;> exact site
  obtain ⟨ev,t,ins,t',get,ht,hc,fire⟩ := store_fired hp hX he uk hs
  have pc : d.site.pc=571 := st ▸ rfl
  rw [pc] at hc fire
  have know := Common.RoleView.atPrologue_known hp hX (List.getElem?_eq_some_iff.mp get).1.le hs
  have eq := Common.RoleView.pair_store5 hp (V5.Frame.lt_of_get hX he) j st ht know hc fire
  rw [eq] at get
  refine ⟨u,uk,?_⟩
  fin_cases j <;> exact get

/-- The scalar publication immediately before the pair is present in the
same issuing lane. Its payload is the immediate at PC 570. -/
public theorem published_role {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨573,.bar 1 none .sync⟩) :
    ∃ u a bs, u<k ∧ X.get (g,u)=some ⟨570,.wr a bs⟩ := by
  obtain ⟨u,w,d,uk,hs,site⟩ := before_sync hp hX he 0
  have st : d.site=.st8 := site
  obtain ⟨ev,t,ins,t',get,ht,hc,fire⟩ := store_fired hp hX he uk hs
  have pc : d.site.pc=570 := st ▸ rfl
  rw [pc] at hc fire
  obtain rfl := Option.some.inj (hc.symm.trans
    (V5.Cert.shard_code Cert.Shard1.shardCode_ok (pc := 570) rfl))
  have sub : t.sub=0 := by
    obtain ⟨_, -, h, -⟩ := ht
    change t.sub=d.site.sub at h
    rw [st] at h
    exact h
  change Fires 570 (eventTmpl Assumptions.all L g t
    (.mem (Lib.symStore 1 213336 [.imm 16777730]))) ev (some t') at fire
  generalize Assumptions.all = A at fire
  have row := Lib.fires_st_sym (A := A) (L := L) (g := g) (t := t) (pc := 570)
    (e := ev) (u := t') (op := .mem (Lib.symStore 1 213336 [.imm 16777730]))
    (vec := 1) (off := 213336) (srcs := [.imm 16777730]) (o := .imm 16777730) (j := 0)
    (v := b32 16777730) rfl (by decide) sub rfl rfl rfl (Or.inl rfl)
  generalize eventTmpl A L g t (.mem (Lib.symStore 1 213336 [.imm 16777730])) = tpl at row fire
  obtain ⟨v,_,eq⟩ := row (by assumption)
  exact ⟨u,_,_,uk,get.trans (congrArg some eq)⟩

private theorem event_pc {Q L m X g k w d u} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨573,.bar 1 none .sync⟩)
    (before : u<k) (hs : Common.RoleView.AtPrologue Q L X g u w d) :
    ∃ ev, X.get (g,u)=some ev ∧ ev.pc=d.site.pc := by
  obtain ⟨ev,t,ins,t',get,ht,hc,fire⟩ := store_fired hp hX he before hs
  exact ⟨ev,get,EventFrame.fires_source_pc fire⟩

/-- The fence before the first publication store of a lane that reaches the releasing barrier:
the four events before it are the fence and the three publication stores. -/
public theorem published_fence {Q L m X g k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨573,.bar 1 none .sync⟩) :
    ∃ u, u+4=k ∧ X.get (g,u)=some ⟨569,.fenceProxy (.async (some (.shared .cta))) none⟩ ∧
      ∀ j, u<j → j<k → ∃ ev, X.get (g,j)=some ev ∧ (ev.pc=570 ∨ ev.pc=571) := by
  have hk : k<(X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨w, d, hs, pc⟩ := Common.RoleView.atPrologue_of_pc hp hX he (by simp)
    (by decide : 27 < 573) (by decide : 573 < 574)
  have only (s : Site) : 573=s.pc → s=.bar18 := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain ⟨u₂,d₂,h₂,s₂,t₂⟩ := previous hk.le 2 hs (only _ pc)
  obtain ⟨u₁,d₁,h₁,s₁,t₁⟩ := previous (by omega) 1 s₂ t₂
  obtain ⟨u₀,d₀,h₀,s₀,t₀⟩ := previous (by omega) 0 s₁ t₁
  have later : d₀≠{} := by
    rintro rfl
    exact absurd t₀ (by decide)
  obtain ⟨uf,old,ev,eq,sf,getf,step⟩ := Common.RoleView.atPrologue_prev (by omega) later s₀
  have fnc : old.site=.fnc1 := fence_predecessor step t₀
  obtain ⟨evf,t,ins,t',get,ht,hc,fire⟩ := store_fired hp hX he (by omega) sf
  have pcf : d₀.site.pc=570 := by rw [t₀]; rfl
  have eqf : old.site.pc=569 := by rw [fnc]; rfl
  rw [eqf] at hc fire
  obtain rfl := Option.some.inj (hc.symm.trans
    (V5.Cert.shard_code Cert.Shard1.shardCode_ok (pc := 569) rfl))
  obtain ⟨shape,_⟩ := Lib.fires_fence_proxy fire
  have here : evf=⟨569,.fenceProxy (.async (some (.shared .cta))) none⟩ := shape
  refine ⟨uf,by omega,by rw [get,here],fun j lo hi => ?_⟩
  have pcs : ∀ {u d}, u<k → Common.RoleView.AtPrologue Q L X g u w d →
      ∃ ev, X.get (g,u)=some ev ∧ ev.pc=d.site.pc := fun lt hs => event_pc hp hX he lt hs
  have c0 : j=u₀ ∨ j=u₁ ∨ j=u₂ := by omega
  rcases c0 with rfl|rfl|rfl
  · obtain ⟨ev,gev,pe⟩ := pcs (by omega) s₀
    exact ⟨ev,gev,.inl (by rw [pe,t₀]; rfl)⟩
  · obtain ⟨ev,gev,pe⟩ := pcs (by omega) s₁
    exact ⟨ev,gev,.inr (by rw [pe,t₁]; rfl)⟩
  · obtain ⟨ev,gev,pe⟩ := pcs (by omega) s₂
    exact ⟨ev,gev,.inr (by rw [pe,t₂]; rfl)⟩

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.QueryBefore -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.Proof Control

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g u : Nat}

private theorem only_bar18 (s : Site) : 573 = s.pc → s = .bar18 := by
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- Every state back along the chain from the releasing barrier has an earlier state. -/
private theorem chain_back (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (sync : X.get (g,u) = some ⟨573,.bar 1 none .sync⟩) :
    ∀ n ≤ 36, ∃ v, (n = 0 ∨ v < u) ∧ v ≤ u ∧ ∃ w d,
      Common.RoleView.AtPrologue Q L X g v w d ∧ d.site = chainSite (36 - n) := by
  have len : u < (X.tr g).length := (List.getElem?_eq_some_iff.mp sync).1
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨w, d, hs, pc⟩ := Common.RoleView.atPrologue_of_pc hp hX sync (by simp)
      (by decide : 27 < 573) (by decide : 573 < 574)
    refine ⟨u, .inl rfl, le_rfl, w, d, hs, ?_⟩
    rw [only_bar18 _ pc]
    rfl
  | succ n ih =>
    intro hn
    obtain ⟨v, -, vu, w, d, hs, site⟩ := ih (by omega)
    have later : d ≠ {} := by
      rintro rfl
      have : ∀ n ≤ 35, chainSite (36 - n) ≠ .sMax := by decide +kernel
      exact this n (by omega) site.symm
    obtain ⟨v', old, ev, eq, prev, -, step⟩ := Common.RoleView.atPrologue_prev (by omega) later hs
    refine ⟨v', .inr (by omega), by omega, w, old, prev, ?_⟩
    have tail := storeTail_next step
    have hd : storeTail d.site = 37 - n := by
      rw [site, storeTail_chain _ (by omega)]
      omega
    rcases tail with h | h
    · omega
    · have := chainSite_tail old.site (by omega)
      rw [this]
      congr 1
      omega

/-- The store of a state on the way to the releasing barrier has fired, at its lane's word. -/
private theorem store_event (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (sync : X.get (g,u) = some ⟨573,.bar 1 none .sync⟩) {v w d} (before : v < u)
    (hs : Common.RoleView.AtPrologue Q L X g v w d) (i : Fin 8)
    (j : Fin 4) (site : d.site = .stq i j) :
    ∃ a bs, X.get (g,v) = some ⟨526+6*i.val,.wr a bs⟩ ∧
      a.loc = ⟨.shared, g / L.block, queryAddress L g i + 4 * j.val⟩ ∧ a.size = 4 := by
  have hk : u < (X.tr g).length := (List.getElem?_eq_some_iff.mp sync).1
  have get := List.getElem?_eq_getElem (l := X.tr g) (i := v) (by omega)
  have clean := Frame5.noUbBefore_of_get hX sync v before _ get
  obtain ⟨pc, t, ins, o, ht, hc, fire⟩ := Common.RoleView.atPrologue_fired5 hp hX hs get clean
  obtain ⟨kind,loc⟩ := query_store_at hp i j site ht hc fire
  rcases kind with ⟨f,bad⟩ | ⟨a,bs,wr⟩
  · exact (clean f bad).elim
  · obtain ⟨loc,size⟩ := loc a bs wr
    refine ⟨a,bs,?_,loc,size⟩
    have ev : (X.tr g)[v] = ⟨526+6*i.val,.wr a bs⟩ := by
      generalize (X.tr g)[v] = e at wr pc
      obtain ⟨epc,ek⟩ := e
      simp only at wr pc
      subst wr
      rw [pc, site]
      rfl
    exact get.trans (congrArg some ev)

/-- **A lane at the releasing barrier has stored every query word**: each store of the chain
fired before the barrier, at its lane's word. -/
public theorem query_before_sync (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (sync : X.get (g,u) = some ⟨573,.bar 1 none .sync⟩) (i : Fin 8) (j : Fin 4) :
    ∃ v < u, ∃ a bs, X.get (g,v) = some ⟨526+6*i.val,.wr a bs⟩ ∧
      a.loc = ⟨.shared, g / L.block, L.sharedBase + Lib.qSwz (g % L.block) +
        (196608 + 2048 * Lib.qGroup i) + 4 * j.val⟩ ∧ a.size = 4 := by
  obtain ⟨v,lt,-,w,d,hs,site⟩ := chain_back hp hX sync (36 - (4 * i.val + j.val)) (by omega)
  have lt : v < u := lt.resolve_left (by have := i.isLt; have := j.isLt; omega)
  have chain : chainSite (36 - (36 - (4 * i.val + j.val))) = .stq i j := by
    have := i.isLt
    have := j.isLt
    rw [show 36 - (36 - (4 * i.val + j.val)) = 4 * i.val + j.val by omega]
    have lt32 : 4 * i.val + j.val < 32 := by omega
    have e1 : (4 * i.val + j.val) / 4 = i.val := by omega
    have e2 : (4 * i.val + j.val) % 4 = j.val := by omega
    simp only [chainSite, lt32, ↓reduceDIte, e1, e2]
  obtain ⟨a,bs,get,loc,size⟩ := store_event hp hX sync lt hs i j (site.trans chain)
  exact ⟨v,lt,a,bs,get,loc,size⟩

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.QueryLane -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX

/-- A query store comes from a default-partition lane. -/
public theorem query_lane {Q L m X g k a bs} {i : Fin 8} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨526+6*i.val,.wr a bs⟩) : g%L.block<128 := by
  have := i.isLt
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lane,_⟩ :=
    Common.RoleView.prologue_event_view5 hp hX hf he (fun _ => nofun)
    (by simp only; omega) (by simp only; omega)
  exact lane

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.QueryReadAddress -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX.V5.Core (b32 b64)
open PTX PTX.Proof Loader.Word32 Control

private theorem ldq_site_QueryReadAddress (s : Site) (j : Fin 64) (h : s.pc = 388 + 2 * j.val)
    : s = .ldq j := by
  cases s with
  | ldq i =>
    have : i.val = j.val := by simp only [Site.pc] at h; omega
    exact congrArg Site.ldq (Fin.ext this)
  | _ => exfalso; revert h; revert j; decide +revert

private theorem load_shape_QueryReadAddress : ∀ j : Fin 64,
    Lib.globalLoad (Site.ldq j).pc (Ref.Prologue.regLane j) 16 = true := by decide +kernel

/-- The native query load address, by the numbers. -/
private theorem qLaneN_val {Q : Params} {L : Launch} {g r : Nat} {d : D} (j : Fin 64)
    (hs : Q.strideQ < 2 ^ 31) (hf : d.first = b32 (Q.qStart r))
    (hx : Q.qStart r + qTok (g % L.block) (j.val / 16) < 2 ^ 31)
    (hy : (L.ctaidOf (g / L.block)).get .y < 2) :
    Ref.Prologue.qLaneN Q L g d j.val = Q.qBase + 2 * ((Q.qStart r +
      qTok (g % L.block) (j.val / 16)) * Q.strideQ + ((L.ctaidOf (g / L.block)).get .y * 6 +
        (g % L.block / 8 % 16 + 16 * (j.val / 16)) % 6) * 128 +
          (8 * (g % L.block % 8) + j.val % 16 % 8 + 64 * (j.val % 16 / 8))) := by
  have hgp : j.val / 16 < 4 := by omega
  have tok : Ref.Prologue.qTokN (g % L.block) (j.val / 16) = qTok (g % L.block) (j.val / 16) :=
    rfl
  have sum : Ref.Prologue.qSumN (g % L.block) (j.val / 16) % 8 =
      (g % L.block / 8 % 16 + 16 * (j.val / 16)) % 6 := qSum_mod _ _ hgp
  have hq := qTok_eq (g % L.block) (j.val / 16) hgp
  have w : (Ref.Prologue.add32 (Ref.Prologue.word d.first)
      (BitVec.ofNat 64 (qTok (g % L.block) (j.val / 16)))).toNat =
      Q.qStart r + qTok (g % L.block) (j.val / 16) := by
    rw [hf]
    simp [Ref.Prologue.add32, Ref.Prologue.word, Ref.Prologue.bitsOf, b32, truncBits,
      BitVec.toNat_ofNat]
    omega
  have sx1 : Ref.Prologue.sx Q.strideQ = Q.strideQ := by unfold Ref.Prologue.sx; omega
  have sx2 : Ref.Prologue.sx (Q.qStart r + qTok (g % L.block) (j.val / 16)) =
      Q.qStart r + qTok (g % L.block) (j.val / 16) := by unfold Ref.Prologue.sx; omega
  unfold Ref.Prologue.qLaneN Ref.Prologue.qPtrN Ref.Prologue.qOrigN Ref.Prologue.qHoffN
  rw [tok, w, sx1, sx2, Nat.mul_comm Q.strideQ, sum]
  dsimp only [Ref.Prologue.ctaY, Ref.Prologue.tidOf]
  omega

/-- **A query load reads the two bytes of an element of the query tensor.** -/
public theorem query_read {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : Occurs L X g k ⟨pc,.rd a bs⟩) {j : Fin 64} (site : pc = 388 + 2 * j.val) :
    ∃ r < Q.b, ∃ tok < Q.qLen r, ∃ head < heads, ∃ d < headDim,
      r = (L.ctaidOf (g / L.block)).get .z ∧ tok = Lib.qTileRow (g % L.block) (j.val / 16) / 6 ∧
      head = (L.ctaidOf (g / L.block)).get .y * 6 + Lib.qTileRow (g % L.block) (j.val / 16) % 6 ∧
      d = Lib.qDim (g % L.block) j.val ∧
      a.loc = ⟨.global, 0, Q.qBase + 2 * ((Q.qStart r + tok) * Q.strideQ + head * headDim + d)⟩ ∧
      a.size = 2 := by
  have hj := site
  have hg := he.lt hX
  obtain ⟨w,d,t,ins,u,ht,inv,pce,hc,fire,lane,hist⟩ :=
    Common.RoleView.prologue_occ_view5 hp hX hf he (by simp)
    (by change 27 < pc; omega) (by change pc < 574; omega)
  have pc' : pc = d.site.pc := pce
  subst pc'
  have hs : d.site = .ldq j := ldq_site_QueryReadAddress _ j hj
  have gl := load_shape_QueryReadAddress j
  obtain ⟨_,_,sub,_,_,_,_,regs⟩ := ht
  have hsub : t.sub = 0 := by change t.sub = d.site.sub at sub; rw [hs] at sub; exact sub
  have reg : t.regs (Ref.Prologue.regLane j) = some (b64 (Ref.Prologue.qLaneN Q L g d j.val)) := by
    unfold Ref.Prologue.Regs at regs
    rw [hs] at regs
    exact regs.2 j
  let req := (L.ctaidOf (g/L.block)).get .z
  obtain ⟨hx,hy,hr⟩ := Lib.coordinate_bounds hp hg
  change req < Q.b at hr
  have lo : 41 < d.site.pc := by rw [hs]; simp only [Site.pc]; omega
  have first := hist.known.first (by omega)
  have last := hist.known.last (by omega)
  have on : queryOn (g % L.block) (j.val / 16) d = true := by
    simpa only [Control.Inv, hs] using inv
  have hb := hp.nTokRange
  have mono := hp.cuMono req hr
  have ce := hp.cuEnd
  have fine := Lib.qStart_mono hp (r := req + 1) (r' := Q.b) (by omega) le_rfl
  have qle := hp.qLenLe req hr
  have qlen_eq : qlen d = W (Q.qLen req) := qlen_word first last mono (by omega)
  have tokle : qTok (g % L.block) (j.val / 16) ≤ 10 := by
    unfold qTok qRow; omega
  have htok : qTok (g % L.block) (j.val / 16) < Q.qLen req := by
    have := on
    unfold queryOn at this
    dsimp only at this
    rw [qlen_eq] at this
    have eq : (BitVec.ofNat 64 ((g % L.block / 8 % 16 + 16 * (j.val / 16)) * 10923 / 65536)) =
        W (qTok (g % L.block) (j.val / 16)) := rfl
    rw [eq, scmp_gt_W (by omega) (by omega)] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have ql : Q.qLen req = Q.qStart (req + 1) - Q.qStart req := rfl
  have hgp : j.val / 16 < 4 := by omega
  have he16 : j.val % 16 < 16 := Nat.mod_lt _ (by decide)
  have hy2 : (L.ctaidOf (g / L.block)).get .y < 2 := hy
  have lane : g % L.block < 128 := ‹g % L.block < 128›
  have hs31 := hp.scalarsRange.1
  have eq := qLaneN_val (r := req) (d := d) j hs31 first (by omega) hy2
  set y := (L.ctaidOf (g / L.block)).get .y with hyd
  set tid := g % L.block with htid
  set gp := j.val / 16 with hgpd
  set e := j.val % 16 with hed
  have rd : ∀ byte < 2, Q.reads (Q.qBase + 2 * ((Q.qStart req + qTok tid gp) * Q.strideQ +
      (y * 6 + (tid / 8 % 16 + 16 * gp) % 6) * 128 + (8 * (tid % 8) + e % 8 + 64 * (e / 8))) +
        byte) := fun byte hbyte =>
    .inl ⟨req, hr, qTok tid gp, htok, y * 6 + (tid / 8 % 16 + 16 * gp) % 6, by
      unfold heads; omega, 8 * (tid % 8) + e % 8 + 64 * (e / 8), by unfold headDim; omega,
      byte, hbyte, by unfold headDim; rfl⟩
  have bound := hp.readsRange _ (rd 0 (by omega))
  rw [Nat.add_zero, ← eq] at bound
  obtain ⟨loc, size⟩ := Lib.global_load_loc hc (by rw [hs]; exact gl) hsub reg bound fire rfl
  rw [eq] at loc
  have s2 : a.size = 2 := by simpa using size
  exact ⟨req, hr, qTok tid gp, htok, y * 6 + (tid / 8 % 16 + 16 * gp) % 6, by unfold heads; omega,
    8 * (tid % 8) + e % 8 + 64 * (e / 8), by unfold headDim; omega, rfl, qTok_eq _ _ hgp, rfl, rfl,
    by rw [loc]; rfl, s2⟩

/-- A query load reads input bytes. -/
public theorem query_read_address {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : Occurs L X g k ⟨pc,.rd a bs⟩) (site : ∃ j : Fin 64, pc = 388 + 2 * j.val) :
    Iface.InputAcc Q a := by
  obtain ⟨j, hj⟩ := site
  obtain ⟨r, hr, tok, ht, head, hh, d, hd, -, -, -, -, loc, size⟩ := query_read hp hX hf he hj
  refine ⟨by rw [loc], by rw [loc], fun jj hj => ?_⟩
  rw [loc]
  exact .inl ⟨r, hr, tok, ht, head, hh, d, hd, jj, by omega, rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.RequestAddress -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.Proof Control

private theorem ld_site_RequestAddress (s : Site) :
    s.pc = 34 ∨ s.pc = 37 ∨ s.pc = 41 → s = .ld 0 ∨ s = .ld 1 ∨ s = .ld 2 := by
  cases s <;> decide +revert

/-- A request-word load reads input bytes. -/
public theorem request_address {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : Occurs L X g k ⟨pc,.rd a bs⟩) (site : pc = 34 ∨ pc = 37 ∨ pc = 41) :
    Iface.InputAcc Q a := by
  have hg := he.lt hX
  obtain ⟨w,d,t,ins,u,ht,_,pce,hc,fire,_⟩ :=
    Common.RoleView.prologue_occ_view5 hp hX hf he (by simp)
    (by change 27 < pc; omega) (by change pc < 574; omega)
  have pc : pc = d.site.pc := pce
  subst pc
  rcases ld_site_RequestAddress d.site site with hs | hs | hs <;>
    exact request_input hp hg _ hs ht hc fire

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.PreloadSlab -/

section

/-! # A prologue preload is the copy of a box of an existing slab

The value thread machine `lateThread` is the control thread machine with the prologue's value
machine in its slot, and a value state is followed whenever its control state is
(`lateThread_stepMap`). At the tensor load `ptc b j` its value state holds the two coordinate
registers as data facts: the column of half `j % 2` of the block (the broadcast bit, the head's
column offset) and the row of the page word the load `lb b (j / 2)` returned (`proD_pay`: that
event is earlier in the thread's trace; `block_page`: it read the page of an existing slab). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX.V5.Core (b32)
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {g : Nat}

private theorem lb_load : ∀ (b : Fin 3) (h : Fin 2),
    Lib.globalLoad (Prologue.Site.lb b h).pc (2071 + 2 * b.val + h.val) 32 = true := by
  decide +kernel

private theorem proD_pay {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {w : Value} {d : Prologue.Data.D} {n : Cls → Nat}
    (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (lateThread Q L) X g k = some (some (proValState w d n)))
    (nub : Frame5.NoUbBefore X g k) (b : Fin 3) (h : Fin 2) (hr : Tag.row b h ∈ tags d.c.site) :
    ∃ k' < k, ∃ a bs, X.get (g, k') = some ⟨(Prologue.Site.lb b h).pc, .rd a bs⟩ ∧
      d.v.pay b h = loadVal bs := by
  have key := proD_induct (Q := Q) (L := L) (X := X)
    (fun k d => ∀ b h, Tag.row b h ∈ tags d.c.site → ∃ k' < k, ∃ a bs,
      X.get (g, k') = some ⟨(Prologue.Site.lb b h).pc, .rd a bs⟩ ∧ d.v.pay b h = loadVal bs)
    (fun k b' h' hr' =>
      ((by decide : ∀ b h, Tag.row b h ∉ tags Prologue.Site.sMax) b' h' hr').elim)
    (by
      intro k e w' old cnt d' he' hu hs IH hv b' h' hr'
      rcases Vals.pay_succ hv hr' with ⟨hrow, heq⟩ | ⟨hsite, hrec⟩
      · obtain ⟨k', hk', a, bs, get, pay⟩ := IH b' h' hrow
        exact ⟨k', by omega, a, bs, get, by rw [heq]; exact pay⟩
      · obtain ⟨t, ins, o, ht, -, hc, fire⟩ :=
          Frame5.fired_siteU (fun g h => lateThread_sound hp h) hX he' hs hu
        have pc := Frame5.event_pcU (fun g h => lateThread_sound hp h) hX he' hs hu
        change kernel.code[old.c.site.pc]? = some ins at hc
        change Fires old.c.site.pc (eventTmpl Assumptions.all L g t ins.op) e o at fire
        change e.pc = old.c.site.pc at pc
        rw [hsite] at hc fire pc
        rcases Lib.global_load_kind hc (lb_load b' h') fire with ⟨a, bs, hk⟩ | ⟨f, hf⟩
        · obtain ⟨epc, ekind⟩ := e
          have hk' := hrec a bs hk
          change ekind = _ at hk
          subst hk
          change epc = _ at pc
          rw [pc] at he'
          exact ⟨k, by omega, a, bs, he', hk'⟩
        · exact absurd hf (hu f)) hk hs nub
  exact key b h hr

/-- The two coordinate registers of a tensor load of the prologue's copies. -/
private def copyRegs : Option Instr → Option (Nat × Nat)
  | some ⟨_, .cpTensor false false _ 0 (.reg 1949) [.reg c, .reg r] _ 0 none .tile none⟩ =>
    some (c, r)
  | _ => none

private theorem of_copyRegs {ins : Option Instr} {c r : Nat} (h : copyRegs ins = some (c, r)) :
    ∃ guard dst mb, ins = some ⟨guard,
      .cpTensor false false dst 0 (.reg 1949) [.reg c, .reg r] mb 0 none .tile none⟩ := by
  unfold copyRegs at h
  split at h <;> simp_all

private def half (j : Fin 4) : Fin 2 := ⟨j.val % 2, by omega⟩

private def pair (j : Fin 4) : Fin 2 := ⟨j.val / 2, by omega⟩

private theorem copy_regs : ∀ (b : Fin 3) (j : Fin 4),
    copyRegs kernel.code[(Site.ptc b j).pc]? = some ((Tag.col b (half j)).reg,
      (Tag.row b (pair j)).reg) ∧
    Tag.col b (half j) ∈ tags (.ptc b j) ∧ Tag.row b (pair j) ∈ tags (.ptc b j) ∧
    (∀ h, (Site.lb b h).pc = 197 ∨ (Site.lb b h).pc = 220 ∨ (Site.lb b h).pc = 241 ∨
      (Site.lb b h).pc = 262 ∨ (Site.lb b h).pc = 283 ∨ (Site.lb b h).pc = 304) ∧
    Iface.preloadOff (Site.ptc b j).pc % 1024 = 0 := by
  decide +kernel

private theorem ptc_site (s : Site) :
    s.pc ∈ [211, 217, 226, 231, 253, 259, 268, 273, 295, 301, 310, 315] → ∃ b j, s = .ptc b j := by
  cases s <;> first | exact fun _ => ⟨_, _, rfl⟩ |
    (repeat' first | decide +kernel | (rename_i j; revert j))

private theorem word_b32 (n : Nat) : (Lib.word (b32 n)).toNat = n % 2 ^ 32 := by
  unfold Lib.word b32 truncBits Ref.Mma.wordBits
  have := Nat.mod_lt n (show 0 < 2 ^ 32 by norm_num)
  simp
  omega

/-- **A prologue preload is the copy of a box of an existing slab** into the issuer's CTA. -/
public theorem preload_slab_at {Q L m X g k pc addr sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some ⟨pc, .tensorIssue addr sp⟩)
    (site : pc ∈ [211, 217, 226, 231, 253, 259, 268, 273, 295, 301, 310, 315]) :
    ∃ (b : Fin 3) (isV h hh : Nat), isV ≤ 1 ∧ h ≤ 1 ∧ hh ≤ 1 ∧
      2 * ((L.ctaidOf (g / L.block)).get .x + b.val * Q.splits) + h <
        2 * Q.blocks ((L.ctaidOf (g / L.block)).get .z) ∧
      sp = Lib.kvCopySpec Q (g / L.block)
        ((L.ctaidOf (g / L.block)).get .y * Q.headCols + 128 * isV + 64 * hh)
        (Q.page ((L.ctaidOf (g / L.block)).get .z)
          (2 * ((L.ctaidOf (g / L.block)).get .x + b.val * Q.splits) + h) * Q.pageRows +
          (L.ctaidOf (g / L.block)).get .y * Q.headRows)
        (L.sharedBase + 32768 * b.val + 16384 * hh + 98304 * isV + 8192 * h) sp.mbar := by
  have hg := V5.Frame.lt_of_get hX he
  have range : 27 < pc ∧ pc < 574 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at site
    omega
  obtain ⟨w, d, n, t, ins, u, hs, ht, pce, hc, fire⟩ :=
    proD_event hp hX he (by simp) range.1 range.2
  obtain ⟨b, j, hsite⟩ := ptc_site d.c.site (pce ▸ site)
  obtain ⟨hregs, hcol, hrow, hlb, hoff⟩ := copy_regs b j
  rw [hsite] at hc
  rw [hc] at hregs
  obtain ⟨guard, dst, mb, hins⟩ := of_copyRegs hregs
  obtain rfl := Option.some.inj hins
  obtain ⟨desc, -, -, -, base⟩ := preload_footprint hp ht.1 b j hsite
    (by rw [hsite]; exact hc) fire rfl
  have load := Lib.fires_tensor_copy fire rfl
  have r0 := ht.2 (.col b (half j)) (hsite ▸ hcol)
  have r1 := ht.2 (.row b (pair j)) (hsite ▸ hrow)
  obtain ⟨k', -, a', bs', get', pay⟩ := proD_pay hp hX (List.getElem?_eq_some_iff.mp he).1.le hs
    (Frame5.noUbBefore_of_get hX he) b (pair j) (hsite ▸ hrow)
  obtain ⟨sl, hsl, rb, slEq⟩ := block_page hp hX hf get' (hlb (pair j))
  have page : d.v.pay b (pair j) = b32 (Q.page ((L.ctaidOf (g / L.block)).get .z) sl) := by
    rw [pay]
    unfold loadVal
    rw [rb]
    rfl
  change t.regs _ = some (u32 (64 * ((Lib.word d.c.broadcast).toNat % 2) + 128 * (half j).val +
    Q.headCols * (L.ctaidOf (g / L.block)).get .y)) at r0
  change t.regs _ = some (u32 ((Lib.word (d.v.pay b (pair j))).toNat * Q.pageRows +
    Q.headRows * (L.ctaidOf (g / L.block)).get .y)) at r1
  rw [page] at r1
  obtain ⟨-, c0, c1⟩ := Lib.kv_coord_lt hp hg hsl (isV := (half j).val)
    (hh := (Lib.word d.c.broadcast).toNat % 2) (Nat.lt_succ_iff.mp (half j).isLt) (by omega)
  have hpr := Nat.le_mul_of_pos_right (Q.page ((L.ctaidOf (g / L.block)).get .z) sl) hp.pageRowsPos
  have align := hp.sharedAlignment
  rw [hsite] at base
  have off : ∀ b j, Iface.preloadOff (Site.ptc b j).pc = 32768 * b.val + 98304 * (half j).val +
      8192 * (pair j).val := by decide +kernel
  have lbEq : ∀ (b : Fin 3) (h : Fin 2), (Site.lb b h).pc = lbPcAt b.val h.val := by
    decide +kernel
  have sl' := slEq b (pair j) (lbEq b (pair j))
  refine ⟨b, (half j).val, (pair j).val, (Lib.word d.c.broadcast).toNat % 2,
    Nat.lt_succ_iff.mp (half j).isLt, Nat.lt_succ_iff.mp (pair j).isLt, by omega,
    sl' ▸ hsl, ?_⟩
  rw [← sl']
  have := Lib.kvCopy_of_load (isV := (half j).val) (hh := (Lib.word d.c.broadcast).toNat % 2) hp hg
    load desc hsl (Nat.lt_succ_iff.mp (half j).isLt) (by omega) r0 r1 ?_ ?_ base
  · have hD : L.sharedBase + 16384 * ((Lib.word d.c.broadcast).toNat % 2) +
        Iface.preloadOff (Site.ptc b j).pc = L.sharedBase + 32768 * b.val +
        16384 * ((Lib.word d.c.broadcast).toNat % 2) + 98304 * (half j).val +
        8192 * (pair j).val := by
      rw [off]
      omega
    rw [hD] at this
    exact this
  · rw [Nat.mul_comm Q.headCols, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hP : Q.page ((L.ctaidOf (g / L.block)).get .z) sl % 2 ^ 32 =
        Q.page ((L.ctaidOf (g / L.block)).get .z) sl := Nat.mod_eq_of_lt (by omega)
    rw [word_b32, hP, Nat.mul_comm Q.headRows]
    exact Nat.mod_eq_of_lt (by omega)

/-- **A prologue preload is the copy of a box of an existing slab** into the issuer's CTA. -/
public theorem preload_slab {Q L m X g k pc addr sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some ⟨pc, .tensorIssue addr sp⟩)
    (site : pc ∈ [211, 217, 226, 231, 253, 259, 268, 273, 295, 301, 310, 315]) :
    Lib.KvSlab Q (g / L.block) sp := by
  obtain ⟨b, isV, h, hh, hV, hH, hh2, hl, hsp⟩ := preload_slab_at hp hX hf he site
  have al := hp.sharedAlignment
  obtain ⟨-, hy, hz⟩ := Lib.coordinate_bounds hp (V5.Frame.lt_of_get hX he)
  exact ⟨_, _, _, _, _, isV, hh, hz, hl, hy, hV, hh2, by omega, hsp⟩

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.QueryStore -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.Proof Control

private theorem store_site_QueryStore (s : Site) (i : Fin 8)
    : s.pc=526+6*i.val → ∃ j, s=.stq i j := by
  revert i
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- The state of a query store: its site is the store of its sub-word, at its lane's word. -/
private theorem store_state {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (i : Fin 8)
    (he : X.get (g,k) = some ⟨526+6*i.val,.wr a bs⟩) :
    ∃ w d, ∃ j : Fin 4, Common.RoleView.AtPrologue Q L X g k w d ∧
      d.site = .stq i j ∧ a.loc = ⟨.shared, g/L.block, queryAddress L g i + 4*j.val⟩ ∧
      a.size = 4 := by
  obtain ⟨w, d, hs, pc⟩ :=
    Common.RoleView.atPrologue_of_pc hp hX he (by simp) (by dsimp; omega) (by dsimp; omega)
  change _ = d.site.pc at pc
  obtain ⟨j, site⟩ := store_site_QueryStore d.site i pc.symm
  obtain ⟨-, t, ins, o, ht, hc, fire⟩ := Common.RoleView.atPrologue_fired5 hp hX hs he (by simp)
  obtain ⟨addr, size⟩ := (query_store_at hp i j site ht hc fire).2 _ _ rfl
  exact ⟨w, d, j, hs, site, addr, size⟩

/-- Each element of a vector store stays in the query tile. The two bounds
exclude any overlap with the count pair, even at the last byte of the tile. -/
public theorem query_store {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (i : Fin 8)
    (he : X.get (g,k) = some ⟨526+6*i.val,.wr a bs⟩) :
    (∃ j : Fin 4, a.loc = ⟨.shared,g/L.block,
      L.sharedBase + Lib.qSwz (g%L.block) + (196608+2048*Lib.qGroup i) + 4*j.val⟩) ∧
    a.size=4 ∧ L.sharedBase+196608 ≤ a.loc.addr ∧ a.loc.addr+a.size ≤ L.sharedBase+212992 := by
  obtain ⟨-,-,j,-,-,addr,size⟩ := store_state hp hX i he
  have range := queryAddress_range hp g i
  exact ⟨⟨j,addr⟩,size,by rw [addr]; dsimp only; omega,by rw [addr,size]; dsimp only; omega⟩

/-- **A query word is stored once**: two query stores of one location are one event. -/
public theorem query_once {Q L m X g k g' k' a a' bs bs'} {i i' : Fin 8} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,k) = some ⟨526+6*i.val,.wr a bs⟩)
    (he' : X.get (g',k') = some ⟨526+6*i'.val,.wr a' bs'⟩) (loc : a.loc = a'.loc) :
    g = g' ∧ k = k' := by
  obtain ⟨w,d,j,hs,site,addr,-⟩ := store_state hp hX i he
  obtain ⟨w',d',j',hs',site',addr',-⟩ := store_state hp hX i' he'
  have lane := query_lane hp hX hf he
  have lane' := query_lane hp hX hf he'
  rw [addr, addr'] at loc
  obtain ⟨-, cta, off⟩ := Loc.mk.inj loc
  have hm : g % L.block = g' % L.block ∧ i = i' ∧ j = j' := by
    have := Lib.qOff_inj (m := i.val) (m' := i'.val) (t := g % L.block) (t' := g' % L.block)
      (w := j.val) (w' := j'.val) (b := 0) (b' := 0) i.isLt i'.isLt (by omega) (by omega)
      j.isLt j'.isLt (by omega) (by omega) (by unfold queryAddress at off; omega)
    omega
  have gs : g = g' := by
    have := Nat.div_add_mod g L.block
    have := Nat.div_add_mod g' L.block
    rw [cta, hm.1] at *
    omega
  subst gs
  obtain ⟨-, rfl, rfl⟩ := hm
  have same : Prologue.measure d' = Prologue.measure d := by
    unfold Prologue.measure
    rw [site, site']
  have wr : (⟨526+6*i.val,.wr a bs⟩ : Event).counts = true := rfl
  have wr' : (⟨526+6*i.val,.wr a' bs'⟩ : Event).counts = true := rfl
  have len := (List.getElem?_eq_some_iff.mp he).1
  have len' := (List.getElem?_eq_some_iff.mp he').1
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy k k' with h | h | h
  · have := Common.RoleView.atPrologue_later_measure hp hX hf words he wr hs hs' h len'.le
    omega
  · exact h
  · have := Common.RoleView.atPrologue_later_measure hp hX hf words he' wr' hs' hs h len.le
    omega

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.QueryHalf -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.Proof

/-- **A query load returns a bf16 number**: the element of the query tensor it reads. -/
public theorem query_half {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.rd a bs⟩) {j : Fin 64} (site : pc = 388 + 2 * j.val) :
    rebuild 3 bs = .ok (Value.float .bf16 (Lib.qElem Q L g j.val)) := by
  obtain ⟨r, hr, tok, ht, head, hh, d, hd, rfl, rfl, rfl, rfl, loc, size⟩ :=
    query_read hp hX hf (.inl he) site
  have ro := LaunchReads.of_forall (hX.asm _ (show Assumptions.inputReadOnly ∈
    Assumptions.all by simp [Assumptions.all]))
  refine LaunchReads.value hX ro he ?_ (by rw [size]; rfl)
    (fun _ _ => trivial) (fun j' hj' => ?_) (by decide : 0 < 2) rfl
  · have : ∀ j : Fin 64, Assumptions.inputReadSites.contains (388 + 2 * j.val) = true := by
      decide +kernel
    rw [site]
    exact this j
  · rw [loc]
    exact hp.qInput _ hr _ ht _ hh _ hd j' hj'
end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.QueryWord -/

section

/-! # A query store writes the pair of the query elements it packs, or zero

The prologue's value machine records the half every query load returns (the element of the query
tensor it reads, `query_half`); at a store the register of a packed word holds the two halves
(`qw_word`), and the store writes the bytes of the register. The word is zero exactly when the
group of the store does not load (`queryOn_iff`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.Proof Control Data

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem ldq_load : ∀ j : Fin 64,
    Lib.globalLoad (Site.ldq j).pc (2077 + j.val) 16 = true := by decide +kernel

private theorem ldq_site_QueryWord (s : Site) (j : Fin 64) (h : s.pc = 388 + 2 * j.val)
    : s = .ldq j := by
  cases s with
  | ldq i =>
    have : i.val = j.val := by simp only [Site.pc] at h; omega
    exact congrArg Site.ldq (Fin.ext this)
  | _ => exfalso; revert h; revert j; decide +revert

private theorem store_site_QueryWord (s : Site) (i : Fin 8)
    : s.pc = 526 + 6 * i.val → ∃ j, s = .stq i j := by
  revert i
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem qw_tag : ∀ (i : Fin 8) (j : Fin 4), Tag.qw i j ∈ tags (.stq i j) := by
  decide +kernel

/-- **The history of the halves along the value states**: a query load is on and returns a
number. -/
private theorem qhist_at (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {k : Nat} {w : Value} {d : Prologue.Data.D} {n : Cls → Nat}
    (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (lateThread Q L) X g k = some (some (proValState w d n)))
    (nub : Frame5.NoUbBefore X g k) : Vals.QHist Q L g d := by
  refine proD_induct (X := X) (fun _ d => Vals.QHist Q L g d) (fun _ => Vals.qHist_init Q L g)
    ?_ hk hs nub
  intro k e w' old cnt d' he hu hs' IH hv
  obtain ⟨t, ins, o, ht, inv, hc, fire⟩ :=
    Frame5.fired_siteU (fun g h => lateThread_sound hp h) hX he hs' hu
  have pc := Frame5.event_pcU (fun g h => lateThread_sound hp h) hX he hs' hu
  change kernel.code[old.c.site.pc]? = some ins at hc
  change Fires old.c.site.pc (eventTmpl Assumptions.all L g t ins.op) e o at fire
  change e.pc = old.c.site.pc at pc
  refine Vals.qHist_next hv IH fun j hj => ?_
  · rw [hj] at hc fire pc
    rcases Lib.global_load_kind hc (ldq_load j) fire with ⟨a, bs, hk⟩ | ⟨f, hf⟩
    · obtain ⟨epc, ekind⟩ := e
      change ekind = _ at hk
      subst hk
      change epc = _ at pc
      rw [pc] at he
      exact ⟨a, bs, rfl, query_half hp hX hf he rfl⟩
    · exact absurd hf (hu f)

/-- **A query store writes its word of the packed halves**: the pair of the query elements when
its group loads, zero otherwise, at the lane's word `j` of the tile. -/
public theorem query_word_exact {a bs} {i : Fin 8} {k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some ⟨526 + 6 * i.val, .wr a bs⟩) :
    ∃ j : Fin 4, a.loc = ⟨.shared, g / L.block,
      L.sharedBase + Lib.qSwz (g % L.block) + (196608 + 2048 * Lib.qGroup i) + 4 * j.val⟩ ∧
      (Lib.QValid Q L g (i.val / 2) → ∀ z < 2,
        bs[z]? = some ((Value.float .bf16 (Lib.qElem Q L g (8 * i.val + 2 * j.val))).byteAt z) ∧
        bs[2 + z]? = some
          ((Value.float .bf16 (Lib.qElem Q L g (8 * i.val + 2 * j.val + 1))).byteAt z)) ∧
      (¬ Lib.QValid Q L g (i.val / 2) →
        ∀ q < 4, bs[q]? = some (Value.bits 32 (BitVec.ofNat 64 0), q)) := by
  have hi := i.isLt
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨w, d, n, t, ins, u, hs, ht, pce, hc, fire⟩ :=
    proD_event hp hX he (fun f => by simp) (by simp only; omega) (by simp only; omega)
  obtain ⟨j, site⟩ := store_site_QueryWord d.c.site i pce.symm
  have hm := Frame5.stateAt_map (lateThread_stepMap (Q := Q) (L := L)) X g k
  rw [hs] at hm
  have hc0 : V5.Frame.stateAt (thread Q L) X g k = some (some (proState w d.c n)) := hm.symm
  have known := pro_known hp hX (List.getElem?_eq_some_iff.mp he).1.le hc0
  have hist := qhist_at hp hX hf (List.getElem?_eq_some_iff.mp he).1.le hs
    (Frame5.noUbBefore_of_get hX he)
  obtain ⟨hat, hdata⟩ := ht
  obtain ⟨R0, -, sub, -, -, -, -, regs⟩ := hat
  rw [site] at hc fire
  obtain rfl := Option.some.inj (hc.symm.trans (qStore_fetch i))
  have found : t.regs (Ref.Prologue.regStq i) =
      some (Ref.Prologue.u32 (Ref.Prologue.qStoreAddr L g i)) := by
    simp only [Ref.Prologue.Regs, site] at regs
    exact regs.2.2
  have reg : ∀ i : Fin 8, Ref.Prologue.regStq i = 746 + 5 * i.val := by decide +kernel
  rw [reg] at found
  change t.regs (746 + 5 * i.val) = some (Ref.Prologue.u32 (queryAddress L g i)) at found
  have range := queryAddress_range hp g i
  have room := hp.sharedRange
  change L.sharedBase + 213340 ≤ 2 ^ 18 at room
  have small : queryAddress L g i < 2 ^ 32 := by omega
  rw [Ref.Prologue.u32, Nat.mod_eq_of_lt small] at found
  have val := hdata (.qw i j) (site ▸ qw_tag i j)
  change t.regs _ = some (Ref.PrologueVals.tval Q L g d (.qw i j)) at val
  change t.sub = d.c.site.sub at sub
  rw [site] at sub
  change t.sub = j.val at sub
  obtain ⟨addr, -⟩ := V5.Domain.fires_stv32 (A := Assumptions.all) (L := L) (g := g)
    (pc := (Site.stq i j).pc) (srcs := qStoreSrcs i) (ik := .b) found small (.inr (.inr rfl)) fire
    a bs rfl
  rw [sub] at addr
  obtain ⟨v', sv, rfl⟩ := V5.Core.fires_stv32_bytes (A := Assumptions.all) (L := L) (g := g)
    (srcs := qStoreSrcs i) (ik := .b) found small (r := 747 + 5 * i.val + j.val)
    (by rw [sub]; fin_cases j <;> simp [qStoreSrcs] <;> omega) val (.inr (.inr rfl)) fire a bs rfl
  have pc' : 526 + 6 * i.val = d.c.site.pc := pce
  have iff := queryOn_iff hp (gp := i.val / 2) (tid := g % L.block)
    (Lib.coordinate_bounds hp hg).2.2 (by omega)
    (qlen_known hp (Lib.coordinate_bounds hp hg).2.2 known (by omega))
  refine ⟨j, addr, fun hv z hz => ?_, fun hv q hq => ?_⟩
  all_goals rcases Vals.qw_word (Q := Q) hist site j with ⟨on, h⟩ | ⟨off, h⟩
  · rw [h, storeValue_of_bytes (by simp [Value.bytes, FloatFmt.bytes])] at sv
    obtain rfl := Except.ok.inj sv
    refine ⟨?_, ?_⟩ <;>
      simp only [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes, List.getElem?_map,
        List.getElem?_range (by omega : z < 4), List.getElem?_range (by omega : 2 + z < 4),
        Option.map_some]
    · simp [show z ≤ 1 by omega]
    · simp [show ¬ 2 + z ≤ 1 by omega]
  · exact absurd (iff.mpr hv) fun h' => Bool.false_ne_true (off.symm.trans h')
  · exact absurd (iff.mp on) hv
  · rw [h, storeValue_of_bytes (by simp [Value.bytes])] at sv
    obtain rfl := Except.ok.inj sv
    simp [Value.toBytes, Value.byteAt, Value.bytes, hq]

/-- **A query store writes two bf16 numbers or the zero word.** -/
public theorem query_word {a bs} {i : Fin 8} {k} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some ⟨526 + 6 * i.val, .wr a bs⟩) : Iface.QueryWord bs := by
  obtain ⟨j, -, pair, zero⟩ := query_word_exact hp hX hf he
  by_cases h : Lib.QValid Q L g (i.val / 2)
  · exact .inl ⟨_, _, pair h⟩
  · exact .inr (zero h)

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end

/-! ## Prologue.Export.Window5 -/

section

public section

/-! # The strict window of a data lane's prologue on the native value thread machine

The window starts at the thread's first state of `lateThread` and covers the startup's states with
the zero base word and the prologue's value states other than the exit that satisfy `OkP` (`OkW`).
Its events are well formed (`WfW`): the prologue's `WfP`, the zero word the startup's load of the
base word reads (pc 13) and the warp index its shuffle delivers (pc 17). Every state of the window
steps strictly (`win_step`) under `QW` (below pc 27, or the prologue's typed invariant `Inv`), and
the window is closed under the machine's steps on its events (`win_next`).

`noUb_window`: a data lane with no barrier before the softmax (pc 573) before its event `k ≥ 1`
has no undefined behaviour at it (`Frame5.noUb_strictQ_lane`). `bar_state`: a data lane's state
before its barrier of pc 573, without undefined behaviour up to it, is the prologue's value state
at that barrier, with the launch's request words. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX.V5.Core (b32)
open PTX PTX.V5 PTX.V5.Core
open Ref.PrologueStrict (OkP WfP Inv)

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-! ## The window -/

/-- The prologue's value state `c` with the zero base word, as a state of the thread. -/
private abbrev proState (Q : Params) (L : Launch) (g : Nat) (c : Data.D) (n : Cls → Nat) :
    (lateThread Q L g).D :=
  (.inr ⟨.inl (.prologue (b32 0)), .inl c⟩, n)

/-- The states of the window. -/
private def OkW (Q : Params) (L : Launch) (g : Nat) (d : (lateThread Q L g).D) : Prop :=
  (∃ s n, d = (.inl s, n) ∧ s.w = b32 0) ∨
    ∃ c n, d = proState Q L g c n ∧ c.c.site ≠ .exit ∧ OkP Q L g c

/-- The events of the window. -/
private structure WfW (Q : Params) (L : Launch) (g : Nat) (e : Event) : Prop where
  p : WfP Q L g e
  base : ∀ a bs, e.pc = 13 → e.kind = .rd a bs → bs = (b32 0).toBytes.map some
  recv : ∀ md a b c recv ok, e.pc = 17 → e.kind = .shfl md a b c recv ok →
    recv = b32 (g % L.block / 32)

/-- The invariant of the window's concrete states. -/
private def QW (t : TState) : Prop := t.pc < 27 ∨ Inv t

/-! ## The startup's steps -/

private theorem select_lane : ∀ tid : Fin 256,
    Ref.Startup.entryOf (BitVec.ofNat 64 (tid.val / 32)) =
      if tid.val < 128 then .dp else .worker := by decide +kernel

private theorem site_lt_Window5 (s : Startup.Site) (h : ∀ r, s ≠ .enter r) :
    Ref.Startup.Site.pc s < 27 := by
  cases s <;> first | exact absurd rfl (h _) | decide

/-- The startup's successor on a window event never enters the workers. -/
private theorem start_succ (hb : g % L.block < 256) (hlane : g % L.block < 128)
    {s d' : Startup.D} {e : Event} (hw : WfW Q L g e) (hpc : e.pc = Ref.Startup.Site.pc s.site)
    (hn : Ref.Startup.succ L g s e = some (some d')) : d'.site ≠ .enter .worker := by
  obtain ⟨site, tm, x, bw⟩ := s
  obtain ⟨pc, kd⟩ := e
  by_cases sh : site = .shfl
  · subst sh
    change pc = 17 at hpc
    cases kd <;> simp only [Ref.Startup.succ] at hn <;> try contradiction
    rename_i md a b c recv ok
    split at hn
    · rename_i y
      cases hn
      have hy := hw.recv md a b c _ ok hpc rfl
      simp only [b32, Value.bits.injEq, true_and] at hy
      have hl := select_lane ⟨_, hb⟩
      simp only at hl
      rw [hy, hl]
      simp [hlane]
    · cases hn
  · cases site <;> simp only [Ref.Startup.succ] at hn
    all_goals repeat' split at hn
    all_goals first | contradiction | (cases hn; (intro h; cases h))

/-- The startup's successor on a window event does not lose the lane. -/
private theorem start_total {s : Startup.D} {e : Event} (hw : WfW Q L g e)
    (hpc : e.pc = Ref.Startup.Site.pc s.site) : Ref.Startup.succ L g s e ≠ some none := by
  obtain ⟨site, tm, x, bw⟩ := s
  obtain ⟨pc, kd⟩ := e
  by_cases sh : site = .shfl
  · subst sh
    change pc = 17 at hpc
    cases kd <;> simp only [Ref.Startup.succ] <;> try trivial
    rename_i md a b c recv ok
    rw [hw.recv md a b c recv ok hpc rfl]
    simp [b32]
  · cases site <;> simp only [Ref.Startup.succ]
    all_goals try trivial
    all_goals repeat' split
    all_goals simp

/-- The startup keeps the zero base word on a window event. -/
private theorem start_word {s s' : Startup.D} {e : Event} (hw : WfW Q L g e)
    (hpc : e.pc = Ref.Startup.Site.pc s.site) (h0 : s.w = b32 0)
    (hn : Ref.Startup.succ L g s e = some (some s')) : s'.w = b32 0 := by
  obtain ⟨site, tm, x, bw⟩ := s
  obtain ⟨pc, kd⟩ := e
  dsimp only at h0
  subst h0
  by_cases h13 : site = .ld0
  · subst h13
    change pc = 13 at hpc
    cases kd <;> simp only [Ref.Startup.succ] at hn <;> try contradiction
    rename_i a bs
    have hb := hw.base a bs hpc rfl
    subst hb
    simp only [rebuild_b32] at hn
    split at hn <;> cases hn <;> rfl
  · cases site <;> simp only [Ref.Startup.succ] at hn
    all_goals try exact absurd rfl h13
    all_goals repeat' split at hn
    all_goals first | contradiction | (cases hn; done) | (cases hn; rfl)

/-- The startup's step on a window event, under `QW`. -/
private theorem step_start0 (hp : Pre Q L m) (hlane : g % L.block < 128) (s : Startup.D)
    (h0 : s.w = b32 0) (e : Event) (hx : T5.gatedExit Startup.enterOf (sel L g) s = none) :
    (Ref.Startup.machine Q L g).toDeferred.StepForQ QW (WfW Q L g) s e := by
  have hb : g % L.block < 256 := hp.block ▸ Nat.mod_lt g (by rw [hp.block]; decide)
  have hx' := exit_of_enterOf (T5.gatedExit_none.mp hx)
  intro t u ins hat hinv hc _ hw hf
  have hpc : e.pc = Ref.Startup.Site.pc s.site := EventFrame.fires_source_pc hf
  rcases (Ref.Startup.stepAt hp s hx').stepFor e ins hat hinv hc hf with
      (h1 | ⟨d', t', h1, h2, h3, h4⟩) | h5
  · exact absurd h1 (start_total hw hpc)
  · refine .inl ⟨d', t', h1, h2, h3, h4, ?_⟩
    have hne := start_succ hb hlane hw hpc h1
    have hw' := start_word hw hpc h0 h1
    by_cases hen : ∀ r, d'.site ≠ .enter r
    · exact .inl (by rw [h3.1]; exact site_lt_Window5 _ hen)
    · simp only [not_forall, not_not] at hen
      obtain ⟨r, hr⟩ := hen
      cases r with
      | worker => exact absurd hr hne
      | dp => exact .inr (Ref.PrologueStrict.inv_entry h3 hr ⟨_, hw'⟩)
  · exact .inr h5

/-- **A startup state of the window steps strictly** on a window event. -/
private theorem step_start (hp : Pre Q L m) (hlane : g % L.block < 128) (s : Startup.D)
    (h0 : s.w = b32 0) (n : Cls → Nat) (e : Event) :
    (lateThread Q L g).StepForQ QW (WfW Q L g) (.inl s, n) e := by
  have h : (SiteMachine.branch (Ref.Startup.machine Q L g).toDeferred (lateFragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g))).StepForQ QW (WfW Q L g) (.inl s) e :=
    SiteMachine.branch_inl_stepForQ (step_start0 hp hlane s h0 e) (lateThread_handoff5 hp)
  intro t u ins hat hinv hc hq hw hf
  exact SiteMachine.counted_stepForQ (cls := cls) (@h) n ins hat hinv hc hq hw hf

/-! ## The prologue's steps -/

/-- **A prologue state of the window steps strictly** on a window event. -/
private theorem step_pro (hp : Pre Q L m) (hg : g < L.threads) (c : Data.D) (n : Cls → Nat)
    (hs : c.c.site ≠ .exit) (hk : OkP Q L g c) (e : Event) :
    (lateThread Q L g).StepForQ QW (WfW Q L g) (proState Q L g c n) e := by
  have h1 : (Ref.PrologueVals.machine Q L g (b32 0)).StepForQ QW (WfW Q L g) c e := by
    intro t u ins hat hinv hc hq hw hf
    have hi : Inv t := by
      rcases hq with h | h
      · have := Ref.PrologueVals.pc_ge c.c.site
        have := Ref.Prologue.atD_pc hat.1
        change t.pc = Site.pc c.c.site at this
        omega
      · exact h
    rcases Ref.PrologueStrict.stepForQ hp hg c hs hk e ins hat hinv hc hi hw.p hf with
        ⟨d', t', a1, a2, a3, a4, a5⟩ | h
    · exact .inl ⟨d', t', a1, a2, a3, a4, .inr a5⟩
    · exact .inr h
  have h2 : (dataValCode5 Q L g (b32 0)).StepForQ QW (WfW Q L g) (.inl c) e :=
    SiteMachine.branch_inl_stepForQ (fun _ => h1) (dataVal_handoff5 hp hg)
  have h3 : (lateFragV Q L g (.inl (.prologue (b32 0)))).StepForQ QW (WfW Q L g) (.inl c) e :=
    h2
  have h4 : (SiteMachine.branch (Ref.Startup.machine Q L g).toDeferred (lateFragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g))).StepForQ QW (WfW Q L g)
      (.inr ⟨.inl (.prologue (b32 0)), .inl c⟩) e :=
    SiteMachine.branch_inr_stepForQ h3
  intro t u ins hat hinv hc hq hw hf
  exact SiteMachine.counted_stepForQ (cls := cls) (@h4) n ins hat hinv hc hq hw hf

/-- **Every state of the window steps strictly** on a window event. -/
private theorem win_step (hp : Pre Q L m) (hg : g < L.threads) (hlane : g % L.block < 128)
    (d : (lateThread Q L g).D) (e : Event) (hd : OkW Q L g d) :
    (lateThread Q L g).StepForQ QW (WfW Q L g) d e := by
  rcases hd with ⟨s, n, rfl, h0⟩ | ⟨c, n, rfl, hs, hk⟩
  · exact step_start hp hlane s h0 n e
  · exact step_pro hp hg c n hs hk e

/-! ## The window is closed -/

private theorem querySite_ne (tid : Nat) (d : Control.D) (k : Nat) :
    Ref.Prologue.querySite tid d k ≠ .exit := by
  unfold Ref.Prologue.querySite; split_ifs <;> (intro h; cases h)

private theorem afterInit_ne (i : Fin 12) : Ref.Prologue.afterInit i ≠ .exit := by
  unfold Ref.Prologue.afterInit; split_ifs <;> (intro h; cases h)

private theorem afterCopy_ne (d : Control.D) (tid n : Nat) (b : Fin 3) (j : Fin 4) :
    Ref.Prologue.afterCopy d tid n b j ≠ .exit := by
  fin_cases j <;> simp only [Ref.Prologue.afterCopy] <;> try (intro h; cases h)
  split_ifs <;> first | (intro h; cases h) | exact querySite_ne _ _ _

private theorem afterQuery_ne (d : Control.D) (tid : Nat) (j : Fin 64) :
    Ref.Prologue.afterQuery d tid j ≠ .exit := by
  unfold Ref.Prologue.afterQuery
  split_ifs <;> first | (intro h; cases h) | exact querySite_ne _ _ _

private theorem afterStore_ne (i : Fin 8) (j : Fin 4) : Ref.Prologue.afterStore i j ≠ .exit := by
  unfold Ref.Prologue.afterStore; split_ifs <;> (intro h; cases h)

/-- Only the barrier before the softmax steps to the exit. -/
private theorem exit_pred {c c' : Control.D} {e : Event}
    (hn : Ref.Prologue.next Q L g c e = some (some c')) (hx : c'.site = .exit) :
    c.site = .bar18 := by
  obtain ⟨s, f, l, q, n, bc⟩ := c
  cases s <;> simp only [Ref.Prologue.next] at hn
  all_goals repeat' split at hn
  all_goals first | contradiction | (cases hn; done) | (cases hn; rfl) |
    (cases hn; exact absurd hx (afterInit_ne _)) |
    (cases hn; exact absurd hx (querySite_ne _ _ _)) |
    (cases hn; exact absurd hx (afterCopy_ne _ _ _ _ _)) |
    (cases hn; exact absurd hx (afterQuery_ne _ _ _)) |
    (cases hn; exact absurd hx (afterStore_ne _ _)) |
    (cases hn; exact absurd hx (by intro h; cases h))

private theorem branch_inl_some {P : SiteMachine .deferred kernel Assumptions.all L g} {ι : Type}
    {R : ι → SiteMachine .deferred kernel Assumptions.all L g} {exit : P.D → Option ι}
    {d : P.D} {e : Event} {x : (SiteMachine.branch P R exit).D}
    (h : (SiteMachine.branch P R exit).next (.inl d) e = some (some x)) :
    ∃ d', P.next d e = some (some d') ∧ x = SiteMachine.enter P R exit d' := by
  change (P.next d e).map (Option.map _) = _ at h
  rcases hP : P.next d e with _ | _ | d' <;> rw [hP] at h <;> simp at h
  exact ⟨d', rfl, h.symm⟩

/-- **The window's states are closed under the machine's steps** on its events. -/
private theorem win_next (hp : Pre Q L m) (hlane : g % L.block < 128)
    {d d' : (lateThread Q L g).D} {e : Event} (hk : OkW Q L g d) (hw : WfW Q L g e)
    (hpc : e.pc = (lateThread Q L g).pc d) (hn : (lateThread Q L g).next d e = some (some d')) :
    OkW Q L g d' := by
  have hb : g % L.block < 256 := hp.block ▸ Nat.mod_lt g (by rw [hp.block]; decide)
  obtain ⟨dd, nn⟩ := d'
  rcases hk with ⟨s, n0, rfl, hw0⟩ | ⟨c, n0, rfl, hs, hok⟩
  · obtain ⟨hn1, -⟩ := SiteMachine.counted_next_some hn
    obtain ⟨s', hs', hd'⟩ := branch_inl_some hn1
    have hpc' : e.pc = Ref.Startup.Site.pc s.site := hpc
    have hne := start_succ hb hlane hw hpc' hs'
    have hw' := start_word hw hpc' hw0 hs'
    dsimp only at hd'
    by_cases hx : Startup.enterOf s' = none
    · left
      refine ⟨s', nn, ?_, hw'⟩
      rw [hd', SiteMachine.enter_none (T5.gatedExit_none.mpr hx)]
    · right
      obtain ⟨site, tm, x, w⟩ := s'
      cases site with
      | enter r =>
        cases r with
        | dp =>
          dsimp only at hw'
          subst hw'
          refine ⟨{}, nn, ?_, nofun, Ref.PrologueStrict.okP_init (w := b32 0)⟩
          rw [hd']
          rfl
        | worker => exact absurd rfl hne
      | _ => exact absurd rfl hx
  · obtain ⟨hn1, -⟩ := SiteMachine.counted_next_some hn
    change ((dataValCode5 Q L g (b32 0)).next (.inl c) e).map _ = _ at hn1
    rcases h2 : (dataValCode5 Q L g (b32 0)).next (.inl c) e with _ | _ | x
    · rw [h2] at hn1; cases hn1
    · rw [h2] at hn1; cases hn1
    rw [h2] at hn1
    obtain ⟨c', hc', rfl⟩ := branch_inl_some h2
    have hpc' : e.pc = Site.pc c.c.site := hpc
    obtain ⟨cc, hcn, rfl⟩ := Ref.PrologueVals.succ_split hc'
    have hx : cc.site ≠ .exit := fun h =>
      hw.p.ne573 (hpc'.trans (by rw [exit_pred hcn h]; rfl))
    have hex : dataExit5 Q L g (b32 0) cc = none := by simp [dataExit5, hx]
    right
    refine ⟨_, nn, ?_, hx, Ref.PrologueStrict.okP_next hok hw.p hpc' hc'⟩
    obtain rfl := Option.some.inj (Option.some.inj hn1)
    rw [SiteMachine.enter_none (P := Ref.PrologueVals.machine Q L g (b32 0))
      (R := fun e => softValCode5 e L g) (exit := fun d => dataExit5 Q L g (b32 0) d.c) hex]

private theorem win_init : OkW Q L g (lateThread Q L g).init := by
  refine Or.inl ⟨Startup.init L g, fun _ => 0, lateThread_init_eq, ?_⟩
  unfold Startup.init
  split <;> rfl

private theorem win_q0 : ∀ t, (lateThread Q L g).AtD (lateThread Q L g).init t →
    (lateThread Q L g).inv (lateThread Q L g).init → QW t := by
  intro t hat _
  have h := (lateThread Q L g).atD_pc hat
  rw [lateThread_init_eq] at h
  left
  rw [h]
  change Ref.Startup.Site.pc (Startup.init L g).site < 27
  unfold Startup.init
  split <;> decide

/-! ## The window's events are well formed -/

private theorem ld_site_Window5 (s : Site) (i : Fin 3) (h : Site.pc s = Site.pc (.ld i))
    : s = .ld i := by
  cases s with
  | ld j =>
    have : j = i := by revert h; revert i j; decide +revert
    exact congrArg Site.ld this
  | _ => exfalso; revert h; revert i; decide +revert

private theorem ld_range : ∀ i : Fin 3, 27 < Site.pc (.ld i) ∧ Site.pc (.ld i) < 574 := by
  decide +kernel

/-- The request load `i` returns the launch's word. -/
private theorem req_word (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hg : g < L.threads) {k : Nat} {ev : Event}
    (he : X.get (g, k) = some ev) (clean : ∀ f, ev.kind ≠ .ub f) (i : Fin 3)
    (hpc : ev.pc = Site.pc (.ld i)) {acc : Acc} {bs : List (Option Byte)}
    (hk : ev.kind = .rd acc bs) :
    rebuild 3 bs = .ok (b32 (requestWord Q (Ref.Prologue.ctaZ L g) i)) := by
  obtain ⟨pc, kd⟩ := ev
  change kd = _ at hk
  subst hk
  change pc = _ at hpc
  have rng := ld_range i
  obtain ⟨w, d, t, ins, u, ht, -, pce, hc, fire, -, -⟩ :=
    Common.RoleView.prologue_event_view5 hp hX hf he clean
      (by change 27 < pc; omega) (by change pc < 574; omega)
  have hs := ld_site_Window5 d.site i (pce.symm.trans hpc)
  change pc = d.site.pc at pce
  subst pce
  exact request_value hp hX hg i hs ht hc he fire

private theorem lb_pcs : ∀ pc ∈ Ref.PrologueStrict.blkPcs,
    pc = 197 ∨ pc = 220 ∨ pc = 241 ∨ pc = 262 ∨ pc = 283 ∨ pc = 304 := by decide

private theorem site13 (s : Startup.Site) (h : Ref.Startup.Site.pc s = 13) : s = .ld0 := by
  revert h
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem site17 (s : Startup.Site) (h : Ref.Startup.Site.pc s = 17) : s = .shfl := by
  revert h
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

/-- A clean event below pc 27 is fired from a state of the startup. -/
private theorem start_of_event (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hg : g < L.threads) {k : Nat} {ev : Event} (he : X.get (g, k) = some ev)
    (clean : ∀ f, ev.kind ≠ .ub f) (hlt : ev.pc < 27) :
    ∃ t n, V5.Frame.stateAt (thread Q L) X g k = some (some (.inl t, n)) ∧
      ev.pc = Ref.Startup.Site.pc t.site := by
  obtain ⟨s, hs, -⟩ := Frame5.good_stateU (J := fun _ _ => True)
    (fun g hg => thread_sound hp hg) hX he (fun _ f h => clean f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  have pos := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs clean
  obtain ⟨t, n, rfl⟩ := (pos ▸ state_role s).startup hlt
  exact ⟨t, n, hs, pos⟩

/-- **A clean event of a data lane that is not at the barrier before the softmax is well formed**
for the window. -/
private theorem wfw_event (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (hg : g < L.threads) {k : Nat} {ev : Event}
    (he : X.get (g, k) = some ev) (clean : ∀ f, ev.kind ≠ .ub f) (h573 : ev.pc ≠ 573) :
    WfW Q L g ev := by
  refine ⟨⟨h573, fun hpc acc bs hk => ?_, fun hpc acc bs hk => ?_, fun hpc acc bs hk => ?_,
    fun hpc acc bs hk => ?_, fun j hj hpc acc bs hk => ?_, fun hpc md a b c recv ok hk => ?_⟩,
    fun a bs hpc hk => ?_, fun md a b c recv ok hpc hk => ?_⟩
  · exact req_word hp hX hf hg he clean 0 (hpc.trans rfl) hk
  · exact req_word hp hX hf hg he clean 1 (hpc.trans rfl) hk
  · exact req_word hp hX hf hg he clean 2 (hpc.trans rfl) hk
  · obtain ⟨pc, kd⟩ := ev
    change kd = _ at hk
    subst hk
    obtain ⟨s, -, hs, -⟩ := block_page hp hX hf he (lb_pcs pc hpc)
    exact ⟨_, hs⟩
  · obtain ⟨pc, kd⟩ := ev
    change kd = _ at hk
    subst hk
    exact ⟨_, query_half hp hX hf he (j := ⟨j, hj⟩) hpc⟩
  · have site : ev.pc ∈ [202, 244, 286] := hpc
    obtain ⟨recv', ok', hev⟩ := Export.psh_event hp hX he clean site
    obtain ⟨pc, kd⟩ := ev
    have hk' := congrArg Event.kind hev
    change kd = _ at hk hk'
    subst hk
    simp only [Kind.shfl.injEq] at hk'
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hk'
    exact ⟨_, Export.psh_recv hp hX hf he site⟩
  · obtain ⟨t, n, hs, pos⟩ := start_of_event hp hX hg he clean (by omega)
    have hev := start_ev hp hX he hs clean
    unfold Startup.Ev at hev
    rw [site13 t.site (pos.symm.trans hpc)] at hev
    obtain ⟨ac, bs', heq, hl, hsz, -⟩ := hev
    rw [heq] at hk he
    simp only [Kind.rd.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact base he hl hsz
  · obtain ⟨t, n, hs, pos⟩ := start_of_event hp hX hg he clean (by omega)
    have hsite := site17 t.site (pos.symm.trans hpc)
    have hev := start_ev hp hX he hs clean
    unfold Startup.Ev at hev
    rw [hsite] at hev
    obtain ⟨recv', ok', heq⟩ := hev
    have hlen := (List.getElem?_eq_some_iff.mp he).1.le
    have ord := startup_ordinal hp hX hlen (by simp [Startup.enterOf, hsite]) hs
    rw [heq] at hk he
    simp only [Kind.shfl.injEq] at hk
    obtain ⟨-, -, -, -, rfl, rfl⟩ := hk
    exact startup_recv hp hX he ord

/-! ## The prologue is not lost -/

private theorem ld_load :
    ∀ i : Fin 3, Lib.globalLoad (Site.pc (.ld i)) (2055 + i.val) 32 = true := by
  decide +kernel

/-- The code at `pc` is an election with two destinations. -/
private def electOne (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨_, .warp ⟨.elect, _, [_, some _], [], some _⟩⟩ => true
  | _ => false

private theorem el_code : (∀ i : Fin 12, electOne (Site.pc (.el i)) = true) ∧
    ∀ (b : Fin 3) (j : Fin 4), electOne (Site.pc (.pel b j)) = true := by decide +kernel

/-- An election fires an election. -/
private theorem fires_elect {t : TState} {dst : Option Nat} {p : Nat} {mask : Opnd}
    {ty : Option DType} {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.warp ⟨.elect, ty, [dst, some p], [],
      some mask⟩)) e o) :
    (∃ mk inst ld, e.kind = .elect mk inst ld) ∨ ∃ f, e.kind = .ub f := by
  simp only [eventTmpl, warpTmpl_elect, electTmpl] at hf
  split at hf
  · simp only [Fires] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩
  · split_ifs at hf
    · simp only [Fires] at hf
      obtain ⟨inst, ld, h, -⟩ := hf
      exact .inl ⟨_, _, _, congrArg Event.kind h⟩
    · simp only [Fires] at hf
      exact .inr ⟨_, congrArg Event.kind hf.1⟩

private theorem elect_kind {pc : Nat} {ins : Instr} {t : TState} {e : Event} {o : Option TState}
    (hc : kernel.code[pc]? = some ins) (h : electOne pc = true)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    (∃ mk inst ld, e.kind = .elect mk inst ld) ∨ ∃ f, e.kind = .ub f := by
  unfold electOne at h
  rw [hc] at h
  split at h
  · rename_i gd ty dst p mk heq
    simp only [Option.some.injEq] at heq
    subst heq
    exact fires_elect hf
  · cases h

/-- **The prologue's successor on an event that is not undefined behaviour is not `none`.** -/
private theorem live_pro {c : Control.D} {t : TState} {ins : Instr} {v : Event}
    {o : Option TState} (hc : kernel.code[Site.pc c.site]? = some ins)
    (hf : Fires (Site.pc c.site) (eventTmpl Assumptions.all L g t ins.op) v o)
    (hu : ∀ f, v.kind ≠ .ub f) : Ref.Prologue.next Q L g c v ≠ none := by
  obtain ⟨s, a, y, p, won, bc⟩ := c
  cases s with
  | ld i =>
    rcases Lib.global_load_kind hc (ld_load i) hf with ⟨a', bs, hk⟩ | ⟨f, hk⟩
    · fin_cases i <;> simp [Ref.Prologue.next, hk]
    · exact absurd hk (hu f)
  | el i =>
    rcases elect_kind hc (el_code.1 i) hf with ⟨mk, inst, ld, hk⟩ | ⟨f, hk⟩
    · simp [Ref.Prologue.next, hk]
    · exact absurd hk (hu f)
  | pel b j =>
    rcases elect_kind hc (el_code.2 b j) hf with ⟨mk, inst, ld, hk⟩ | ⟨f, hk⟩
    · simp [Ref.Prologue.next, hk]
    · exact absurd hk (hu f)
  | pb b j => fin_cases j <;> simp [Ref.Prologue.next]
  | lb b h => fin_cases h <;> simp [Ref.Prologue.next]
  | st9 j => fin_cases j <;> simp [Ref.Prologue.next]
  | _ => simp [Ref.Prologue.next]

/-! ## No undefined behaviour in the window -/

/-- **No undefined behaviour in the window**: a data lane's event `k ≥ 1` with no barrier before
the softmax before it is no undefined behaviour. -/
theorem noUb_window (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {k pc : Nat} {f : Fault}
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) (hk : 1 ≤ k) (hlane : g % L.block < 128)
    (hno : ∀ j, j < k → ∀ ej, X.get (g, j) = some ej → ej.pc ≠ 573) : False := by
  have hg := V5.Frame.lt_of_get hX he
  have nu := Frame5.noUbBefore_of_get hX he
  have hC : ∀ g < L.threads, (lateThread Q L g).Sound := fun g hg => lateThread_sound hp hg
  have hW : ∀ j, 0 ≤ j → j < 0 + (k - 1 + 1) → ∀ ej, X.get (g, j) = some ej →
      WfW Q L g ej := by
    intro j _ hj ej hej
    have hjk : j < k := by omega
    exact wfw_event hp hX hf base hg hej (fun f' => nu j hjk ej hej f') (hno j hjk ej hej)
  have he' : X.get (g, 0 + (k - 1 + 1)) = some ⟨pc, .ub f⟩ := by
    rw [show 0 + (k - 1 + 1) = k by omega]; exact he
  refine absurd rfl (Frame5.noUb_strictQ_lane (C := lateThread Q L)
    (J := fun g σ => guardedTable Q L g (lateErase Q L g σ)) (Q := QW) (Wf := WfW Q L g)
    (Ok := OkW Q L g) hC hX (lateFollowed hf hg) (fun d e hd => win_step hp hg hlane d e hd)
    (fun d e d' hk hw hpc' hn => win_next hp hlane hk hw hpc' hn) (k0 := 0) (m := k - 1)
    V5.Frame.stateAt_zero win_init win_q0 he' hW ?_ ?_ f)
  · intro σ t ins _ hok _ _ hat hinv _ hc f'
    rcases hok with ⟨s, n, rfl, -⟩ | ⟨c, n, rfl, hs, hk⟩
    · have hx : Startup.enterOf s = none := T5.gatedExit_none.mp hinv.2
      exact Ref.Startup.safe_site hp hat (fun r h => by simp [Startup.enterOf, h] at hx) hc f'
    · exact Ref.PrologueStrict.safe_site hp hg hlane hat hinv.1 hk.2.2.2 hs hc f'
  · intro i d v _ _ hok hv hd _ nui hn
    have hu : ∀ f, v.kind ≠ .ub f := fun f => nui i (by omega) v hv f
    obtain ⟨t, ins, o, hat, hi, hc, hfi⟩ := Frame5.fired_siteU hC hX hv hd hu
    exfalso
    rcases hok with ⟨s, n, rfl, -⟩ | ⟨c, n, rfl, -, -⟩
    · have hx : Startup.enterOf s = none := T5.gatedExit_none.mp hi.2
      have ev := Ref.Startup.shape hp hat hc hfi
      have hs : Startup.succ L g s v = none := by
        change ((Ref.Startup.succ L g s v).map (Option.map _)).map _ = none at hn
        exact Option.map_eq_none_iff.mp (Option.map_eq_none_iff.mp hn)
      refine Startup.live_site (fun r h => by simp [Startup.enterOf, h] at hx) ev ?_ hs
      intro hl ac bs hvv hloc hsz
      subst hvv
      exact base hv hloc hsz
    · have hs : Ref.PrologueVals.succ Q L g c v = none := by
        change (((Ref.PrologueVals.succ Q L g c v).map _).map _).map _ = none at hn
        exact Option.map_eq_none_iff.mp
          (Option.map_eq_none_iff.mp (Option.map_eq_none_iff.mp hn))
      exact live_pro hc hfi hu (Option.map_eq_none_iff.mp hs)

/-! ## The state at the barrier before the softmax -/

private theorem not_573_Window5 (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    {i j : Nat} {ei ej : Event} (hij : i < j) (hei : X.get (g, i) = some ei)
    (hej : X.get (g, j) = some ej) (h : ej.pc = 573) : ei.pc ≠ 573 := by
  intro h573
  obtain ⟨o, hr⟩ := hX.thr g hg
  have := Lib.region_pc_ge_later (Lib.loClosed (L := L)) hr hij hei (by omega) hej
  omega

private theorem start_ne (s : Startup.Site) : Ref.Startup.Site.pc s ≠ 573 := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem site_573 (s : Site) (h : Site.pc s = 573) : s = .bar18 := by
  revert h
  cases s <;> try (intro _; rfl)
  all_goals (repeat' (rename_i j; revert j))
  all_goals decide +kernel

/-- **The state before a data lane's barrier before the softmax** (pc 573), without undefined
behaviour up to it, is the prologue's value state at that barrier, with the zero base word and
the launch's request words. -/
theorem bar_state (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {j : Nat} {e : Event}
    (hlane : g % L.block < 128) (he : X.get (g, j) = some e) (h573 : e.pc = 573)
    (nu : Frame5.NoUbBefore X g (j + 1)) :
    ∃ (c : Data.D) (n : Cls → Nat), V5.Frame.stateAt (lateThread Q L) X g j =
        some (some (.inr ⟨.inl (.prologue (b32 0)), .inl c⟩, n)) ∧ c.c.site = .bar18 ∧
      c.c.first = b32 (Q.qStart (Ref.Prologue.ctaZ L g)) ∧
      c.c.last = b32 (Q.qStart (Ref.Prologue.ctaZ L g + 1)) ∧
      c.c.seq = b32 (Q.seqK (Ref.Prologue.ctaZ L g)) := by
  have hg := V5.Frame.lt_of_get hX he
  have hC : ∀ g < L.threads, (lateThread Q L g).Sound := fun g hg => lateThread_sound hp hg
  have clean : ∀ f, e.kind ≠ .ub f := fun f => nu j (by omega) e he f
  obtain ⟨dn, hdn, -⟩ := Frame5.good_stateU hC hX he
    (fun pc f h => clean f (congrArg Event.kind h)) (lateFollowed hf hg j)
  have hok : OkW Q L g dn := Frame5.okAt hC hX
    (fun d e d' hk hw hpc hn => win_next hp hlane hk hw hpc hn) win_init hdn
    (fun i hi ei hei => ⟨fun f => nu i (by omega) ei hei f, wfw_event hp hX hf base hg hei
      (fun f => nu i (by omega) ei hei f) (not_573_Window5 hX hg hi hei he h573)⟩)
  have pos := Frame5.event_pcU hC hX he hdn clean
  rcases hok with ⟨s, n, rfl, -⟩ | ⟨c, n, rfl, -, hk⟩
  · exact absurd (pos.symm.trans h573) (start_ne s.site)
  · have hsite := site_573 c.c.site (pos.symm.trans h573)
    have h1 : 37 ≤ Site.pc c.c.site := by rw [hsite]; decide
    have h2 : 41 ≤ Site.pc c.c.site := by rw [hsite]; decide
    have h3 : 130 ≤ Site.pc c.c.site := by rw [hsite]; decide
    exact ⟨c, n, hdn, hsite, hk.1 h1, hk.2.1 h2, hk.2.2.1 h3⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end
end

/-! ## Prologue.Export.EntryTags -/

section

public section

/-! # The tags the softmax entry takes over from the prologue

A lane that has run its prologue without undefined behaviour and then fires the barrier before
the softmax (pc 573) is at program counter 574 in a state whose registers have the tags the
softmax's typed windows start from (`Iface.entryEnv`). Before the barrier the native value thread
machine is at the prologue's value state of the barrier (`bar_state`), whose concrete state
names these registers: the startup's (`Ref.Prologue.Entry`, kept by the frame), the request,
preload and tail words of the prologue (`Post5`), the scale (`Ref.PrologueVals.scale_at`) and
the zero base word. The barrier only moves the pc. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.V5 PTX.V5.Core

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem lookup_mem {α : Type} {l : List (Nat × α)} {r : Nat} {x : α} :
    l.lookup r = some x → (r, x) ∈ l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    intro h
    by_cases hr : (r == p.1) = true
    · simp only [List.lookup, hr] at h
      have := beq_iff_eq.mp hr
      subst this
      cases h
      exact List.mem_cons_self ..
    · simp only [List.lookup, hr] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- A register the prologue does not write keeps its startup value. -/
private theorem keep {R0 : Nat → Option Value} {s : TState} {a b : Nat} {v : Option Value}
    (fr : ∀ r, r ∉ Ref.Prologue.prologueWrites → s.regs r = R0 r)
    (hb : b ∉ Ref.Prologue.prologueWrites) (hk : a = b) (h : R0 a = v) : s.regs b = v := by
  subst hk
  exact (fr a hb).trans h

/-- The startup's registers of the entry the prologue does not write. -/
private theorem kept : ∀ r ∈ [3, 462, 463, 464, 527, 532, 2019],
    r ∉ Ref.Prologue.prologueWrites := by decide +kernel

private theorem regAt {s : TState} {a b : Nat} {v : Option Value} (hk : a = b)
    (h : s.regs a = v) : s.regs b = v := by
  subst hk
  exact h

private theorem entryEnv_regs :
    Iface.entryEnv =
      List.zip [3, 177, 199, 462, 463, 464, 478, 481, 482, 483, 484, 485, 486, 487,
        490, 525, 527, 532, 533, 610, 1912, 2019, 2023, 2024]
        ([.pred, .pred, .bits 16] ++ List.replicate 18 (.bits 32) ++ List.replicate 3 (.bits 64)) :=
  by kernel_rfl

/-- The registers of the softmax's entry at the barrier before the softmax. -/
private theorem bar_typed {c : Data.D} {s : TState}
    (hat : (Ref.PrologueVals.machine Q L g (b32 0)).AtD c s) (hsite : c.c.site = .bar18)
    (h1 : c.c.first = b32 (Q.qStart (Ref.Prologue.ctaZ L g)))
    (h2 : c.c.last = b32 (Q.qStart (Ref.Prologue.ctaZ L g + 1)))
    (h3 : c.c.seq = b32 (Q.seqK (Ref.Prologue.ctaZ L g))) : V5.Cert.EnvTyped Iface.entryEnv s := by
  have h525 := Ref.PrologueVals.scale_at hat
  obtain ⟨R0, -, -, -, -, hE, hF, hR⟩ := hat.1
  simp only [Ref.Prologue.Regs, hsite] at hR
  obtain ⟨⟨hCo, hRq, -, hPl, hTl⟩, -⟩ := hR
  obtain ⟨hX, -, -⟩ := hCo
  obtain ⟨hFirst, hLen, hPrior, hNbias, hPast7, hBiasOff, -, hNum, hLimit, -, hHead6, -⟩ := hRq
  obtain ⟨-, -, hSplit128, hArrG⟩ := hPl
  obtain ⟨hTokens, hLse, hOut, -, hZero16⟩ := hTl
  have fr : ∀ r, r ∉ Ref.Prologue.prologueWrites → s.regs r = R0 r := hF
  have e3 := keep fr (kept _ (by simp)) (show Ref.Startup.regP3 = 3 by kernel_rfl) hE.p3
  have e462 := keep fr (kept _ (by simp)) (show Ref.Startup.regTid = 462 by kernel_rfl) hE.tid
  have e463 := keep fr (kept _ (by simp)) (show Ref.Startup.regTmem = 463 by kernel_rfl)
    hE.tmem
  have e464 := keep fr (kept _ (by simp)) (show Ref.Startup.regWarp = 464 by kernel_rfl)
    hE.warp
  have e527 := keep fr (kept _ (by simp))
    (show Ref.Startup.regStrideRel = 527 by kernel_rfl) hE.strideRel
  have e532 := keep fr (kept _ (by simp)) (show Ref.Startup.regSplits = 532 by kernel_rfl)
    hE.splits
  have e2019 := keep fr (kept _ (by simp)) (show Ref.Startup.regRel = 2019 by kernel_rfl)
    hE.rel
  have hX := regAt (show Ref.Prologue.regX = 478 by kernel_rfl) hX
  have hFirst := regAt (show Ref.Prologue.regFirst = 610 by kernel_rfl) (hFirst.trans (by rw [h1]))
  have hLen := regAt (show Ref.Prologue.regLen = 481 by kernel_rfl) hLen
  have hPrior := regAt (show Ref.Prologue.regPrior = 482 by kernel_rfl) hPrior
  have hNbias := regAt (show Ref.Prologue.regNbias = 483 by kernel_rfl) hNbias
  have hPast7 := regAt (show Ref.Prologue.regPast7 = 484 by kernel_rfl) hPast7
  have hBiasOff := regAt (show Ref.Prologue.regBiasOff = 485 by kernel_rfl) hBiasOff
  have hNum := regAt (show Ref.Prologue.regNum = 486 by kernel_rfl) hNum
  have hLimit := regAt (show Ref.Prologue.regLimit = 487 by kernel_rfl) hLimit
  have hHead6 := regAt (show Ref.Prologue.regHead6 = 490 by kernel_rfl) hHead6
  have hSplit128 := regAt (show Ref.Prologue.regSplit128 = 1912 by kernel_rfl) hSplit128
  have hArrG := regAt (show Ref.Prologue.regArrG = 177 by kernel_rfl) hArrG
  have hTokens := regAt (show Ref.Prologue.regTokens = 533 by kernel_rfl) hTokens
  have hLse := regAt (show Ref.Prologue.regLse = 2024 by kernel_rfl) hLse
  have hOut := regAt (show Ref.Prologue.regOut = 2023 by kernel_rfl) hOut
  have hZero16 := regAt (show Ref.Prologue.regZero16 = 199 by kernel_rfl) hZero16
  have hlen : ∃ x, Ref.Prologue.lenV c.c = .bits 32 x :=
    ⟨_, by unfold Ref.Prologue.lenV; rw [h2]; rfl⟩
  have hprior : ∃ x, Ref.Prologue.priorV c.c = .bits 32 x :=
    ⟨_, by unfold Ref.Prologue.priorV; rw [h3]; rfl⟩
  obtain ⟨xl, hxl⟩ := hlen
  obtain ⟨xp, hxp⟩ := hprior
  rw [hxl] at hLen
  rw [hxp] at hPrior
  intro r tg hl
  have hm := lookup_mem hl
  simp only [entryEnv_regs, List.replicate_succ, List.replicate_zero, List.cons_append,
    List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [V5.Cert.VTag.sat]
  · exact ⟨_, e3, _, rfl⟩
  · exact ⟨_, hArrG, _, rfl⟩
  · exact ⟨_, hZero16, _, rfl⟩
  · exact ⟨_, e462, _, rfl⟩
  · exact ⟨_, e463, _, rfl⟩
  · exact ⟨_, e464, _, rfl⟩
  · exact ⟨_, hX, _, rfl⟩
  · exact ⟨_, hLen, _, rfl⟩
  · exact ⟨_, hPrior, _, rfl⟩
  · exact ⟨_, hNbias, _, rfl⟩
  · exact ⟨_, hPast7, _, rfl⟩
  · exact ⟨_, hBiasOff, _, rfl⟩
  · exact ⟨_, hNum, _, rfl⟩
  · exact ⟨_, hLimit, _, rfl⟩
  · exact ⟨_, hHead6, _, rfl⟩
  · exact ⟨_, h525, _, rfl⟩
  · exact ⟨_, e527, _, rfl⟩
  · exact ⟨_, e532, _, rfl⟩
  · exact ⟨_, hTokens, _, rfl⟩
  · exact ⟨_, hFirst, _, rfl⟩
  · exact ⟨_, hSplit128, _, rfl⟩
  · exact ⟨_, e2019, _, rfl⟩
  · exact ⟨_, hOut, _, rfl⟩
  · exact ⟨_, hLse, _, rfl⟩

/-- **The registers of the softmax's entry are typed** in the state after the barrier before the
softmax (which is at 574 and without a fault): the lane's prefix up to and including that
barrier has no undefined behaviour. -/
theorem entry_tags (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {j : Nat} {e : Event}
    (hlane : g % L.block < 128) (he : X.get (g, j) = some e) (h573 : e.pc = 573)
    (nu : Frame5.NoUbBefore X g (j + 1)) {t0 t1 u : TState}
    (hr : Run kernel Assumptions.all L g {} ((X.tr g).take j) (some t0))
    (hs : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t1)
    (hes : EStep kernel Assumptions.all L g t1 e (some u)) :
    u.pc = 574 ∧ u.fault = none ∧ V5.Cert.EnvTyped Iface.entryEnv u := by
  obtain ⟨c, n, hdn, hsite, h1, h2, h3⟩ := bar_state hp hX hf base hlane he h573 nu
  have hj : (X.tr g)[j]? = some e := he
  have hrun : Run kernel Assumptions.all L g {} ((X.tr g).take (j + 1)) (some u) := by
    rw [List.take_add_one, hj]
    exact run_snoc hr hs hes
  obtain ⟨s, ins, hat, -, -, hes'⟩ :=
    Frame5.post_event (fun g hg => lateThread_sound hp hg) hX he hrun hdn
  have hat' : (Ref.PrologueVals.machine Q L g (b32 0)).AtD c s := hat
  have hpc : s.pc = 573 := by
    rw [Ref.Prologue.atD_pc hat'.1, hsite]
    rfl
  obtain ⟨ins2, hc2, -, hf2⟩ := EventFrame.estep_event_source hes'
  rw [hpc] at hc2 hf2
  rw [tmpl_bar_sync hc2 Cert.Shard1.code_bar_18 (readBits_imm (n := 1) (by decide))
    (by decide)] at hf2
  obtain ⟨-, hu⟩ := hf2
  obtain rfl := Option.some.inj hu
  exact ⟨by simp [PTX.next, hpc], (Ref.Prologue.atD_fault hat'.1 : s.fault = none),
    fun r tg hl => bar_typed hat' hsite h1 h2 h3 r tg hl⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end
end

/-! ## Prologue.Export.NoUbLane -/

section

public section

/-! # No undefined behaviour in the prologue of a data lane

A data lane's undefined-behaviour event with no barrier before the softmax (pc 573) before it is
not one: at the first event it is the startup's, from the second on the strict window of
`Window5.lean` rules it out. No event before an event below pc 574 is at that barrier, since after
it the lane never returns below the softmax region (`Lib.loClosed`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- No event of the window is at the barrier before the softmax. -/
private theorem not_573_NoUbLane (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    {j k : Nat} {ej : Event} {pc : Nat} {f : Fault} (hjk : j < k) (hej : X.get (g, j) = some ej)
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) (hpc : pc < 574) : ej.pc ≠ 573 := by
  intro h573
  obtain ⟨o, hr⟩ := hX.thr g hg
  have := Lib.region_pc_ge_later (Lib.loClosed (L := L)) hr hjk (e := ej) (e' := ⟨pc, .ub f⟩) hej
    (by omega) he
  change 574 ≤ pc at this
  omega

/-- **A data lane's undefined-behaviour event has an event at 573 before it**: without one, the
lane's states up to it are the startup's and the prologue's, which are strict and safe. -/
theorem noUb_no573 (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {k pc : Nat} {f : Fault}
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) (hlane : g % L.block < 128)
    (hno : ∀ j, j < k → ∀ ej, X.get (g, j) = some ej → ej.pc ≠ 573) : False := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine absurd rfl (lane_noUb hp hX hf base (V5.Frame.lt_of_get hX he) he
      (Rest := fun _ => False) (fun j d hj => absurd hj (Nat.not_lt_zero j)) ?_
      (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim) f)
    intro σ hσ _
    rw [V5.Frame.stateAt_zero] at hσ
    obtain rfl := Option.some.inj (Option.some.inj hσ)
    exact Or.inl ⟨Startup.init L g, fun _ => 0, thread_init_eq⟩
  · exact noUb_window hp hX hf base he hk hlane hno

/-- **No data lane has undefined behaviour at a pc of the prologue.** -/
theorem noUb_prologue (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {k pc : Nat} {f : Fault}
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) (hlane : g % L.block < 128) (hpc : pc < 574) :
    False :=
  noUb_no573 hp hX hf base he hlane fun _ hj _ hej =>
    not_573_NoUbLane hX (V5.Frame.lt_of_get hX he) hj hej he hpc

end
end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end
end

/-! ## Prologue.Export.SoftStart -/

section

public section

/-! # A data lane's event from 574 on has an event at 573 before it

For a clean event, the native control state gives the publication phase. A data lane in
the softmax or epilogue has already completed its first publication barrier at pc 573.
An undefined-behaviour event without that barrier is ruled out by the strict prologue. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.Proof

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem site_lt_SoftStart (s : Site) (h : s ≠ .exit) : s.pc < 574 := by
  revert h
  cases s <;> try (intro h; exact absurd rfl h)
  all_goals (repeat' (rename_i j; revert j))
  all_goals decide +kernel

/-- **The first event of a data lane at 574 or above is preceded by an event at 573.** -/
theorem soft_start (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {k : Nat} {e : Event}
    (hlane : g % L.block < 128) (he : X.get (g, k) = some e) (hpc : 574 ≤ e.pc)
    (nu : Frame5.NoUbBefore X g k) : ∃ j < k, ∃ ej, X.get (g, j) = some ej ∧ ej.pc = 573 := by
  by_cases hub : ∃ f, e.kind = .ub f
  · obtain ⟨f, hkind⟩ := hub
    cases e with
    | mk pc kind =>
      change kind = .ub f at hkind
      subst kind
      by_contra hcon
      exact noUb_no573 hp hX hf base he hlane fun j hj ej hej h => hcon ⟨j, hj, ej, hej, h⟩
  have clean : ∀ f, e.kind ≠ .ub f := fun f h => hub ⟨f, h⟩
  have hg := V5.Frame.lt_of_get hX he
  have hk := (List.getElem?_eq_some_iff.mp he).1.le
  have hC : ∀ g < L.threads, (thread Q L g).Sound := fun g hg => thread_sound hp hg
  obtain ⟨s, hs, -⟩ := Frame5.good_stateU (J := fun _ _ => True) hC hX he
    (fun _ f h => clean f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k hg, fun _ _ => trivial⟩
  obtain ⟨_, _, _, _, hinv, _, hfire⟩ := Frame5.fired_siteU hC hX he hs clean
  have pos := EventFrame.fires_source_pc hfire
  have hphase : 0 < publication s := by
    obtain ⟨s, n⟩ := s
    rcases s with ⟨site, tm, x, w⟩ | ⟨role, d⟩
    · have hstay := T5.gatedExit_none.mp hinv.2
      have hlt : site.pc < 574 := by
        cases site <;> first | decide | cases hstay
      change e.pc = site.pc at pos
      omega
    · rcases role with (⟨w⟩ | ⟨w, x⟩) | r
      · rcases d with d | ⟨ent, d | ⟨u, d⟩⟩
        · change e.pc = d.site.pc at pos
          have hExit : d.site = .exit := by
            by_contra hne
            have := site_lt_SoftStart _ hne
            omega
          simp [publication, dataPublication, Prologue.publicationPhase, hExit]
        · change 0 < Softmax.publicationPhase d.site
          cases d.site <;> decide +revert
        · change 0 < Epilogue.publicationPhase d.site
          unfold Epilogue.publicationPhase
          split <;> omega
      · have hwide := (worker_warp hp hX hk hs).1
        exact (Nat.not_le_of_lt hlane hwide).elim
      · exact (no_stub hp hX hk hs).elim
  have hcount : 0 < ((X.tr g).take k).countP (Execution.isBarId 1) :=
    publication_prefix hp hX hg nu hs ▸ hphase
  obtain ⟨j, ej, hj, hb, hzero⟩ :=
    NamedBar.exists_ordinal (Execution.isBarId 1) ((X.tr g).take k) hcount
  have hjk : j < k := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hjk.le] at hzero
  rw [List.getElem?_take, ite_eq_left hjk] at hj
  obtain ⟨pc, cnt, md, rfl⟩ := NamedBar.isBarId_form hb
  exact ⟨j, hjk, _, hj, Export.first_barrier_pc hp hX hj hzero hlane⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

end
end
