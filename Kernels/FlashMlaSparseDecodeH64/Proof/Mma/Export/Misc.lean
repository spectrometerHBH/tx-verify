-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.BarRows.Mma
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows.Mma
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Mma
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.NcApart
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows.Mma
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.MmaFoot
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Origin
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView.Mma
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Nc
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.LenAlloc
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.MmaLane
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.EvKind
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Desc
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.LocCnt

public section
-- Merged from Bar.lean
/-! # The MMA lane's named barrier

The only named-barrier event of the MMA code is the CTA barrier `barrier.sync 12` at pc 2160,
after the block loop, without a thread count (`mma_bar`); `barRow_mma` is the row `BarRow.Mma`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A barrier event at an MMA pc is `barrier.sync 12` at pc 2160.** -/
theorem mma_bar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc b : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar b cnt mode⟩) (hr : 1850 ≤ pc ∧ pc < 2162) :
    pc = 2160 ∧ b = 12 ∧ cnt = none ∧ mode = .sync := by
  obtain ⟨d, -, ⟨hpc, hk⟩, hl, -⟩ := mma_at hp hX hFw he (fun _ h => by cases h) hr
  obtain ⟨site, l0, l1, neg, cnt', pha, par⟩ := d
  cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hk
  case outBar => exact ⟨hpc, hk⟩
  case leave i => exact absurd rfl (hl i)

/-- **Row `BarRow.Mma`**: a barrier event of the MMA lane is `everyone_sync` at 2160. -/
theorem barRow_mma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : BarRow.Mma P L X := by
  intro g k e _ he hat hb
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | bar id cnt md =>
    obtain ⟨-, hlo, hhi⟩ := hat
    obtain ⟨hpc, rfl, rfl, rfl⟩ := mma_bar hp hX hFw he ⟨hlo, hhi⟩
    exact ⟨hpc, rfl⟩
  | _ => simp [Execution.isBar] at hb

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Mem.lean
/-! # The MMA warp's memory accesses

`memRow_mma` (`MemRow.Mma`): from the shape table (`Mma/Ev.lean`, through
`mma_at`), case by site. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A memory event is no undefined behaviour. -/
private theorem memEvent_ub {e : Event} (hm : MemRow.MemEvent e) : ∀ f, e.kind ≠ .ub f := by
  rcases hm with ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨a, o, n, h⟩ <;> intro f hf <;>
    rw [h] at hf <;> cases hf

/-- **Row `MemRow.Mma`**. -/
theorem memRow_mma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MemRow.Mma P L X := by
  intro g k e _ he hat hm
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, -, ⟨-, hE⟩, hl, -⟩ := mma_at hp hX hFw he (memEvent_ub hm) ⟨hlo, hhi⟩
  obtain ⟨site, l0, l1, neg, cnt', pha, par⟩ := d
  obtain ⟨pc, kd⟩ := e
  rcases hm with ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, o, n, rfl⟩ <;>
    cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE ⊢
  all_goals exact absurd rfl (hl _)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Nc.lean
/-! # The MMA warp's `.nc` reads are allocated

The MMA warp's two `.nc` reads are its length loads (pcs 1876 and 1886), whose pointers are set:
each reads the four bytes of its row of the array (`Mma.read_topk`, `Mma.read_extra`), which
`Pre` allocates (`paramTopkLen`, `paramExtraTopkLen`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The MMA warp's `.nc` read covers allocated bytes only.** -/
theorem mma_ncAlloc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MmaAt L g e.pc) {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc a bs)
    (l : Loc) (hc : a.Covers l) : NcRead P m l := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, ⟨-, hK⟩, hl, hso, t, ins, o, hat', hc', hf⟩ :=
    RoleView.mma_fired_at hp hX hFw he hub ⟨hlo, hhi⟩
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv, hk] at hK
  all_goals try exact absurd rfl (hl _)
  · obtain ⟨x, hx⟩ := Mma.ptr_of_ne (hso.1 rfl)
    obtain ⟨bs', hr⟩ := Mma.read_topk hp hx hat' hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    exact len_alloc_topk hp (ctaid_lt hp g).2 hx hk hr l hc
  · obtain ⟨x, hx⟩ := Mma.ptr_of_ne (hso.2.1 rfl)
    obtain ⟨bs', hr⟩ := Mma.read_extra hp hx hat' hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    exact len_alloc_extra hp (ctaid_lt hp g).2 hx hk hr l hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Tmem.lean
/-! # The MMA warp's `tcgen05` events

`tmemRow_mma`: a `tcgen05` event of the MMA warp is the fence, a `128x256b` copy to its column, a
commit of group one or an MMA with its Tensor Memory operands (the shape table `Mma/Ev.lean`,
through `mma_at`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `TmemRow.Mma`**. -/
theorem tmemRow_mma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : TmemRow.Mma P L X := by
  intro g k e c _ he hat hk
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, -, ⟨hpc, hE⟩, hl, -⟩ :=
    mma_at hp hX hFw he (fun _ h => by rw [hk] at h; cases h) ⟨hlo, hhi⟩
  have hnu : ∀ f, e.kind ≠ .ub f := fun _ h => by rw [hk] at h; cases h
  obtain ⟨site, l0, l1, neg, cnt', pha, par⟩ := d
  unfold TmemRow.MmaTc
  cases site
  case qCopy i =>
    rcases hE with ⟨s, h1, h2, h3, h4, h5, -⟩ | ⟨f, hf⟩
    · exact .inr (.inl ⟨s, i.val, i.isLt, hpc, h1, h2, h3, h4, h5⟩)
    · exact absurd hf (hnu f)
  case qk i =>
    rcases hE with ⟨s, h1, h2, h3, h4, -⟩ | ⟨f, hf⟩
    · exact .inr (.inr (.inr (.inl ⟨s, i.val, i.isLt, hpc, h1, h2, h3, h4⟩)))
    · exact absurd hf (hnu f)
  case pv i =>
    rcases hE with ⟨s, h1, h2, h3, h4, -⟩ | ⟨f, hf⟩
    · refine .inr (.inr (.inr (.inr ⟨s, _, i.val, i.isLt, hpc, h1, fun h => ?_, h2, h3, h4⟩)))
      simp only [Mma.pvAcc, show ¬ i.val < 2 by omega, ↓reduceIte]
    · exact absurd hf (hnu f)
  case leave i => exact absurd rfl (hl i)
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, hk] at hE
  case qFence | qCopyFence | kvFence | soFence => subst hE; exact .inl hk
  case qCopyCommit | qkCommit | pvCommit =>
    obtain ⟨s, rfl, -, h2, -⟩ := hE; exact .inr (.inr (.inl ⟨s, hk, h2⟩))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from CpAddr.lean
/-! # The source of the MMA lane's copy to column `256 + 8 k` is `keyDesc S k`

Copy `k` of the prologue copies to column `256 + 8 k` from the descriptor `keyDesc S k`
(`mma_cp_addr`): the copy to a given column has the source of the same index. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **A copy of the lane to column `256 + 8 k` has the source of copy `k`.** -/
theorem mma_cp_addr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i pc : Nat} {c : TcCopy.Spec}
    (hi : X.get (g, i) = some ⟨pc, .tc (.cp c)⟩) (hr : 1850 ≤ pc ∧ pc < 2162) {k : Nat}
    (ha : c.address = 256 + 8 * k) :
    c.src = MmaFoot.keyDesc L.sharedBase k := by
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, hw⟩ := mma_at hp hX hFw hi (fun _ h => by cases h) hr
  have hg : g < L.threads := Frame.lt_of_get hX hi
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp only [Mma.EvK] at hE
  case qCopy k' =>
    rcases hE with ⟨s', hk', hsh, hfmt, haddr, hct, hsrc⟩ | ⟨f, hf⟩
    · cases hk'
      rw [Mma.cpW_decode hp k'.isLt] at hsrc
      have hkk : k = k'.val := by
        simp only [Mma.cpCol] at haddr
        omega
      rw [← hkk] at hsrc
      exact (Option.some.inj hsrc).symm
    · cases hf
  case leave k => exact absurd rfl (hl k)
  all_goals simp [Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Origin.lean
/-! # The MMA warp's query loads: their box origin

A tensor load of the MMA warp is one of the eight query loads; its box starts at column `64 c`,
head `0` of the query row and batch of the lane's CTA (`%ctaid.x`, `%ctaid.y`), and is a tile
(no gather rows). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The origin of a query load**: a tensor load of the MMA warp has the origin
`(64 c, 0, %ctaid.x, %ctaid.y)` for a `c < 8` and no gather rows. -/
theorem mma_loadOrigin (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.MmaAt L g e.pc) {a : Nat} {s : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a s) :
    s.rows = none ∧ ∃ c < 8, BoxOrigin s.origin [64 * c, 0, ctaidX L g, ctaidY L g] := by
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, -, ⟨-, hE⟩, hlv, -⟩ :=
    mma_at hp hX hFw he (fun _ h => by rw [hk] at h; cases h) ⟨hlo, hhi⟩
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases site
  case qLoad i =>
    rcases hE with ⟨a', s', hk', -, -, -, -, -, hrows, hor⟩ | ⟨f, hf⟩
    · cases hk'
      exact ⟨hrows, i.val, i.isLt, hor⟩
    · cases hf
  case leave i => exact absurd rfl (hlv i)
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from QLoadSpec.lean
/-! # The query loads of the MMA warp: map, box and origin

A tensor load of the MMA warp is load `a < 8` of the query (`mma_qLoad_spec`): it reads through
the query map, its box starts at feature `64 a` of head 0 of query `ctaid.x` of batch `ctaid.y`,
it has no row coordinates, and its shared box starts `8192 a` bytes after the shared base, in the
issuing CTA. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The spec of a query load**: its index `a < 8`, the query map, the shared box at
`S + 8192 a` of the issuing CTA, no row coordinates, and the box origin `(64 a, 0, q, e)`. -/
theorem mma_qLoad_spec (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc al : Nat} {s : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue al s⟩) (hat : MbarRow.MmaAt L g pc) :
    ∃ a < 8, (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
        ⟨3, mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass⟩ ∧
      s.sharedBase = ⟨.shared, g / L.block, L.sharedBase + 8192 * a⟩ ∧ s.rows = none ∧
      BoxOrigin s.origin [64 * a, 0, ctaidX L g, ctaidY L g] := by
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, -, ⟨-, hE⟩, hlv, -⟩ :=
    mma_at hp hX hFw he (fun _ h => by cases h) ⟨hlo, hhi⟩
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site
  case qLoad i =>
    simp only [Mma.EvK] at hE
    rcases hE with ⟨a', s', hk', -, -, hsb, -, ⟨bb, hb, hmap⟩, hrows, horg⟩ | ⟨f, hf⟩
    · cases hk'
      refine ⟨i.val, i.isLt, ?_, hsb, hrows, horg⟩
      rw [hp.param1Object, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨-, rfl⟩ := hb
      rw [hp.mapQBind] at hmap
      exact (Option.some.inj hmap).symm
    · cases hf
  case leave i => exact absurd rfl (hlv i)
  all_goals simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from QUt.lean
/-! # The `qUtccp` wait comes before every MMA

An MMA of the MMA lane (QK or PV) follows the lane's one successful poll of `qUtccp` (pc 1983):
the lane has made exactly one successful poll of `qUtccp` before it (`mma_mma_qUt`), from the
role's counts at the MMA sites. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **An MMA of the lane follows its poll of `qUtccp`**: one successful poll of `qUtccp` of its
CTA precedes the MMA. -/
theorem mma_mma_qUt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i pc dc : Nat} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.get (g, i) = some ⟨pc, .tc (.mma dc sp acc mask)⟩) (hat : MmaAt L g pc) :
    okPolls (mbarLoc L (g / L.block) .qUtccp) ((X.tr g).take i) = 1 := by
  obtain ⟨hw, hlo, hhi⟩ := hat
  obtain ⟨d, hR, ⟨hpc, hE⟩, hl, -⟩ := mma_at hp hX hFw hi (fun _ h => by cases h) ⟨hlo, hhi⟩
  have hc := hR (take_noUb hX hi)
  have hP := lane4_okPolls hp hX hFw hw i (loc L g .qUtccp)
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hE
  case leave s => exact absurd rfl (hl s)
  all_goals
    obtain ⟨-, hn⟩ := (Mma.core_loop (by rfl)).mp hc
    have hn1 := hn (.acq (loc L g .qUtccp)) (by simp)
    simp only at hn1
    rw [← hP] at hn1
    simp only [loc] at hn1 ⊢
    rw [hn1]
    simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt, Mma.obj_qTma hp, Mma.obj_qUt hp,
      Mma.obj_ready hp, Mma.obj_so hp, Mma.useAt, ringUses, Mma.mloc_eq_iff, Mma.ind]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
