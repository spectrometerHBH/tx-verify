-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Assembly.Correct
public import Kernels.TmlFa4Fwd.Proof.Ref.Tiles
import Kernels.TmlFa4Fwd.Proof.Ref.Facts
import Kernels.TmlFa4Fwd.Proof.Ref.FactsSched
import Kernels.TmlFa4Fwd.Proof.Ref.TraceKinds
import Kernels.TmlFa4Fwd.Proof.Ref.TraceMmaFacts
import Kernels.TmlFa4Fwd.Proof.Ref.TraceCross
import Kernels.TmlFa4Fwd.Proof.Ref.Agree
import Kernels.TmlFa4Fwd.Proof.Ref.CollPins
import Kernels.TmlFa4Fwd.Proof.Ref.Local
import Kernels.TmlFa4Fwd.Proof.Ref.LocalUb
import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoft
import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoftOpen
import Kernels.TmlFa4Fwd.Proof.Ref.ValuesCorr
import Kernels.TmlFa4Fwd.Proof.Ref.BoundRanks
import Kernels.TmlFa4Fwd.Proof.Ref.Orders
import Kernels.TmlFa4Fwd.Proof.Ref.TimeLagRings
import Kernels.TmlFa4Fwd.Proof.Ref.LdPins
import Kernels.TmlFa4Fwd.Proof.Ref.CorrStrict
import Kernels.TmlFa4Fwd.Proof.Ref.SoftStrictSites

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Assembly
open PTX PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof

variable {p : Params} {L : Launch} {m : Mem0}

private theorem tmemProto_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    (hmem : MemEvents p L X) (htrack : V5.Frame.Tracked (Thread.ctl p L) X) :
    Protocol.TmemProto L X where
  o_observed := Protocol.o_observed hp hX ht (Protocol.oLast ht)
  word_writer := by
    intro w a bs l hw hcovers hs hlo hhi
    obtain ⟨g, k, pc, bytes, href, hm, hcta, he⟩ :=
      Protocol.alloc_write_origin hp hX ht (Protocol.memFacts ht hmem) hw.intent hcovers
        ⟨hs, hlo, hhi⟩
    have hg := V5.Frame.lt_of_get hX he
    obtain ⟨j, rfl, hzero, ha⟩ := TraceMma.alloc_writer hp hX htrack hg hm he
    exact ⟨g, j, pc, .one, 512, href, hg, hm, hzero, hcta, ha⟩

/-! ## Wiring -/

private theorem rb_all (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) :
    ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X (Facts.schedS p L X) g k :=
  fun g _ k => (Facts.sched_all hp hX).2 g k

private theorem ldScan (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : Agree.LdScanPrem p L X :=
  ⟨TraceScanLd.ls_first hp hX (fun _ => Facts.follows_ld) (Facts.sched_all hp hX).2,
    TraceScanLd.ls_past hp hX (fun _ => Facts.follows_ld) (Facts.sched_all hp hX).2⟩

private theorem ldScan2 (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : Agree.LdScanPrem2 p L X :=
  ⟨TraceScanLd.ls_slot2 hp hX (fun _ => Facts.follows_ld) (Facts.sched_all hp hX).2⟩

private theorem ldScan3 (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : Agree.LdScanPrem3 p L X :=
  ⟨TraceScanLd.ls_pick hp hX (fun _ => Facts.follows_ld) (Facts.sched_all hp hX).2,
    TraceScanLd.ls_ph hp hX (fun _ => Facts.follows_ld) (Facts.sched_all hp hX).2⟩

private theorem facts_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) :
    ThreadFacts L X ∧ V5.Frame.Tracked (Thread.ctl p L) X :=
  Facts.threadFacts_all hp hX
    (fun _ ht hr => TraceLoader.ldFacts_all hp hX ht hr)
    (fun hrecv ht hr => TraceMma.mmaFacts hp hX hrecv ht hr)
    (fun hrb ht hr => TraceSoft.softFacts_all hp hX Facts.follows_soft Facts.follows_corr hrb
      (Agree.exit_bias hp hX ht Facts.follows_soft hrb
        (Agree.ldBiasTotal_of hp hX ht (ldScan3 hp hX))) ht hr)
    (fun hrb ht hr => TraceCorr.corrFacts_all hp hX Facts.follows_soft Facts.follows_corr
      Facts.follows_mma hrb (Agree.o_final hp hX ht Facts.follows_corr Facts.follows_mma hrb) ht hr)
    (fun _ ht hr => TraceEpi.epiFacts_all hp hX ht hr)

private theorem schedW (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : ∃ S, Values.SchedW p L X S :=
  ⟨Facts.schedS p L X,
    { rb := rb_all hp hX
      epi := Facts.follows_epi
      mma := Facts.follows_mma
      soft := Facts.follows_soft
      corr := Facts.follows_corr }⟩

private theorem ldOpen_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    (htr : V5.Frame.Tracked (Thread.ctl p L) X) :
    Values.LdOpen p L X (Thread.tileMap p L) :=
  have hrb := rb_all hp hX
  have hS : ∀ b, TraceScan.Follows L (Facts.schedS p L X) (.loader b)
      (TraceScanLd.ldColl p L X) (TraceScanLd.ldTotal p L) := fun _ => Facts.follows_ld
  { kv_src := fun hg hw he hk t hT => TraceScanLd.kv_src hp hX htr hS hrb
      (TraceScanLd.kvSrcAt hp hX htr hS hrb) hg hw he hk t hT
    kv_any := fun hy hw he => TraceScanLd.kv_any hp hX htr hS hrb hy hw he
    q_refs := LocalUb.NoUb.qRefs hp hX hS hrb
    bias_box := fun hg he hk hm t hT => TraceScanLd.biasBox_ld hp hX htr ht.ring
      (LocalUb.NoUb.qRefs hp hX hS hrb) Facts.follows_ld (Facts.sched_all hp hX).2
      (ldScan3 hp hX) hg he hk hm t hT }

private theorem lseLoc_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) :
    Local.Glob.LseLoc p L X (Thread.tileMap p L) :=
  fun hg hw he hk hsp t htm => ValuesCorr.lse_loc (facts_of hp hX).2 hp hX
    ⟨Local.inputWords hp hX, Values.inputWordsK hp hX, Facts.follows_corr, rb_all hp hX⟩
    hg hw he hk hsp t htm

private theorem mem_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : MemEvents p L X :=
  have hf := facts_of hp hX
  let ⟨_, hS⟩ := schedW hp hX
  Local.memEvents hp hX hf.1 hf.2 (Values.tileFacts_of hp hX hf.1 hf.2 hS)
    (Values.epiValues_of hp hX hf.2 hS) (lseLoc_of hp hX)

private theorem async_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : AsyncFacts L m X :=
  have hf := facts_of hp hX
  Local.asyncFacts hp hX hf.1 hf.2 (mem_of hp hX)
    (Values.ldValues_of hp hX hf.1 hf.2 (ldOpen_of hp hX hf.1 hf.2))

/-- The Tensor Memory facts of the value chain, from the leaf-free memory and asynchronous
facts: the operand values of the completed MMAs and the thread, hand-off and liveness facts. -/
private theorem tcCtx (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) :
    ∃ I, Values.OperandVals L X I ∧ Protocol.TcThread L X ∧ Protocol.TcHandoffs L X ∧
      Protocol.AccessLive L X := by
  have hf := facts_of hp hX
  obtain ⟨_, hS⟩ := schedW hp hX
  have ha := async_of hp hX
  have hmem := mem_of hp hX
  have hvl := Values.ldValues_of hp hX hf.1 hf.2 (ldOpen_of hp hX hf.1 hf.2)
  have hvt := Values.tileFacts_of hp hX hf.1 hf.2 hS
  have hll : Facts.LdLedgers p L X := Facts.ldLedgers hp hX
  have hst := Protocol.stagingOrders hp hX hf.1 (Orders.copyUses hp hX hf.1 hmem ha hll hvl hvt)
  have hx := Values.operandExtra_of hp hX hf.1 hmem ha (Thread.tileCover hp) hvl hst
    (Orders.KV.kvOrders' hp hX hf.1 hf.2 (Orders.KV.mmaRecv_of hp hX hll) ha)
  obtain ⟨I, hI, -⟩ := Values.operandVals hp hX ha (Thread.tileCover hp) hvl hvt hf.1 hx
  exact ⟨I, hI, Protocol.tcThread hX hf.1 (tcExtra hp hX hf.1 ha.spin
    (Protocol.corrMmaCover hp hX hf.1 ha.spin (Orders.Final.corrFinalCredit hp hX hf.1 hf.2 ha))),
    Protocol.tcHandoffs hp hX hf.1 ha.spin, Top.accessLive hp hX hf.1 (Protocol.tmemFacts hf.1)
    (tmemProto_of hp hX hf.1 hmem hf.2)⟩

/-- **The softmax lanes' score loads return FP32 numbers** (`TraceSoft.SoftLoads`), from the
score chain. -/
private theorem softLoads_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : TraceSoft.SoftLoads L X := by
  have hf := facts_of hp hX
  obtain ⟨I, hI, htc, hH, hlive⟩ := tcCtx hp hX
  intro h hh hw k pc a vals sh he
  obtain rfl := hf.1.sched.ldst_shape hh (.inl he)
  have hld : X.TLd (h, k) a vals .s32x32b := ⟨pc, he⟩
  have hp1 := (hf.1.soft.ld hh hw hld).1
  rw [Values.polls_sFull hw] at hp1
  obtain ⟨u, hu⟩ : ∃ u, Tm.sPolls L X h (warp L h / 4) k = u + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hp1).symm⟩
  have hall : ∀ v ∈ vals, (Softmax.fl32 v).isSome = true := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have := Values.score_load hp hX htc hH hlive hf.1.mma hI hf.1 hh hw hld hj hu
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at this
    rw [this]
    rfl
  simp only [Softmax.flAll, List.all_eq_true.mpr hall, ↓reduceIte, Option.isSome_some]

/-- **The softmax lanes' Bias words are accepted** (`TraceSoft.BiasWords`): each Bias read
reads two elements the loader's tensor copies wrote, through the leaf-free memory and
asynchronous facts. -/
private theorem biasWords_of' (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : TraceSoft.BiasWords p L X :=
  have hf := facts_of hp hX
  have ha := async_of hp hX
  Orders.Bias.biasWords_of hp hX hf.1 ha.spin hf.2 (mem_of hp hX) ha.tensor
    (Values.ldValues_of hp hX hf.1 hf.2 (ldOpen_of hp hX hf.1 hf.2)) (S := Facts.schedS p L X)
    Facts.follows_soft (rb_all hp hX)

/-- **The softmax lanes' open values** (`Values.SoftOpen`), from their score loads, Bias words
and guarded Bias reads. -/
private theorem softOpen_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    (htr : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∃ D, Values.SoftOpen p L X (Thread.tileMap p L) D ∧ ∀ h, IsSoft L h → 0 ≤ (D h).rs :=
  have ha := async_of hp hX
  let ⟨_, hS⟩ := schedW hp hX
  Values.softOpen_reads hp hX htr hS (softLoads_of hp hX) (biasWords_of' hp hX)
    (Orders.Bias.biasReads_of hp hX ht ha.spin htr (mem_of hp hX) ha.tensor
      (Values.ldValues_of hp hX ht htr (ldOpen_of hp hX ht htr)))

/-- **The softmax lanes' reads rebuild** (`LocalUb.Soft.SoftReads`): input words and Bias
words, through the leaf-free memory and asynchronous facts. -/
private theorem softReads_of' (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : LocalUb.Soft.SoftReads p L X :=
  have hf := facts_of hp hX
  have ha := async_of hp hX
  Orders.Bias.softReads_of hp hX hf.1 ha.spin hf.2 (mem_of hp hX) ha.tensor
    (Values.ldValues_of hp hX hf.1 hf.2 (ldOpen_of hp hX hf.1 hf.2)) (Local.inputWords hp hX)
    (Values.inputWordsK hp hX) (S := Facts.schedS p L X) Facts.follows_soft (rb_all hp hX)

/-- **The softmax lanes make no undefined behaviour and stop only at their exit**
(`LocalUb.NoUb.RoleNoUb`), from the strict softmax landings (`Ref/SoftStrictSites.lean`), the
lanes' data checks and reads, and the scan schedule. -/
private theorem softNoUb_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : LocalUb.NoUb.RoleNoUb p L X .softmax :=
  LocalUb.SoftNoUb.roleNoUb_softmax_all hp hX (S := Facts.schedS p L X) (Local.inputWords hp hX)
    Facts.follows_soft (rb_all hp hX) (softLoads_of hp hX) (biasWords_of' hp hX)
    (softReads_of' hp hX)

/-- **The correction lanes' accumulator loads return FP32 numbers** (`ValuesCorr.CorrLoads`),
given the softmax lanes' open values: by induction over a lane's events, a load reads the
accumulator after the tile before, whose correction stores of this lane precede the load and are
numbers by the lane's inputs before them. -/
private theorem corrLoads_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) {D : Nat → RowData}
    (hso : Values.SoftOpen p L X (Thread.tileMap p L) D)
    (hrs : ∀ h, Iface.IsSoft L h → 0 ≤ (D h).rs) : ValuesCorr.CorrLoads L X := by
  have hf := facts_of hp hX
  obtain ⟨S, hS⟩ := schedW hp hX
  obtain ⟨I, hI, htc, hH, hlive⟩ := tcCtx hp hX
  have hsc : ValuesCorr.Sched p L X S (TraceScan.Corr.votePredX X) :=
    ⟨Local.inputWords hp hX, Values.inputWordsK hp hX, hS.corr, hS.rb⟩
  have hss := Values.softStats_of hp hX hf.1 hf.2 hS hso
  have hmw : ValuesCorr.MaxWords L X :=
    Values.maxWords hp hX hf.2 (softLoads_of hp hX) (biasWords_of' hp hX)
  have hx : Values.CorrCommit L X := Values.corrCommit_of hX htc hf.1 hH
  intro g hg hw
  have hin := ValuesCorr.corrIn_le hp hX hf.2 hsc hf.1 hss hrs hmw g hg hw
  suffices hQ : ∀ k, ∀ i < k, ∀ pc a vals sh, At X g i ⟨pc, .tc (.ld a vals sh)⟩ →
      ∀ v ∈ vals, ∃ x, v = .float .f32 x from
    fun i pc a vals sh he => hQ (i + 1) i (Nat.lt_succ_self i) pc a vals sh he
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi pc a vals sh he
    rcases Nat.lt_or_ge i k with hik | hik
    · exact ih i hik pc a vals sh he
    obtain rfl : i = k := by omega
    obtain rfl := hf.1.sched.ldst_shape hg (.inl he)
    have hld : X.TLd (g, i) a vals .s32x32b := ⟨pc, he⟩
    obtain ⟨st, -, hcells, -, h1⟩ := htc.corr_ld hg hw.1 hw.2 hld
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hcb : Values.CorrBelow L X st (tcDataCell32 L g a j) (Tm.pArr L X g st i - 1) := by
      intro g2 k2 a2 j2 vals2 hs2 hj2 hc2 hpa
      obtain ⟨hgl, hgw⟩ := htc.tc_role (.inr hs2)
      have h8 : 8 ≤ warp L g2 := by
        by_contra h8
        have hP' := (htc.soft_st hgl (by omega) hs2).1 j2 hj2
        have hO := hcells j hj
        rw [hc2] at hP'
        unfold Tm.InP at hP'
        unfold Tm.InO at hO
        omega
      obtain rfl := Protocol.corr_cell_thread hp h8 hgw hw.1 hw.2 hc2
      have hk2 : k2 < i := by
        by_contra hge
        have := (List.take_sublist_take_left (l := X.tr g2) (show i ≤ k2 by omega)).countP_le
          (p := V5.arrivesOn (Tm.pFull L (g2 / L.block) st))
        unfold Tm.pArr V5.arrivals at hpa h1
        omega
      obtain ⟨y, hy⟩ := ValuesCorr.store_f32 hp hX hf.2 hsc hgl hw (hin k2
        (fun i' hi' => ih i' (by omega))) hs2 vals2[j2] (List.getElem_mem hj2)
      exact ⟨y, by rw [List.getElem?_eq_getElem hj2, hy]⟩
    have := Values.corr_load hp hX htc hH hlive hI hf.1 hso.link hx hg hw.1 hw.2 hld hj
      (hcells j hj) hcb
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at this
    exact ⟨_, this⟩

/-- **The correction lanes' inputs** (`ValuesCorr.CorrIn`), from the softmax lanes' open values
and the accumulator loads. -/
private theorem corrIn_all (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    (htr : V5.Frame.Tracked (Thread.ctl p L) X) :
    ∀ g < L.threads, IsCorr L g → ∀ k, ValuesCorr.CorrIn L X (Thread.tileMap p L) g k :=
  let ⟨_, hS⟩ := schedW hp hX
  let ⟨_, hso, hrs⟩ := softOpen_of hp hX ht htr
  Values.corrIn hp hX ht htr hS hso hrs
    (Values.maxWords hp hX htr (softLoads_of hp hX) (biasWords_of' hp hX))
    (corrLoads_of hp hX hso hrs)

private theorem corrNoUb (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) :
    LocalUb.NoUb.RoleNoUb p L X .correction :=
  have hf := facts_of hp hX
  CorrStrict.roleNoUb_corr hp hX hf.2 (S := Facts.schedS p L X)
    ⟨Local.inputWords hp hX, Values.inputWordsK hp hX, Facts.follows_corr, rb_all hp hX⟩
    (corrIn_all hp hX hf.1 hf.2)

private theorem values_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) :
    ∃ D, ValueFacts p L X (Thread.tileMap p L) D :=
  have hf := facts_of hp hX
  Values.valueFacts_all hp hX hf.1 hf.2 (schedW hp hX)
    ⟨ldOpen_of hp hX hf.1 hf.2, let ⟨D, h, _⟩ := softOpen_of hp hX hf.1 hf.2; ⟨D, h⟩,
      corrIn_all hp hX hf.1 hf.2⟩

private theorem noUb_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : ¬ HasUb X :=
  have hf := facts_of hp hX
  have hrb := rb_all hp hX
  LocalUb.NoUb.noUb_mixed hp hX hf.2 (softNoUb_of hp hX) (corrNoUb hp hX)
    (LocalUb.NoUb.roleSafe_mma hp hX (Local.inputWords hp hX) (Values.usedKWords_mma hp hX)
      Facts.follows_mma hrb
      (LocalUb.NoUb.mmaAllocWord hp hX hf.1 (tmemProto_of hp hX hf.1 (mem_of hp hX) hf.2)))
    (LocalUb.NoUb.roleSafe_epi hp hX (Local.inputWords hp hX) Facts.follows_epi hrb)
    (LocalUb.NoUb.roleSafe_ld_of hp hX hf.2 (fun _ => Facts.follows_ld) hrb)

private theorem locals_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : LocalSafety L m X :=
  have hf := facts_of hp hX
  let ⟨_, hv⟩ := values_of hp hX
  have hub := noUb_of hp hX
  have hrb := rb_all hp hX
  Local.localSafety hp hX hf.1 hf.2 (mem_of hp hX) hv hub
    (LocalUb.GReads.globalReads hp hX hf.2 hrb
      (Local.inputWords hp hX) (Values.inputWordsK hp hX) (Local.usedKWords hp hX)
      Facts.follows_epi Facts.follows_mma Facts.follows_soft ⟨_, Facts.follows_corr⟩
      (Facts.loaderReads_all hp hX))
    (Agree.barPcs hp hX hf.2 hub Facts.follows_corr hrb
      (Agree.softBarPcs hp hX Facts.follows_soft hrb))
    (CollPins.tcSched_all hp hX hf.1 hf.2 hub (tmemProto_of hp hX hf.1 (mem_of hp hX) hf.2)
      Facts.follows_soft Facts.follows_corr hrb)

private theorem orders_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : OrderPremises p L X :=
  have hf := facts_of hp hX
  let ⟨_, hv⟩ := values_of hp hX
  Orders.orderPremises hp hX hf.1 (mem_of hp hX) (async_of hp hX) (Facts.ldLedgers hp hX) hv
    (Orders.Bias.biasReaders hp hX hf.1 (async_of hp hX).spin hf.2)

private theorem valueOpen_of (hp : Pre p L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : Top.ValueOpen p L X (Thread.tileMap p L) :=
  have hf := facts_of hp hX
  let ⟨_, hv⟩ := values_of hp hX
  have ha := async_of hp hX
  Values.valueOpen_of
    (Values.operandExtra_of hp hX hf.1 (mem_of hp hX) ha (Thread.tileCover hp) hv.ld
      (Protocol.stagingOrders hp hX hf.1 (orders_of hp hX).staging)
      (Orders.KV.kvOrders' hp hX hf.1 hf.2 (Orders.KV.mmaRecv_of hp hX (Facts.ldLedgers hp hX))
        ha))
    (Orders.Bias.biasReads_of hp hX hf.1 ha.spin hf.2 (mem_of hp hX) ha.tensor hv.ld)

private theorem nextRest_of (hp : Pre p L m) {X : Execution}
    (hmax : Maximal L kernel Assumptions.all m X) : Time.NextRest p L X :=
  have hX := hmax.1
  have hf := facts_of hp hX
  have hrb := rb_all hp hX
  have hub := noUb_of hp hX
  have hq := tmemProto_of hp hX hf.1 (mem_of hp hX) hf.2
  CollPins.nextRest hp hX hf.2 hub hf.1 Facts.follows_epi Facts.follows_corr Facts.follows_mma
    Facts.follows_soft hrb
    (TraceScanLd.ld_warpRole_ex hp hX hf.2 hub (fun _ => Facts.follows_ld) hrb)
    (CollPins.corrWarpSched_of hp hX hf.2 hub Facts.follows_corr hrb
      (CollPins.corrSchedRest hp hmax hf.2 hub Facts.follows_corr hrb))
    (CollPins.corr_tc hp hX hf.2 hub (Local.inputWords hp hX) (Values.inputWordsK hp hX)
      Facts.follows_corr hrb)
    (CollPins.bar2ArrLag hp hX hf.2 hub hf.1 Facts.follows_soft Facts.follows_corr
      Facts.follows_mma hrb)
    (CollPins.softGroupLag_all hp hmax hf.2 hub hf.1 Facts.follows_soft Facts.follows_corr
      Facts.follows_mma hrb)
    (CollPins.mmaGroupLag_all hp hmax hf.2 hub hf.1 hq Facts.follows_mma hrb)
    (CollPins.epiGroupLag_all hp hmax hf.2 hub hf.1 (Local.inputWords hp hX) Facts.follows_epi
      hrb)
    (CollPins.ldGroupLag_main hp hmax hf.2 hub hf.1 (S := Facts.schedS p L X)
      (fun _ => Facts.follows_ld) hrb)

/-- The kernel is correct under `Pre`. -/
theorem correct_main (hp : Pre p L m) : Correct kernel Assumptions.all L m (Post p m) :=
  correct_of_contract hp (T := Thread.tileMap p L)
    { facts := fun _ hX => (facts_of hp hX).1
      tiles := ⟨Thread.tileCover hp, fun _ hX => values_of hp hX⟩
      locals := fun _ hX => locals_of hp hX
      async := fun _ hX => async_of hp hX
      mem := fun _ hX => mem_of hp hX
      progress := Time.progress_all' hp (fun _ hX => facts_of hp hX) (fun _ hX => async_of hp hX)
        (fun _ hX => Agree.lagRest_all hp hX (facts_of hp hX).2 (facts_of hp hX).1
          Facts.follows_epi Facts.follows_mma Facts.follows_soft Facts.follows_corr
          (rb_all hp hX) (ldScan hp hX)
          (Agree.ldLags_all hp hX (facts_of hp hX).2 Facts.follows_mma Facts.follows_soft
            (rb_all hp hX) (ldScan hp hX) (ldScan2 hp hX) (ldScan3 hp hX)))
        (fun _ _ hmax => nextRest_of hp hmax)
      bound := Thread.bound_all hp (fun _ hX => (facts_of hp hX).2)
      copies := Thread.copies }
    (fun _ hX => (facts_of hp hX).2)
    (fun _ hX => Orders.Final.corrFinalCredit hp hX (facts_of hp hX).1 (facts_of hp hX).2
      (async_of hp hX))
    (fun _ hX => orders_of hp hX)
    (fun _ hX => let ⟨_, hv⟩ := values_of hp hX
      Orders.operandSources hp hX (facts_of hp hX).1 (async_of hp hX) (Facts.ldLedgers hp hX) hv)
    (fun _ hX => valueOpen_of hp hX)

end PTX.Kernels.TmlFa4Fwd.Proof.Assembly
