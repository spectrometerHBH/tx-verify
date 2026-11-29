-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Common.Export.Mbar
public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Common.ReadFacts
public import Kernels.InklingRelDecode.Proof.Common.UbPrefix
public import Kernels.InklingRelDecode.Proof.Iface.LateValues
public import Kernels.InklingRelDecode.Proof.Iface.Regions
public import Kernels.InklingRelDecode.Proof.Iface.MbarRows
public import Kernels.InklingRelDecode.Proof.Lib.TcDataEvent
public import Kernels.InklingRelDecode.Proof.Protocol.Mbar.InitFirst
public import Kernels.InklingRelDecode.Proof.Protocol.OFinal.Obj
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.GlobalWrites
public import Kernels.InklingRelDecode.Proof.Protocol.Tmem.AccSource
public import Kernels.InklingRelDecode.Proof.Protocol.Tmem.QkStore
public import Kernels.InklingRelDecode.Spec
public import Lemmas.Tmem.AccessCp
public import Lemmas.Tmem.Tmem1Protocol
import Kernels.InklingRelDecode.Proof.Common.Export.RegLedger
import Kernels.InklingRelDecode.Proof.Common.Export.Tmem
import Kernels.InklingRelDecode.Proof.Lib.BarOne
import Kernels.InklingRelDecode.Proof.Lib.StaticPoll
import Kernels.InklingRelDecode.Proof.Lib.KvBox
import Kernels.InklingRelDecode.Proof.Lib.LeafMiscA
import Kernels.InklingRelDecode.Proof.Lib.NoEvents
import Kernels.InklingRelDecode.Proof.Lib.ReadKinds
import Kernels.InklingRelDecode.Proof.Lib.RegSchedule
import Kernels.InklingRelDecode.Proof.Lib.StaticCode
import Kernels.InklingRelDecode.Proof.Lib.WarpGuard
import Kernels.InklingRelDecode.Proof.Mma.Export.Columns
import Kernels.InklingRelDecode.Proof.Protocol.Alloc.Access
import Kernels.InklingRelDecode.Proof.Protocol.Alloc.Mbar
import Kernels.InklingRelDecode.Proof.Protocol.Alpha.Agree
import Kernels.InklingRelDecode.Proof.Protocol.Bar.AlignedExit
import Kernels.InklingRelDecode.Proof.Protocol.Bar.AlignedLanes
import Kernels.InklingRelDecode.Proof.Protocol.Bar.CtaMismatch
import Kernels.InklingRelDecode.Proof.Protocol.Bar.One
import Kernels.InklingRelDecode.Proof.Protocol.KV.Lag
import Kernels.InklingRelDecode.Proof.Protocol.Life.Commit
import Kernels.InklingRelDecode.Proof.Protocol.Life.Loads
import Kernels.InklingRelDecode.Proof.Protocol.Life.Mma
import Kernels.InklingRelDecode.Proof.Protocol.Life.Scores
import Kernels.InklingRelDecode.Proof.Protocol.Life.Use
import Kernels.InklingRelDecode.Proof.Protocol.Mbar.ScalarFaults
import Kernels.InklingRelDecode.Proof.Protocol.Shared.BaseOrder
import Kernels.InklingRelDecode.Proof.Protocol.Shared.GlobalInject
import Kernels.InklingRelDecode.Proof.Protocol.Shared.GlobalReads
import Kernels.InklingRelDecode.Proof.Protocol.Shared.KvCopyForm
import Kernels.InklingRelDecode.Proof.Protocol.Shared.KvOrder
import Kernels.InklingRelDecode.Proof.Protocol.Shared.OperandRead
import Kernels.InklingRelDecode.Proof.Protocol.Shared.Ordered
import Kernels.InklingRelDecode.Proof.Protocol.Shared.QueryOrder
import Kernels.InklingRelDecode.Proof.Protocol.Shared.ReadValues
import Kernels.InklingRelDecode.Proof.Protocol.Shared.RoleOrder
import Kernels.InklingRelDecode.Proof.Protocol.Shared.ScratchButterfly
import Kernels.InklingRelDecode.Proof.Protocol.Shared.ScratchOrdered
import Kernels.InklingRelDecode.Proof.Protocol.Shared.ScratchPlace
import Kernels.InklingRelDecode.Proof.Protocol.Shared.TileWriters
import Kernels.InklingRelDecode.Proof.Protocol.Tc.Exit
import Kernels.InklingRelDecode.Proof.Protocol.Tc.Operand
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.ASource
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.AccessInfo
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.AllocBefore
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.AsyncDone
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.LdSource
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.LdstBefore
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.PvStore
import Kernels.InklingRelDecode.Proof.Protocol.Warp.PollSync
import Kernels.InklingRelDecode.Proof.Top.Safe.UbWeaken
import Lemmas.Kernel.Frame
import Lemmas.Kernel.Safety.Init
import Lemmas.Step.CtaBarNamed

public section

/-! # Consolidated Inkling `Top/Safe/Base` -/

namespace PTX.Kernels.InklingRelDecode.Proof.Top

section -- NoTma
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noTma (hp : Pre Q L m)
    {X : Execution} (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) : ¬ TmaUnsafe L m X := by
  have fault : ∀ c < L.grid, ∀ j : Fin 12, 6≤j.val → j.val<11 →
      ∀ r ∈ X.objects ⟨.shared,c,L.sharedBase+MbarRow.initOffset j⟩, ¬ r.fault.isSome := by
    intro c hc j low high r hr
    obtain ⟨o,off⟩ := Protocol.Scalar.slot_object j low high
    have loc : (⟨.shared,c,L.sharedBase+MbarRow.initOffset j⟩ : Loc)=o.loc L c := by
      simp only [Protocol.Scalar.Object.loc,off]
    rw [loc] at hr
    have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
    simp [Protocol.Scalar.fault_free hp hX hf rows init words hc o r hr]
  rintro (⟨l,r,hr,bad⟩|⟨l,r,hr,bad⟩|⟨e,a,w,i,l,c,b,intent,ini,hit,over,bad,_⟩|bulk|mask)
  · obtain ⟨c,hc,j,rfl⟩ := Protocol.Mbar.record_loc hX rows init hr
    by_cases scalar : 6≤j.val
    · by_cases recurrent : j.val<11
      · exact fault c hc j scalar recurrent r hr bad
      · obtain rfl : j=11 := Fin.ext (by have := j.isLt; change j.val=11; omega)
        have free := Protocol.OFinal.fault_free hp hX hf rows init (c := c) r hr
        simp [free] at bad
    · let s : Fin 3 := ⟨j.val/2,by omega⟩
      have ring := Protocol.KV.ready_slot hp hX hf rows init hc s
      have fits := Protocol.KV.slot_fits (Q := Q) (X := X) (L := L) (c := c) (s := s)
      have layout : ∀ i : Fin 12, i.val<6 → ∀ u : Fin 3, i.val/2=u.val →
          MbarRow.initOffset i=Iface.kvReady u ∨ MbarRow.initOffset i=Iface.kvEmpty u := by decide
      have addr := layout j (by omega) s rfl
      have free := SingleTmaRing.fault_free hX ring fits (r := r)
        (addr.imp (congrArg (fun off => Loc.mk .shared c (L.sharedBase+off)))
          (congrArg (fun off => Loc.mk .shared c (L.sharedBase+off)))) hr
      simp [free] at bad
  · exact bad (Protocol.Mbar.published hX rows init hr)
  · obtain ⟨pc,get⟩ := ini
    obtain ⟨j,_,rfl,_⟩ := Protocol.Mbar.init_info rows (Frame.lt_of_get hX get) get
    have ⟨space,_,lo,hi⟩ := over
    have bounds : ∀ j : Fin 12, 213216≤MbarRow.initOffset j ∧ MbarRow.initOffset j+8≤213336 :=
      by decide
    have off := bounds j
    dsimp [MbarRow.loc] at space lo hi
    exact Protocol.Shared.arena_clear hp hX hf intent hit space (by omega) (by omega)
  · exact not_cpAsyncOverlap_of_none (fun _ _ ⟨_,he⟩ _ => Lib.no_copy hX he) bulk
  · exact not_maskedRangeUnalloc_of_none (fun _ _ _ ⟨_,he⟩ _ => Lib.no_copy hX he) mask
end

section -- NoTmemInstruction
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- Every completed MMA's unmasked result cells have a derived value. -/
@[expose] def Safe.Completed (L : Launch) (X : Execution) : Prop :=
  ∀ i d s acc mask, X.MmaIssue i d s acc mask → TcMma.CompletedValues L Assumptions.all X i

/-- **ERR-TC-MMA**: MMA and copy instances are valid, given the values of the completed MMAs. -/
theorem Safe.noTmemInstruction (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hCV : Safe.Completed L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ¬ TcMma.InstructionUnsafe L Assumptions.all X :=
  fun hU => hU ⟨fun i d s acc mask hi => by
    obtain ⟨g, k⟩ := i
    obtain ⟨pc, he⟩ := hi
    exact ⟨Mma.Export.issue_shape hp hX hf base he, hCV _ _ _ _ _ ⟨pc, he⟩⟩,
    fun i c hi => (Lib.no_cp hX i c hi).elim, Lib.collectorSafe_mma hX⟩
end

section -- NoTmemSource
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The mbarrier records do not fault**, so the Tensor Core order is acyclic. -/
theorem Safe.guarded (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) : SyncGuarded L kernel X :=
  Lib.guardedOfNoObjectFault hX fun l r hr => by
    cases hf' : r.fault with
    | none => rfl
    | some f => exact absurd (.inl ⟨l, r, hr, by simp [hf']⟩) (Safe.noTma hp hX hf rows init)

/-- **ERR-TMEM-READ-SOURCE**: Tensor Memory reads have a source. -/
theorem Safe.noTmemSource (hp : Pre Q L m) {X : Execution}
    (base : Iface.BaseRead L X) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : ¬HasUb X) (safe : ¬Race L X) (rows : MbarRows Q L X)
    (init : Protocol.Mbar.InitRows L X) (hCV : Safe.Completed L X) :
    ¬ TcMma.SourceUnsafe L Assumptions.all X := by
  unfold TcMma.SourceUnsafe
  rw [not_not, TcMma.sourceSafe_iff]
  have hG := Safe.guarded hp hX hf rows init
  have hws : TcMma.WritesSafe L X := not_not.mp
    (Tmem.writes_safe hp hX hf base (Tmem.qk_store_order hp hX hf safe base rows init)
      (Tmem.pv_store_order hp hX hf safe base rows init))
  have ht := Export.tmem_facts hp hX hf base
  have hcv : ∀ {r : EvId} {cell : TcMma.Cell}, ∀ i d s acc mask, X.MmaIssue i d s acc mask →
      X.MmaCell i cell → TcMma.WriteBefore L X i r → TcMma.CompletedValues L Assumptions.all X i :=
    fun i d s acc mask hi _ _ => hCV i d s acc mask hi
  have hmd : Tmem.AccessCp.AsyncDoneDealloc L X := Tmem.async_done hp hX hf rows init base
  refine ⟨fun e j cell hl => by
      obtain ⟨s, v, h1, h2, -⟩ :=
        Tmem.ld_source_done hp hX hf (.of_noUb hu) safe base rows init hG hws ht hcv hl
      exact ⟨s, v, h1, h2⟩,
    fun i cell hd hc => ?_, fun i cell _ hc =>
    Tmem.a_source hp hX hf (.of_noUb hu) safe base rows init hG hws ht hmd hcv hc⟩
  by_cases hfirst : ∃ d s mask, X.get i = some ⟨Lib.pvIssue 0, .tc (.mma d s true mask)⟩
  · obtain ⟨g, kp⟩ := i
    obtain ⟨d, s, mask, e⟩ := hfirst
    exact Tmem.acc_source hp hX hf safe base rows init hG hws ht hmd hcv hd hc
      (Tmem.acc_first hp hX hf (.of_noUb hu) base hc e)
  · obtain ⟨g, kp⟩ := i
    exact Tmem.acc_source hp hX hf safe base rows init hG hws ht hmd hcv hd hc
      (Tmem.acc_prev hp hX hf (.of_noUb hu) base hc fun d s mask e => hfirst ⟨d, s, mask, e⟩)
end

section -- NoAssumptionUb
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noAssumptionUb (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (placed : Protocol.Shared.OutputPlaced Q X) :
    ¬ (∃ a ∈ Assumptions.all, a.ub L m X) := by
  have hin : ¬ Assumptions.inputReadOnly.ub L m X := by
    rintro ⟨P,ref,a,l,other,intent,cover,gl,_,hit⟩
    obtain ⟨o,lse,ob,lb⟩ := Lib.out_pinned hp other
    obtain ⟨na,nb⟩ := other.outputsApart _ hit
    rw [o,ob] at na
    rw [lse,lb] at nb
    exact (Protocol.Shared.output_intent hp hX placed intent cover gl).elim na nb
  rintro ⟨a, ha, hu⟩
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact (show False from hu)
    | exact hin hu
end

section -- NoRace
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- The conflicts of a pair the class guard admits are ordered at every byte: every conflict is
ordered (`Protocol.Shared.role_ordered`, `mbar_ordered`, `query_ordered`, `kv_ordered`,
`base_ordered`, `scratch_ordered`, with `warp_stores_equal` for the stores of one warp, whose first
stage is `alpha_agree`) or an input read of global memory or two stores of one epilogue site. The
kernel has no atomic and no `.relaxed`/`.acquire`/`.release`/`.volatile` access outside the
mbarriers. -/
theorem Safe.ordered (hp : Pre Q L m)
    {X : Execution} (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (gr : Iface.GlobalReads Q X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    {e f a b l} (con : Conflict X e f a b) (ca : a.Covers l) (cb : b.Covers l)
    (ne : ¬ SameValueWrites X e f a b) (guard : ¬ (a.SameFootprint b ∧ MorallyStrong L X e f a b)) :
    ByteCausality L X l e f ∨ ByteCausality L X l f e := by
  by_cases reg : Iface.InRole L l ∨ Iface.InMbar L l ∨ Iface.InQ L l ∨ Iface.InKv L l ∨
      Iface.InBase L l
  · rcases reg with word|mbar|query|kv|base
    · exact Protocol.Shared.role_ordered hp hX hf e f a b l con ca cb word ne
    · exact Protocol.Shared.mbar_ordered hp hX e f a b l con ca cb mbar ne
    · exact Protocol.Shared.query_ordered hp hX hf e f a b l con ca cb query ne
    · exact Protocol.Shared.kv_ordered hp hX hf rows init words
        hu e f a b l con ca cb kv ne
    · exact Protocol.Shared.base_ordered hp hX hf rows init words
        hu e f a b l con ca cb base ne
  by_cases gw : l.space = .global
  · exfalso
    obtain ⟨_,we,wf,ie,jf,hw,_⟩ := con
    cases we <;> cases wf
    · simp at hw
    · have inp := gr e a l ie ca gw
      exact nub ⟨Q,f,b,l,hp,jf,cb,gw,inp.2.1,inp.2.2⟩
    · have inp := gr f b l jf cb gw
      exact nub ⟨Q,e,a,l,hp,ie,ca,gw,inp.2.1,inp.2.2⟩
    · obtain ⟨i,pc,bs,rfl,geti,si⟩ := Protocol.Shared.global_writer hp hX ie (ca.1.symm.trans gw)
      obtain ⟨j,pc',bs',rfl,getj,sj⟩ := Protocol.Shared.global_writer hp hX jf
        (cb.1.symm.trans gw)
      have site : ∀ {p}, p ∈ Protocol.Shared.outputSites → Protocol.Shared.IsStoreSite p := by
        intro p hp'
        simp only [Protocol.Shared.outputSites, List.mem_cons, List.mem_map, List.mem_range] at hp'
        rcases hp' with rfl | ⟨n,hn,rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨n,hn⟩,rfl⟩
      obtain ⟨same,fp⟩ := Protocol.Shared.store_pair hp hX hf geti getj (site si) (site sj) ca cb
      exact guard ⟨fp,Or.inl ⟨i,j,rfl,rfl,same⟩,Iff.rfl,a,b,rfl,rfl,fp⟩
  · have off : ¬(Iface.InRole L l ∨ Iface.InQ L l ∨ Iface.InKv L l ∨ Iface.InBase L l) :=
      fun x => reg (by rcases x with x|x|x|x <;> simp [x])
    obtain ⟨_,we,wf,ie,jf,hw,_⟩ := id con
    have scratch : Iface.InCount L l ∨ Iface.InScratch L l := by
      cases we <;> cases wf
      · simp at hw
      · exact Protocol.Shared.write_place hp hX hf jf cb gw off
      · exact Protocol.Shared.write_place hp hX hf ie ca gw off
      · exact Protocol.Shared.write_place hp hX hf ie ca gw off
    exact Protocol.Shared.scratch_ordered hp hX hf
      (Protocol.Shared.warp_stores_equal hp hX hf (Protocol.Shared.alpha_agree hp hX hf))
      e f a b l con ca cb scratch ne

theorem Safe.noRace (hp : Pre Q L m)
    {X : Execution} (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (gr : Iface.GlobalReads Q X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ¬ Race L X := by
  rintro ⟨e,f,a,b,l,con,size,ca,weak,left,right,ne⟩
  have cb := (size.covers l).mp ca
  exact (Safe.ordered hp hX hf rows init words hu gr nub con ca cb ne
    fun ⟨_,ms⟩ => weak ms).elim left right
end

section -- NoMixed
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- No mixed-size conflict: pairs of different footprints pass the guard of
`Safe.ordered`. -/
theorem Safe.noMixed (hp : Pre Q L m)
    {X : Execution} (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (words : RoleBytes L X)
    (hu : ¬ HasUb X) (gr : Iface.GlobalReads Q X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ¬ Mixed L X := by
  rintro ⟨e,f,a,b,l,con,diff,ca,cb,left,right⟩
  have ne : ¬ SameValueWrites X e f a b := fun ⟨_,_,eq,_⟩ => diff eq
  exact (Safe.ordered hp hX hf rows init words (.of_noUb hu) gr nub con ca cb ne
    fun ⟨eq,_⟩ => diff eq).elim left right
end

section -- NoUninit
open PTX

theorem Safe.noUninit {L X} (init : Protocol.Mbar.InitRows L X) : ¬ MbarUninit L X := by
  rintro ⟨i,l,use,ordinary,missing⟩
  obtain ⟨ev,he,operand⟩ := Frame.usesMbar_mbarOf use
  exact missing (init.publication he operand (Frame.usesMbar_not_init he ordinary))
end

section -- NoUnalloc
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noUnalloc (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) (gr : Iface.GlobalReads Q X)
    (placed : Protocol.Shared.OutputPlaced Q X) : ¬ Unalloc m X := by
  rintro (⟨ref,a,l,⟨w,hi⟩|⟨i,bs,-,pc,nc⟩,cov,none⟩|⟨e,mb,l,hu,cov,none⟩)
  · cases w
    · exact Protocol.Alloc.read_alloc hp hX hf gr hi cov none
    · exact Protocol.Alloc.write_alloc hp hX hf placed hi cov none
  · exact Lib.no_nc hX nc
  · obtain ⟨c,hc,j,rfl⟩ := Protocol.Alloc.mbar_operand hX rows init hu
    have off : ∀ j : Fin 12, 213216 ≤ MbarRow.initOffset j ∧ MbarRow.initOffset j + 8 ≤ 213336 :=
      by decide
    obtain ⟨hs,hcc,lo,hi⟩ := cov
    have := off j
    dsimp only at hs hcc lo hi
    exact Protocol.Alloc.shared_alloc hp hs (hcc ▸ hc) (by omega)
      (by simp only [sharedBytes]; omega) none
end

section -- NoCtaBar
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noCtaBar (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (safe : ¬ Race L X) : ¬ CtaBarFault L X :=
  Protocol.Bar.no_cta_bar_fault hp hX hf words safe
end

section -- NoBarMismatch
open PTX

private def signature (p : Nat) : Nat × Option Nat :=
  if p ∈ BarRow.fullZeroSites then (0,none)
  else if p ∈ BarRow.halfZeroSites then (0,some 128) else (1,none)

private theorem bar_signature {Q L m X i pc id cnt} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.IsBarrier i id cnt pc) :
    (id,cnt)=signature pc ∧ (kernel.alignedAt pc=false → (id,cnt)=(1,none)) := by
  have single : Lib.barOneSites.all (fun p => decide (signature p=(1,none)))=true := by decide
  have full : BarRow.fullZeroSites.all (fun p =>
      decide (signature p=(0,none)) && kernel.alignedAt p)=true := by decide +kernel
  have half : BarRow.halfZeroSites.all (fun p =>
      decide (signature p=(0,some 128)) && kernel.alignedAt p)=true := by decide +kernel
  rcases (Lib.recorded_bar hX hp.block he).2 with ⟨rfl,rfl,p⟩|⟨rfl,rfl,p⟩|⟨rfl,rfl,p⟩
  · exact ⟨(of_decide_eq_true (List.all_eq_true.mp single pc p)).symm,fun _ => rfl⟩
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp full pc p)
    exact ⟨(of_decide_eq_true a).symm,fun no => by rw [no] at b; cases b⟩
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp half pc p)
    rw [hp.block]
    exact ⟨(of_decide_eq_true a).symm,fun no => by rw [no] at b; cases b⟩

/-- Only barrier 1 can be unaligned. Different recorded operands therefore
imply distinct instruction positions with an aligned participant. -/
public theorem Safe.noBarMismatch {Q L m X} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (aligned : ¬ AlignedMismatch L kernel X) :
    ¬ BarMismatch L X := by
  rintro (⟨g,h,i,j,id,id',cnt,cnt',p,q,warp,left,right,ord,bad⟩|arr)
  · obtain ⟨a,ua⟩ := bar_signature hp hX left
    obtain ⟨b,ub⟩ := bar_signature hp hX right
    have ne : (id,cnt)≠(id',cnt') := by
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp at bad
    apply aligned
    refine ⟨.bar,.inl ⟨(g,i),(h,j),p,q,_,_,warp,left,right,rfl,rfl,ord,?_,.inl ?_⟩⟩
    · change (kernel.alignedAt p || kernel.alignedAt q)=true
      cases ep : kernel.alignedAt p <;> cases eq : kernel.alignedAt q <;> try rfl
      exact (ne ((ua ep).trans (ub eq).symm)).elim
    · rintro rfl
      exact ne (a.trans b.symm)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := arr
    cases (Lib.recorded_bar hX hp.block he).1
end

section -- NoWarpDivergence
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **ERR-NONUNIFORM-GUARD**: the six guarded `tcgen05` instructions have warp-uniform guards, and
the poll branches are exempted or ordered. -/
theorem Safe.noWarpDivergence (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (rows : MbarRows Q L X) :
    ¬ WarpDivergent L kernel Assumptions.all X :=
  not_warpDivergent_synced' Lib.lane_ok
    (Lib.not_divergentAt (by rw [hp.ntid,hp.block]) hp.block)
    Lib.localLands (Protocol.Warp.poll_synced hp hX hf rows)
end

section -- NoTensor
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- Every KV element, including a descriptor fill, has a scalar byte. -/
theorem Safe.noTensor (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) : ¬ TensorUnsafe X := by
  rintro ⟨i,obs,slot,content,atIssue,wrote,missing⟩
  obtain ⟨⟨_,pc,event⟩,valid,_⟩ := hX.tensor i obs atIssue
  have descriptor := Protocol.Shared.tensor_map hp hX event
  have mode := congrArg (fun d : (n : Nat) × TensorDescriptor.Descriptor n =>
    (d.2.fill,d.2.format)) descriptor
  obtain ⟨fill,fmt⟩ := Prod.mk.inj mode
  change obs.spec.descriptor.fill=.zero at fill
  change obs.spec.descriptor.format=.bf16 at fmt
  have src := valid.writes slot content wrote
  unfold TensorCopy.source at src
  cases h : obs.spec.globalAddress slot with
  | some addr =>
    simp only [h] at src
    obtain ⟨_,_,rfl⟩ := src
    cases missing
  | none =>
    simp only [h,fill] at src
    subst content
    simp [TensorCopy.Content.byte,fmt,TensorCopy.zeroValue] at missing
end

section -- NoTensorAllocation
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- The box origin of the 20 tensor loads (12 preloads and 8 worker copies, all through the one
map) is inside it: each is the copy of a box of a slab that exists. The kernel has no tensor store
and no prefetch. -/
theorem Safe.noTensorAllocation (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ¬ TensorAllocationUnsafe L m X := by
  rintro ⟨i,⟨a,s,⟨pc,hi⟩,-,oob,-⟩|⟨a,s,⟨pc,hi⟩,-⟩|⟨a,s,⟨pc,hi⟩,-⟩⟩
  · obtain ⟨r, sl, kvh, isV, hh, dst, bar, hr, hs, hk, hV, hH, -, rfl⟩ :=
      Protocol.Shared.kv_copy_form hp hX hf hi
    exact Lib.kvbox_noOob hp hr hs (by unfold kvHeads at hk; omega) hV hH _ _ _ oob
  · exact Lib.no_tensorStore hX hi
  · exact Lib.no_tensorPrefetch hX hi
end

section -- NoSharedLifetime
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noSharedLifetime (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hu : ¬HasUb X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) :
    ¬ SharedLifetimeUnsafe L kernel Assumptions.all X :=
  Protocol.Life.no_sharedLifetime hp hX hf rows base
    (Protocol.Life.load_notified hX
      (Protocol.Life.load_observed hp hX hf rows init (NoUbOutside.of_noUb hu)))
    (Protocol.Life.mma_finished hp hX hf rows init base)
    (Protocol.Life.commit_finished hp hX hf rows init
      (Protocol.Life.score_observed hp hX hf rows init fun _ => NoUbLane.of_noUb hu _))
end

section -- NoTmemAccess
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noTmemAccess (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (_hu : ¬HasUb X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) :
    ¬ Tmem.Pair.AccessUnsafe L X :=
  Tmem.AccessCp.no_access_unsafe_cp hX (Export.tmem_facts hp hX hf base)
    (Tmem.access_info hp hX hf base)
    ⟨fun hop => Tmem.alloc_before hp hX hf hop,
      fun hd hc => Tmem.ldst_before_dealloc hp hX hf safe base hd hc⟩
    (Tmem.async_done hp hX hf rows init base)
end

section -- NoTmemRelease
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noTmemRelease (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ¬ Tmem.Pair.ReleaseUnsafe L X :=
  Tmem.One.no_release_unsafe hX (Export.tmem_facts hp hX hf base)
end

section -- NoTmemResource
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noTmemResource (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ¬ Tmem.Pair.ResourceUnsafe L X :=
  Tmem.One.no_resource_unsafe hX (Export.tmem_facts hp hX hf base)
end

section -- NoTmemWrites
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noTmemWrites (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (_hu : ¬HasUb X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) :
    ¬ TcMma.WritesUnsafe L X :=
  Tmem.writes_safe hp hX hf base (Tmem.qk_store_order hp hX hf safe base rows init)
    (Tmem.pv_store_order hp hX hf safe base rows init)
end

section -- NoRegister
open PTX PTX.Flow

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem fold_val : ∀ (l : List Event) (old : Option Nat),
    (∀ ev ∈ l, ∀ inc n inst, ev.kind = .setMaxReg inc n inst → n = 24 ∨ n = 256) →
    (∀ w, old = some w → w = 24 ∨ w = 256) → ∀ v,
    l.foldl (fun old ev => match ev.kind with | .setMaxReg _ n _ => some n | _ => old) old
      = some v → v = 24 ∨ v = 256
  | [], old, _, ok, v, h => ok v h
  | ev :: rest, old, all, ok, v, h => by
    simp only [List.foldl_cons] at h
    refine fold_val rest _ (fun e mem => all e (List.mem_cons_of_mem _ mem)) (fun w hw => ?_) v h
    obtain ⟨pc,k⟩ := ev
    cases k <;> simp only at hw
    · exact all _ (List.mem_cons_self ..) _ _ _ rfl |>.imp (fun h => by simp_all)
        (fun h => by simp_all)
    all_goals exact ok w hw

private theorem prior_val (hX : Consistent L kernel Assumptions.all m X) {e : EvId} {v : Nat}
    (h : SetMaxNReg.prior X e = some v) : v = 24 ∨ v = 256 := by
  unfold SetMaxNReg.prior at h
  refine fold_val _ none ?_ (by simp) v h
  intro ev mem inc n inst kind
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp ((List.take_sublist _ _).subset mem)
  obtain ⟨pc,k⟩ := ev
  change k = _ at kind
  subst kind
  have := Export.request_value hX (g := e.1) (k := j) get
  rcases Lib.requestAt_cases this with ⟨-,h⟩ | ⟨-,h⟩ <;> simp [h]

private theorem arrival_before (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {h k r : Nat} (hr : r < ((X.tr h).take k).countP (Execution.isBarId 1)) :
    ∃ j pc, j < k ∧ X.IsBarrier (h,j) 1 none pc ∧
      ((X.tr h).take j).countP (Execution.isBarId 1) = r := by
  obtain ⟨j,e,hj,hq,hcnt⟩ := NamedBar.exists_ordinal (Execution.isBarId 1) _ hr
  rw [List.getElem?_take] at hj
  split at hj
  · rename_i hjk
    obtain ⟨pc,cnt,md,rfl⟩ := NamedBar.isBarId_form hq
    rw [List.take_take,Nat.min_eq_left (by omega)] at hcnt
    have hget : X.get (h,j) = some ⟨pc,.bar 1 cnt md⟩ := hj
    obtain ⟨rfl,rfl⟩ := Lib.publication_kind hX hp.block hget
    exact ⟨j,pc,hjk,hget,hcnt⟩
  · cases hj

/-- **ERR-SETMAXNREG**: no register request is illegal. -/
theorem Safe.noRegister (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : ¬ SetMaxNReg.UnsafeAt Assumptions.all L X := by
  have hb : L.block = 256 := hp.block
  have words : RoleBytes L X := fun he => Protocol.Shared.role_bytes hp hX he
  rintro ⟨⟨g,k⟩,pc,inc,n,inst,req,c1 | c2 | c3 | c4⟩
  · obtain ⟨v,hv,lt⟩ := c1
    have val := Export.request_value hX req
    have pv := prior_val hX hv
    rcases Lib.requestAt_cases val with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp at lt <;> omega
  · simp only [hb] at c2
    omega
  · obtain ⟨⟨h,j⟩,pc',inc',n',inst',sg,req',ord,ne⟩ := c3
    have l1 := Export.ledger_event hp hX words req (fun _ => nofun)
    have l2 := Export.ledger_event hp hX words req' (fun _ => nofun)
    have g1 := Export.request_group hp hX hf words req
    have g2 := Export.request_group hp hX hf words req'
    have v1 := Export.request_value hX req
    have v2 := Export.request_value hX req'
    have grp : g % L.block / 128 = h % L.block / 128 := sg.2
    have eqn : ((X.tr g).take k).countP SetMaxNReg.isRequest =
        ((X.tr h).take j).countP SetMaxNReg.isRequest := ord
    rw [hb] at grp
    have same : Lib.requestSched pc = Lib.requestSched pc' := by
      rcases g1 with ⟨a1,d1⟩ | ⟨a1,d1⟩ <;> rcases g2 with ⟨a2,d2⟩ | ⟨a2,d2⟩
      · rw [Lib.dataReq_sched d1,Lib.dataReq_sched d2]
      · rw [hb] at a1 a2; omega
      · rw [hb] at a1 a2; omega
      · rw [eqn] at l1
        exact Lib.worker_class d1 d2 l1 l2
    rw [Lib.requestAt_sched (by rcases g1 with ⟨_,d⟩ | ⟨_,d⟩ <;> first
      | exact Lib.dataReq_mem d | exact Lib.workerReq_mem d)] at v1
    rw [Lib.requestAt_sched (by rcases g2 with ⟨_,d⟩ | ⟨_,d⟩ <;> first
      | exact Lib.dataReq_mem d | exact Lib.workerReq_mem d)] at v2
    rw [same] at v1
    have both := (Option.some.inj v1).symm.trans (Option.some.inj v2)
    simp only [Prod.mk.injEq] at both
    rcases ne with ne | ne
    · exact ne both.1
    · exact ne both.2
  · obtain ⟨exempt,pos,hall⟩ := c4
    apply hall
    have hne : pc ≠ 2337 := fun h => Lib.head_exempt (h ▸ exempt)
    have led := Export.ledger_event hp hX words req (fun _ => nofun)
    have mem : pc ∈ Lib.requestPcs := by
      rcases Export.request_group hp hX hf words req with ⟨_,d⟩ | ⟨_,d⟩
      exacts [Lib.dataReq_mem d,Lib.workerReq_mem d]
    have posr : 0 < ((X.tr g).take k).countP SetMaxNReg.isRequest := pos
    have shape := Lib.ledger_request led mem hne posr
    have klen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp req).1
    set c := ((X.tr g).take k).countP (Execution.isBarId 1) with hc
    set r := ((X.tr g).take k).countP SetMaxNReg.isRequest with hr
    obtain ⟨i,pci,hik,hbg,hgi⟩ := arrival_before hp hX (h := g) (k := k) (r := c-1) (by omega)
    have hpass : i + 1 < (X.tr g).length := by omega
    intro h hh sg
    have hcta : h / L.block = g / L.block := sg.1.2.2.symm
    have exited : (∃ j pcx, X.get (h,j) = some ⟨pcx,.exit⟩) →
        ∃ i' pc', X.IsBarrier (h,i') 1 none pc' ∧ ((X.tr h).take i').countP (Execution.isBarId 1) =
          ((X.tr g).take i).countP (Execution.isBarId 1) := by
      rintro ⟨j',pcx,hex⟩
      have three := Export.exit_barriers hp hX words hex
      obtain ⟨i',pc',-,hb',hc'⟩ := arrival_before hp hX (h := h) (k := j') (r := c-1) (by omega)
      exact ⟨i',pc',hb',hc'.trans hgi.symm⟩
    obtain ⟨i',pc',hbh,hord⟩ := Protocol.Bar.one_member hp hX hbg hpass (g := h) hcta exited
    have hord' : ((X.tr h).take i').countP (Execution.isBarId 1) = c - 1 := by
      simp only at hord
      omega
    have ledh := Export.ledger_event hp hX words hbh (fun _ => nofun)
    have site : pc' ∈ Lib.barOneSites := by
      obtain ⟨_,one | ⟨z,_⟩ | ⟨z,_⟩⟩ := Lib.recorded_bar hX hb hbh
      · exact one.2.2
      all_goals omega
    have nb := Lib.ledger_barrier ledh site
    rw [hord'] at nb
    have enough : r ≤ ((X.tr h).take i').countP SetMaxNReg.isRequest := by
      rcases shape with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · have := nb.1 (by omega); omega
      · have := nb.2 (by omega); omega
    obtain ⟨j',ev,hj',hq,hcnt⟩ := NamedBar.exists_ordinal SetMaxNReg.isRequest
      ((X.tr h).take i') (r := r - 1) (by omega)
    rw [List.getElem?_take] at hj'
    split at hj'
    · rename_i hji
      rw [List.take_take,Nat.min_eq_left (by omega)] at hcnt
      obtain ⟨pcr,kd⟩ := ev
      cases kd with
      | setMaxReg inc' n' inst' =>
        refine ⟨j',pcr,inc',n',inst',hj',?_,?_⟩
        · show ((X.tr h).take j').countP SetMaxNReg.isRequest + 1 = r
          omega
        · have hsame : SameCta L h g := ⟨hh,Frame.lt_of_get hX req,hcta⟩
          exact Protocol.Bar.one_baseCausality hp hX hsame hbh hbg hpass
            (by simp only at hord ⊢; omega) hji hik klen
      | _ => simp [SetMaxNReg.isRequest] at hq
    · cases hj'
end

section -- NoAlignedReg
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem Safe.alignedReg (hp : Pre Q L m) (words : RoleBytes L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ¬ AlignedClass.setMaxReg.Divergent L kernel X ∧ ¬ AlignedClass.setMaxReg.Exited L kernel X := by
  have hb : L.block = 256 := hp.block
  constructor
  · rintro ⟨⟨g,k⟩,⟨h,j⟩,pe,pf,ke,kf,hw,he,hf',hme,hmf,hord,-,hne⟩
    obtain ⟨inc,n,inst,rfl⟩ := isRequest_kind hme
    obtain ⟨inc',n',inst',rfl⟩ := isRequest_kind hmf
    have p1 := (Export.request_pc hp hX hf words he).1
    have p2 := (Export.request_pc hp hX hf words hf').1
    have warp : g%L.block/32 = h%L.block/32 := hw.2
    have eqn : ((X.tr g).take k).countP SetMaxNReg.isRequest =
        ((X.tr h).take j).countP SetMaxNReg.isRequest := hord
    rw [warp,eqn] at p1
    rcases hne with hne | hne
    · exact hne (p1.trans p2.symm)
    · exact hne rfl
  · rintro ⟨⟨g,k⟩,⟨h,j⟩,⟨pe,ke⟩,hs,he,hm,-,⟨pcx,hx⟩,hle⟩
    obtain ⟨inc,n,inst,rfl⟩ := isRequest_kind hm
    obtain ⟨-,low,high⟩ := Export.request_pc hp hX hf words he
    obtain ⟨xlow,xhigh⟩ := Export.exit_requests hp hX hf words hx
    have grp : g%L.block/32/4 = h%L.block/32/4 := hs.2
    have part : (X.tr h).countP SetMaxNReg.isRequest ≥
        ((X.tr h).take j).countP SetMaxNReg.isRequest :=
      (List.take_sublist _ _).countP_le
    have hle' : (X.tr h).countP SetMaxNReg.isRequest ≤
        ((X.tr g).take k).countP SetMaxNReg.isRequest := hle
    by_cases d : g%L.block<128
    · have := low d
      have := xlow (by omega)
      omega
    · have := high (by omega)
      have := xhigh (by omega)
      omega
end

section -- NoAligned
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noAligned (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (safe : ¬ Race L X) : ¬ AlignedMismatch L kernel X := by
  rintro ⟨c, hc⟩
  have words : RoleBytes L X := fun he => Protocol.Shared.role_bytes hp hX he
  have none_event (ev : Event) (he : ∃ i, X.get i = some ev) (hm : isCluster ev = true ∨
      isMatrix ev = true) : False := by
    obtain ⟨i, he⟩ := he
    obtain ⟨pc, k⟩ := ev
    rcases hm with hm | hm
    · obtain ⟨op, rfl⟩ := isCluster_kind hm
      exact Lib.noClusterEvent hX he
    · have := Lib.noMatrixEvent hX he
      rw [hm] at this
      cases this
  cases c with
  | tc =>
    rcases hc with hc | hc
    · exact Protocol.Tc.not_divergent hp hX hf safe base hc
    · exact Protocol.Tc.not_exited hp hX hf safe hc
  | bar =>
    rcases hc with hc | hc
    · exact Protocol.Bar.not_divergent hp hX hf words safe hc
    · exact Protocol.Bar.not_exited hp hX hf words hc
  | setMaxReg =>
    rcases hc with hc | hc
    · exact (Safe.alignedReg hp words hX hf).1 hc
    · exact (Safe.alignedReg hp words hX hf).2 hc
  | cluster =>
    rcases hc with ⟨e, f, pe, pf, ke, kf, -, he, -, hme, -⟩ | ⟨e, f, ev, -, he, hme, -⟩
    · exact none_event ⟨pe, ke⟩ ⟨e, he⟩ (.inl hme)
    · exact none_event ev ⟨e, he⟩ (.inl hme)
  | matrix =>
    rcases hc with ⟨e, f, pe, pf, ke, kf, -, he, -, hme, -⟩ | ⟨e, f, ev, -, he, hme, -⟩
    · exact none_event ⟨pe, ke⟩ ⟨e, he⟩ (.inr hme)
    · exact none_event ev ⟨e, he⟩ (.inr hme)
end

end PTX.Kernels.InklingRelDecode.Proof.Top
