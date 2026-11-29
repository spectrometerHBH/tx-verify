-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Common.Export.Mbar
public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Common.ReadFacts
public import Kernels.InklingRelDecode.Proof.Epilogue.Export.NoUbLane
public import Kernels.InklingRelDecode.Proof.Iface.LateValues
public import Kernels.InklingRelDecode.Proof.Iface.Contracts
public import Kernels.InklingRelDecode.Proof.Iface.MbarRows
public import Kernels.InklingRelDecode.Proof.Protocol.Mbar.InitFirst
public import Kernels.InklingRelDecode.Proof.Protocol.Tmem.Reads
public import Kernels.InklingRelDecode.Proof.Protocol.Values.Results
public import Kernels.InklingRelDecode.Proof.Softmax.Export.NoUbLane
public import Kernels.InklingRelDecode.Proof.Top.Safe.Base
public import Kernels.InklingRelDecode.Spec
public import Lemmas.Flow.OutKinds
public import Lemmas.Flow.RcpCore
public import Lemmas.Flow.TauStar
public import Lemmas.Flow.TypedFloatJ
public import Lemmas.Tmem.AccessCp
public import Lemmas.Tmem.Tmem1Protocol
import Kernels.InklingRelDecode.Proof.Common.Export.BcastWord
import Kernels.InklingRelDecode.Proof.Common.Export.NoUb
import Kernels.InklingRelDecode.Proof.Common.Export.Tmem
import Kernels.InklingRelDecode.Proof.Lib.LeafMiscB
import Kernels.InklingRelDecode.Proof.Lib.WinSet
import Kernels.InklingRelDecode.Proof.Prologue.Export.EntryTags
import Kernels.InklingRelDecode.Proof.Prologue.Export.NoUbLane
import Kernels.InklingRelDecode.Proof.Prologue.Export.SoftStart
import Kernels.InklingRelDecode.Proof.Protocol.Alpha.RoundNi
import Kernels.InklingRelDecode.Proof.Protocol.Shared.BaseZero
import Kernels.InklingRelDecode.Proof.Protocol.Shared.GlobalReads
import Kernels.InklingRelDecode.Proof.Protocol.Shared.KvCopyForm
import Kernels.InklingRelDecode.Proof.Protocol.Shared.ReadValues
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.AsyncDone
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.PvStore
import Kernels.InklingRelDecode.Proof.Protocol.Tmem.QkStore
import Kernels.InklingRelDecode.Proof.Protocol.Values.KvElement
import Kernels.InklingRelDecode.Proof.Protocol.Values.LdoWord
import Kernels.InklingRelDecode.Proof.Protocol.Values.LdsWord
import Kernels.InklingRelDecode.Proof.Protocol.Values.PElement
import Kernels.InklingRelDecode.Proof.Protocol.Values.QkResults
import Kernels.InklingRelDecode.Proof.Protocol.Values.QueryElement
import Kernels.InklingRelDecode.Proof.Protocol.Values.QueryTile
import Kernels.InklingRelDecode.Proof.Protocol.Values.ScratchWord
import Kernels.InklingRelDecode.Proof.Protocol.Values.StoreElement
import Kernels.InklingRelDecode.Proof.Softmax.Export.AlphaDecl
import Kernels.InklingRelDecode.Proof.Softmax.Export.BflyStages
import Kernels.InklingRelDecode.Proof.Softmax.Export.EpiDecl
import Kernels.InklingRelDecode.Proof.Softmax.Export.Exp2Late
import Kernels.InklingRelDecode.Proof.Softmax.Export.HalfLate
import Kernels.InklingRelDecode.Proof.Softmax.Export.LateSingles
import Kernels.InklingRelDecode.Proof.Softmax.Export.PWordsAt
import Kernels.InklingRelDecode.Proof.Softmax.Export.PackLate
import Kernels.InklingRelDecode.Proof.Softmax.Export.RcpLate
import Kernels.InklingRelDecode.Proof.Softmax.Export.RescaleDecl
import Kernels.InklingRelDecode.Proof.Softmax.Export.RescaleWordsAt
import Kernels.InklingRelDecode.Proof.Softmax.Export.ScaleDecl
import Kernels.InklingRelDecode.Proof.Softmax.Export.ShufflePartner
import Kernels.InklingRelDecode.Proof.Softmax.Export.SumDecl
import Kernels.InklingRelDecode.Proof.Softmax.Export.SumWord
import Kernels.InklingRelDecode.Proof.Top.Inputs
import Kernels.InklingRelDecode.Proof.Top.Result.Frame
import Kernels.InklingRelDecode.Proof.Top.Safe.UbWeaken
import Lemmas.Tcgen05.ValuesByTcOrder

public section

/-! # Consolidated Inkling `Top/Safe/Late` -/

namespace PTX.Kernels.InklingRelDecode.Proof.Top

section -- ValEnv
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The environment of the value inductions**: base words, role bytes, acyclic Tensor Core order,
safe writes, the allocation facts and the form of the K and V copies. -/
theorem Safe.valEnv (hp : Pre Q L m) {X : Execution} (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X) (rows : MbarRows Q L X)
    (init : Protocol.Mbar.InitRows L X) :
    Iface.BaseRead L X ∧ RoleBytes L X ∧ SyncGuarded L kernel X ∧ TcMma.WritesSafe L X ∧
      Tmem.One.Tmem1Facts L X 0 ∧ Tmem.AccessCp.AsyncDoneDealloc L X ∧ Iface.KvCopyForm Q L X := by
  have base : Iface.BaseRead L X := Protocol.Shared.base_read hp hX hf
  have hws : TcMma.WritesSafe L X := not_not.mp
    (Tmem.writes_safe hp hX hf base (Tmem.qk_store_order hp hX hf safe base rows init)
      (Tmem.pv_store_order hp hX hf safe base rows init))
  exact ⟨base, fun h => Protocol.Shared.role_bytes hp hX h, Safe.guarded hp hX hf rows init, hws,
    Export.tmem_facts hp hX hf base, Tmem.async_done hp hX hf rows init base,
    Protocol.Shared.kv_copy_form hp hX hf⟩
end

section -- PWords
open PTX Protocol.Values

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **Every word a score load returns is a number** (`ld_s_fl`). -/
theorem Safe.scoreWords (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, Flow.SK.fl.Has x := fun g k a vals sh he => by
  obtain ⟨base, words, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf safe rows init
  exact ld_s_fl hp hX hf hou safe base rows init hG hws ht hmd words nub form he

/-- **The probability store writes pairs of `bf16` numbers**: the score loads return numbers
(`ld_s_fl`), so the words the shuffles of pc 1838 send and bring are numbers or `-inf`
(`shfl5_ni`), and the value thread's pack of the exponentials is typed (`pword_event`). -/
theorem Safe.pWords (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) : Iface.PWords X := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  intro t sk a vals sh get
  exact Softmax.Export.pword_event hp hX hf (hS t)
    (fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf hS lane g1) get
end

section -- Rescale
open PTX Protocol.Values PTX.TcMma

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The elements the MMAs read** are numbers, given the words of the rescale stores they read
(the probability words are proved). -/
theorem Safe.elementsOf (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) {Dom : EvId → Prop}
    (store : ∀ {i src cell old}, Dom i → X.MmaReadCell i cell → ReadSource L X .acc src i cell →
      StoreValue L X src cell old → ∃ r : ℝ, valFloat .f32 old = .ok r) : Elements Dom L X := by
  obtain ⟨base, words, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf safe rows init
  exact
    { b := fun _ hi _ hops hrow hk => elements_b hp hX hf rows init words hou nub form base hi hops
        hrow hk
      q := fun _ hi hat _ hops hrow hk => elements_q hp hX hf (query_tile hp hX hf words) base hi
        hat hops hrow hk
      p := fun _ hi hat _ hops hrow hk => p_element hp hX hf hou safe base rows init hG hws ht hmd
        (Safe.pWords hp hX hf hou safe rows init nub) hi hat hops hrow hk
      store := store }

/-- **The rescale store writes f32 numbers**, as `.float` words. -/
theorem Safe.rescaleFloat (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ {t sk a vals sh}, X.get (t, sk) = some ⟨2328, .tc (.st a vals sh)⟩ →
      ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r := by
  obtain ⟨base, words, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf safe rows init
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  have key := Frame.values_by_tcStep hX hG
    (fun i => ∀ {a vals sh}, X.get i = some ⟨2328, .tc (.st a vals sh)⟩ →
      ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r) ?_
  · exact fun {t sk a vals sh} get => key (t, sk) _ get get
  intro ⟨g, k⟩ e he IH a vals sh get
  refine Softmax.Export.rescale_event hp hX
    (fun lane => Protocol.Shared.roundWords_ni hp hX hf hS lane) ?_ get
  intro j hj a' ov sh' hg x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have po : Relation.TransGen (TcStep L X) (g, j) (g, k) :=
    .single (.inl (.single (.inl (po_of_not_access rfl hj (List.getElem?_eq_some_iff.mp get).1
      (by simp [get, Event.acc])))))
  obtain ⟨r, hr⟩ := ld_o_word hp hX hf hou safe base rows init hG hws ht hmd hg (.inl rfl) hi
    (Safe.elementsOf hp hX hf hou safe rows init nub fun {i src cell old} hd hrd hs hv =>
      store_element hp hX hf hou hG safe base rows init hrd hs hv fun hst =>
        IH src _ hst (((readSource_acc.mp hs).2.2.1.tcStep.trans hd).trans po) hst)
    fun src hsrc _ _ _ hst => IH src _ hst (hsrc.trans po) hst
  rw [List.getElem?_eq_getElem hi] at hr
  exact ⟨r, Option.some.inj hr⟩

/-- **The rescale store writes numbers** (`Iface.RescaleWords`). -/
theorem Safe.rescaleWords (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) : Iface.RescaleWords X :=
  fun {_ _ _ _ _} get v hv =>
    let ⟨r, h⟩ := Safe.rescaleFloat hp hX hf hou safe rows init nub get v hv
    ⟨r, by rw [h]; rfl⟩
end

section -- Completed
open PTX Protocol.Values

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **Every completed MMA's unmasked result cells have a derived value.** -/
theorem Safe.completed (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : ¬HasUb X) (safe : ¬Race L X) (rows : MbarRows Q L X)
    (init : Protocol.Mbar.InitRows L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    Safe.Completed L X := by
  have hou : NoUbOutside L X := .of_noUb hu
  obtain ⟨base, words, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf safe rows init
  have W := @Safe.rescaleFloat _ _ _ hp _ hX hf hou safe rows init nub
  have E : Elements (fun _ => True) L X :=
    Safe.elementsOf hp hX hf hou safe rows init nub fun _ hrd hs hv =>
      store_element hp hX hf hou hG safe base rows init hrd hs hv fun hst => W hst
  intro i d s acc mask hi hd c ⟨d2, s2, a2, m2, r2, c2, hi2, hp2⟩
  obtain ⟨g, k⟩ := i
  obtain ⟨r, hr⟩ := results hp hX hf hou safe base rows init hG hws ht hmd E
    (fun _ _ _ _ _ _ _ => trivial) k g d2 s2 a2 m2 r2 c2 c
    trivial hi2 hp2 hd
  exact ⟨_, hr⟩
end

section -- NoTmemReads
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

theorem Safe.noTmemReads (hp : Pre Q L m) {X : Execution} (base : Iface.BaseRead L X)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (_hu : ¬HasUb X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) :
    ¬ TcMma.ReadsUnsafe L X :=
  Tmem.reads_safe hp hX hf safe base rows init
end

section -- LateOWord
open PTX Protocol.Values

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The words of the accumulator loads are `.f32` numbers.** -/
theorem Safe.ldOFloat (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) {g k pc a vals sh}
    (he : X.get (g, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (hpc : pc = 2260 ∨ pc = 2607) :
    ∀ v ∈ vals, ∃ r : ℝ, v = .float .f32 r := by
  obtain ⟨base, words, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf safe rows init
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨r, hr⟩ := ld_o_word hp hX hf hou safe base rows init hG hws ht hmd he hpc hj
    (Safe.elementsOf hp hX hf hou safe rows init nub fun {i src cell old} hd hrd hs hv =>
      store_element hp hX hf hou hG safe base rows init hrd hs hv fun hst =>
        Safe.rescaleFloat hp hX hf hou safe rows init nub hst)
    fun src _ _ _ _ hst => Safe.rescaleFloat hp hX hf hou safe rows init nub hst
  rw [List.getElem?_eq_getElem hj] at hr
  exact ⟨r, Option.some.inj hr⟩
end

section -- LateBfly
open PTX PTX.Flow PTX.Flow.TyG Softmax.Export

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The words the `bfly` shuffles bring in, and the scratch word of pc 2252, are `.f32` data of
four bytes** (`Iface.LateValues.bfly`, `Iface.LateValues.ld`). -/
theorem Safe.bflyLd (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    (∀ {g k pc mode a b c recv ok}, X.get (g, k) = some ⟨pc, .shfl mode a b c recv ok⟩ →
      g % L.block < 128 → pc ∈ Iface.bflyPcs → Dat32 recv) ∧
    ∀ {g k a bs}, X.get (g, k) = some ⟨2252, .rd a bs⟩ → g % L.block < 128 →
      ∃ v, rebuild 3 bs = .ok v ∧ Dat32 v := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  have hR : ∀ g j, g % L.block < 128 → ∀ p ∈ Softmax.Data.roundWords X g j,
      SK.ni.Has p.1 ∧ SK.ni.Has p.2 :=
    fun _ _ lane => Protocol.Shared.roundWords_ni hp hX hf hS lane
  have h5 : ∀ {g}, g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv :=
    fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf hS lane g1
  have agree : ∀ n, Protocol.Shared.StoreAgree L X n :=
    fun _ => Protocol.Shared.StoreAgree.of_safe hX safe
  have equal : Protocol.Shared.WarpStoresEqual L X :=
    Protocol.Shared.warp_stores_equal hp hX hf (Protocol.Shared.alpha_agree hp hX hf)
  have minDat : ∀ {x y}, Dat32 x → Dat32 y → Dat32 (Lib.minWord x y) := fun hx hy => by
    obtain ⟨v, hv, hdv⟩ := minE_total hx hy
    unfold Lib.minWord
    rw [hv]
    exact hdv
  have s53 : ∀ {g k mode a b c recv ok}, X.get (g, k) = some ⟨2253, .shfl mode a b c recv ok⟩ →
      Dat32 a := fun get => by
    obtain ⟨j, ac, bs, -, rd, ha, -⟩ := word_data hp hX get
    rw [ha]
    exact Protocol.Values.scratch_dat hp hX hf agree equal hR rd
  have r53 : ∀ {g k mode a b c recv ok}, X.get (g, k) = some ⟨2253, .shfl mode a b c recv ok⟩ →
      g % L.block < 128 → Dat32 recv := fun get lane => by
    obtain ⟨-, -, -, -, -, -, rfl, rfl, rfl⟩ := word_data hp hX get
    obtain ⟨j, b', c', r', o', got, low, -⟩ := late_partner hp hX hf get (by omega) (by omega) lane
    exact s53 got
  have stg : ∀ kk, kk ≤ 3 → ∀ {g k mode a b c recv ok},
      X.get (g, k) = some ⟨2242 + 2 * kk, .shfl mode a b c recv ok⟩ → g % L.block < 128 →
      Dat32 recv := fun kk hk {_ _ _ _ _ _ _ _} get lane => by
    obtain ⟨rfl, rfl, rfl⟩ := stage_shape hp hX hk get
    obtain ⟨-, d⟩ := stage_dat hp hX hf hR kk hk _ _ _ _ lane ⟨_, get⟩
    exact d
  refine ⟨?_, fun rd _ => Protocol.Values.scratch_rebuild hp hX hf agree equal hR rd⟩
  intro g k pc mode a b c recv ok get lane hpc
  simp only [Iface.bflyPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨-, hr⟩ := Protocol.Shared.shfl5_ni hp hX hf hS lane get
    exact dat32_of_ni hr
  · obtain ⟨rfl, rfl, rfl, -⟩ := sent_sum hp hX hf (hS g) (@h5 g) get
    obtain ⟨j, b', c', r', o', got, low, -⟩ := late_partner hp hX hf get (by omega) (by omega) lane
    obtain ⟨-, -, -, hs⟩ := sent_sum hp hX hf (hS _) (@h5 _) got
    exact dat32_of_fl hs
  · exact (stg 0 (by omega) get lane)
  · exact (stg 1 (by omega) get lane)
  · exact (stg 2 (by omega) get lane)
  · exact (stg 3 (by omega) get lane)
  · exact (r53 get lane)
  · obtain ⟨rfl, rfl, rfl⟩ := shuffle_2255_shape hp hX get
    obtain ⟨j, ac, bs, p, ok1, rfl, rd, sh, -, -, -⟩ := rescale_data hp hX get
    obtain ⟨j', b', c', r', o', got, low, -⟩ := late_partner hp hX hf get (by omega) (by omega) lane
    obtain ⟨j2, ac2, bs2, p2, ok2, rfl, rd2, sh2, ha2, -, -⟩ := rescale_data hp hX got
    exact (ha2 ▸ minDat (Protocol.Values.scratch_dat hp hX hf agree equal hR rd2)
      (r53 sh2 low))


/-- **The words the `bfly` shuffles bring in are `.f32` data of four bytes.** -/
theorem Safe.bfly (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ {g k pc mode a b c recv ok}, X.get (g, k) = some ⟨pc, .shfl mode a b c recv ok⟩ →
      g % L.block < 128 → pc ∈ Iface.bflyPcs → Dat32 recv := by
  obtain ⟨h, -⟩ := Safe.bflyLd hp hX hf hou safe rows init nub
  exact h

/-- **The scratch word of pc 2252 is `.f32` data of four bytes.** -/
theorem Safe.ldWord (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ {g k a bs}, X.get (g, k) = some ⟨2252, .rd a bs⟩ → g % L.block < 128 →
      ∃ v, rebuild 3 bs = .ok v ∧ Dat32 v := by
  obtain ⟨-, h⟩ := Safe.bflyLd hp hX hf hou safe rows init nub
  exact h
end

section -- LateDecl
open PTX PTX.Flow PTX.Assumption PTX.Kernels.InklingRelDecode.Assumptions

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The scale multiplication of pc 601 is not declined.** -/
theorem Safe.declScale (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) :
    ∀ g t, Iface.LaneState L X g t → t.pc = 601 →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none :=
  fun _ _ hl hpc _ hc => Softmax.Export.scale_decl hp hX hl hpc hc

/-- **The rescale multiplications of pcs 2262 to 2325 are not declined.** -/
theorem Safe.declRescale (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → 2262 ≤ t.pc → t.pc ≤ 2325 →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  intro g t lane hl h1 h2 i hc
  exact Softmax.Export.rescale_decl hp hX hf (hS g)
    (fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf (hS) lane g1)
    (fun k a vals sh he x hx => by
      obtain ⟨r, rfl⟩ := Safe.ldOFloat hp hX hf hou safe rows init nub he (Or.inl rfl) x hx
      exact Flow.has_float_fl r)
    lane hl h1 h2 hc

/-- **The rescale difference and products of pcs 1842, 1843 and 1848 are not declined.** -/
theorem Safe.declAlpha (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → 1839 ≤ t.pc → t.pc ≤ 1848 →
      (t.pc = 1842 ∨ t.pc = 1843 ∨ t.pc = 1848) →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  intro g t _ hl h1 h2 h3 i hc
  exact Softmax.Export.alpha_decl hp hX hf (hS g)
    (fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf (hS) lane g1)
    hl h1 h2 h3 hc

/-- **The sums of the exponentials, their halves and the row sum (pcs 2201 to 2235) are not
declined.** -/
theorem Safe.declSum (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → 2201 ≤ t.pc → t.pc ≤ 2235 →
      Iface.declinePc t.pc = true →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  have h5 : ∀ {g}, g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv :=
    fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf hS lane g1
  intro g t lane hl h1 h2 hd i hc
  by_cases h3 : t.pc ≤ 2233
  · have hdo : Iface.declineOp i.op = true := by
      simp only [Iface.declinePc, hc, Bool.and_eq_true] at hd
      exact hd.2
    exact Softmax.Export.sum_decl hp hX hf (hS g) (h5 (g := g)) hl h1 h3 hc hdo
  · have h4 : t.pc = 2235 := by
      have : t.pc ≠ 2234 := fun h => by
        rw [h] at hd
        exact absurd hd (by decide +kernel)
      omega
    refine Softmax.Export.sum_add_decl hp hX hf (hS g) (h5 (g := g)) ?_ hl h4 hc
    intro k mode sent b c recv ok get
    obtain ⟨rfl, rfl, rfl, -⟩ := Softmax.Export.sent_sum hp hX hf (hS g) (h5 (g := g)) get
    obtain ⟨j, b', c', r', o', got, low, -⟩ :=
      Softmax.Export.late_partner hp hX hf get (by omega) (by omega) lane
    obtain ⟨-, -, -, hs⟩ := Softmax.Export.sent_sum hp hX hf (hS _) (h5 (g := _)) got
    exact hs

private theorem declinePc_scan : Lib.scanCode (fun pc ins =>
    !(((decide (574 ≤ pc) && decide (pc < 2331)) || (decide (2560 ≤ pc) && decide (pc < 2853))) &&
      !Assumptions.emuSites.contains pc && Iface.declineOp ins.op) ||
      decide (pc = 601 ∨ pc = 1842 ∨ pc = 1843 ∨ pc = 1848 ∨ (2201 ≤ pc ∧ pc ≤ 2235) ∨
        (2262 ≤ pc ∧ pc ≤ 2325) ∨ (2642 ≤ pc ∧ pc ≤ 2673))) kernel.code 0 = true := by
  decide +kernel

/-- The pcs of the arithmetic without a rounding modifier are in these groups. -/
theorem declinePc_range (pc : Nat) (h : Iface.declinePc pc = true) :
    pc = 601 ∨ pc = 1842 ∨ pc = 1843 ∨ pc = 1848 ∨ (2201 ≤ pc ∧ pc ≤ 2235) ∨
      (2262 ≤ pc ∧ pc ≤ 2325) ∨ (2642 ≤ pc ∧ pc ≤ 2673) := by
  cases hc : kernel.code[pc]? with
  | none => simp [Iface.declinePc, hc] at h
  | some ins =>
    have := Lib.scanCode_get declinePc_scan hc
    simp only [Iface.declinePc, hc] at h
    rw [Nat.zero_add] at this
    simp only [h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this

/-- **The ideal-real rule does not decline `add`, `sub` and `mul`** (`noDecline`), from the
groups of pcs, the last (the epilogue's products) given. -/
theorem Safe.noDeclineOf (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (epi : ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → 2642 ≤ t.pc → t.pc ≤ 2673 →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → Iface.declinePc t.pc = true →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none := by
  intro g t lane hl hd i hc
  rcases declinePc_range _ hd with h | h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Safe.declScale hp hX g t hl h i hc
  · exact Safe.declAlpha hp hX hf hou safe rows init nub g t lane hl (by omega) (by omega)
      (.inl h) i hc
  · exact Safe.declAlpha hp hX hf hou safe rows init nub g t lane hl (by omega) (by omega)
      (.inr (.inl h)) i hc
  · exact Safe.declAlpha hp hX hf hou safe rows init nub g t lane hl (by omega) (by omega)
      (.inr (.inr h)) i hc
  · exact Safe.declSum hp hX hf hou safe rows init nub g t lane hl h1 h2 hd i hc
  · exact Safe.declRescale hp hX hf hou safe rows init nub g t lane hl h1 h2 i hc
  · exact epi g t lane hl h1 h2 i hc
end

section -- LateExp2
open PTX PTX.Flow PTX.Assumption PTX.Kernels.InklingRelDecode.Assumptions

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The input of each software `exp2` block is a real or `-inf`**
(`Iface.LateValues.exp2`). -/
theorem Safe.exp2 (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → emuSites.contains t.pc = true →
      t.sub = 0 → t.acc = [] → ∀ asg, matchEmu emuBody (kernel.code.drop t.pc) [] = some asg →
        ∃ x : EReal, readERealOpnd t .f32 (.reg (emuReg asg .x)) = some (.ok x) ∧ x ≠ ⊤ := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  intro g t lane hl hs _ _ asg hasg
  exact Softmax.Export.exp2_state hp hX hf (hS g)
    (fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf (hS) lane g1)
    hl hs asg hasg
end

section -- LateHalf
open PTX PTX.Flow PTX.Assumption PTX.Kernels.InklingRelDecode.Assumptions

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The registers a pack, unpack or widening of the bias path reads hold halves**
(`Iface.LateValues.half`). -/
theorem Safe.half (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → Iface.halfPc t.pc = true →
      ∀ i, kernel.code[t.pc]? = some i → ∀ srcs, Iface.halfSrcs i.op = some srcs →
        ∀ r, .reg r ∈ srcs → ∃ v, t.regs r = some v ∧ TyG.halfSrcOk i.op v := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  intro g t lane hl
  exact Softmax.Export.half_late hp hX hf (hS g)
    (fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf (hS) lane g1)
    lane hl
end

section -- LatePack
open PTX PTX.Flow PTX.Assumption PTX.Kernels.InklingRelDecode.Assumptions

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **Both operands of a pack `cvt.rn.bf16x2.f32` read as extended reals**
(`Iface.LateValues.pack`). -/
theorem Safe.pack (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → Iface.packPc t.pc = true →
      ∀ c, kernel.code[t.pc]? = some ⟨none, .cvt c⟩ → ∀ r ∈ c.srcs, ∀ a, r = .reg a →
        ∃ x : EReal, readERealOpnd t .f32 r = some (.ok x) := by
  have hS := Safe.scoreWords hp hX hf hou safe rows init nub
  intro g t lane hl hpc c hc
  exact Softmax.Export.pack_late hp hX hf (hS g)
    (fun lane k mode sent b c recv ok g1 => Protocol.Shared.shfl5_ni hp hX hf (hS) lane g1)
    lane hl hpc c hc
end

section -- LateRcp
open PTX PTX.Proof PTX.Flow PTX.Flow.TyG PTX.Assumption

noncomputable section

private theorem rcpI_lane (fz : Bool) (x : FVal) (h : ∀ q, x ≠ .fin q) :
    ∃ o, FloatInstr.lane (rcpI fz) [x] = some (.val o) := by
  cases x with
  | zero n => cases n <;> cases fz <;> exact ⟨_, rfl⟩
  | fin q => exact absurd rfl (h q)
  | inf n => cases n <;> cases fz <;> exact ⟨_, rfl⟩
  | nan b => cases fz <;> exact ⟨_, rfl⟩

/-- The outcome of `rcp.approx.f32` on a datum that is not a zero is a datum. -/
theorem rcpE_total {fz : Bool} {va : Value} (ha : Dat32 va)
    (h0 : ∀ x, readEReal .f32 va = some (.ok x) → x ≠ 0) :
    ∃ v, rcpE fz va = .ok v ∧ Dat32 v := by
  obtain ⟨c, hc⟩ := ha.1
  by_cases hn : rcpVal va = none
  · have hfin : ∀ q, c ≠ .fin q := by
      intro q hq; subst hq
      obtain ⟨x, hx⟩ := readEReal_fin hc
      simp only [rcpVal, finiteVal, hx, bindRead, EReal.coe_ne_top, EReal.coe_ne_bot, or_self,
        ↓reduceIte, EReal.toReal_coe, pure, Except.pure] at hn
      cases hn
    obtain ⟨o, ho⟩ := rcpI_lane fz c hfin
    refine ⟨o.toValue .f32, ?_, dat32_toValue o⟩
    unfold rcpE
    rw [hn]
    simp [coreFloat, rcpI, ty1, floatLane, show List.range 1 = [0] from rfl, hc, ho, bind,
      Except.bind, pure, Except.pure]
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hn
    unfold rcpE
    rw [hr]
    rcases readEReal_dat ha.1 with hx | ⟨x, hx⟩
    · simp [rcpVal, finiteVal, hx, bindRead] at hr
    by_cases hb : x = ⊤ ∨ x = ⊥
    · simp [rcpVal, finiteVal, hx, hb, bindRead] at hr
    have hz : x.toReal ≠ 0 := fun h => by
      rcases EReal.toReal_eq_zero_iff.mp h with h | h | h
      exacts [h0 x hx h, hb (.inl h), hb (.inr h)]
    simp only [rcpVal, finiteVal, hx, hb, bindRead, ↓reduceIte, pure, Except.pure,
      Option.some.injEq] at hr
    subst hr
    simp only [hz, ↓reduceIte]
    exact ⟨_, rfl, dat32_float _⟩

/-- **The reciprocal at 2602** does not fault and writes a datum, when its operand is not a zero
whenever it reads as an extended real. -/
theorem rcpStep_of {L : Launch} {g : Nat} {R : TState → Prop}
    (h0 : ∀ t, R t → t.pc = 2602 →
      ∀ x : EReal, readERealOpnd t .f32 (.reg 1762) = some (.ok x) → x ≠ 0) :
    Iface.RcpStep L g R := by
  intro op hop t hpc hT hR
  obtain rfl : op = _ := congrArg Instr.op (Option.some.inj (hop.symm.trans Flow.code_2602))
  obtain ⟨va, hva, hd⟩ := hT 1762 .dat32 (by decide +kernel)
  obtain ⟨hA, hD⟩ := Lib.approx_2602 (L := L) (g := g) hpc
  have hx := exec_rcpE hA hD (fz := true) (d := 1761) (OpndIs.reg hva)
  obtain ⟨v, hv, hdv⟩ := rcpE_total (fz := true) hd fun x hx => h0 t hR hpc x (by
    simpa [readERealOpnd, readReg, hva, pure, Except.pure] using hx)
  exact ⟨v, by rw [hx, hv]; rfl, hdv⟩

end
end

section -- LateRcpField
open PTX PTX.Flow PTX.Assumption

variable {L : Launch} {X : Execution}

/-- **The operand of `rcp.approx` (pc 2602, register 1762) is not a zero**
(`Iface.LateValues.rcp`). -/
theorem Safe.rcp :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → t.pc = 2602 →
      ∀ x : EReal, readERealOpnd t .f32 (.reg 1762) = some (.ok x) → x ≠ 0 :=
  fun _ _ _ hl hpc => Softmax.Export.rcp_late hl hpc
end

section -- LateLd
open PTX Protocol.Values

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The words of the `tcgen05.ld` are `.f32` data of four bytes**
(`Iface.LateValues.tcLd`). -/
theorem Safe.tcLd (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) {g k pc a vals sh}
    (he : X.get (g, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (hpc : pc ∈ Iface.tcLdPcs) :
    ∀ v ∈ vals, Flow.TyG.Dat32 v := by
  obtain ⟨base, words, hG, hws, ht, hmd, form⟩ := Safe.valEnv hp hX hf safe rows init
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  simp only [Iface.tcLdPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | h
  · obtain ⟨r, hr⟩ := ld_s_word hp hX hf hou safe base rows init hG hws ht hmd words nub form
      he hj
    rw [List.getElem?_eq_getElem hj] at hr
    rw [Option.some.inj hr]
    exact ⟨Flow.f32Dat_float r, rfl, nofun⟩
  · obtain ⟨r, hr⟩ := Safe.ldOFloat hp hX hf hou safe rows init nub he h _ hv
    rw [hr]
    exact ⟨Flow.f32Dat_float r, rfl, nofun⟩
end

section -- LateValues
open PTX PTX.Flow PTX.Assumption PTX.Kernels.InklingRelDecode.Assumptions

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **The epilogue's products of pcs 2642 to 2673 are not declined.** -/
theorem Safe.declEpi (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → 2642 ≤ t.pc → t.pc ≤ 2673 →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none := by
  intro g t _ hl h1 h2 i hc
  exact Softmax.Export.epi_decl
    (fun k a vals sh he x hx => by
      obtain ⟨r, rfl⟩ := Safe.ldOFloat hp hX hf hou safe rows init nub he (Or.inr rfl) x hx
      exact Flow.has_float_fl r)
    (fun _ hs hpc => Softmax.Export.rcp_word hs hpc) hl h1 h2 hc

/-- **The ideal-real rule does not decline `add`, `sub` and `mul`**
(`Iface.LateValues.noDecline`). -/
theorem Safe.noDecline (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) :
    ∀ g t, g % L.block < 128 → Iface.LaneState L X g t → Iface.declinePc t.pc = true →
      ∀ i, kernel.code[t.pc]? = some i → execIdealFloat L g t i.op ≠ none :=
  Safe.noDeclineOf hp hX hf hou safe rows init nub (Safe.declEpi hp hX hf hou safe rows init nub)

/-- **The value facts of the softmax and epilogue data lanes** (`Iface.LateValues`). -/
theorem Safe.lateValues (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (hou : NoUbOutside L X)
    (safe : ¬Race L X) (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) : Iface.LateValues L X where
  exp2 := Safe.exp2 hp hX hf hou safe rows init nub
  rcp := Safe.rcp
  tcLd := fun he _ hpc => Safe.tcLd hp hX hf hou safe rows init nub he hpc
  noDecline := Safe.noDecline hp hX hf hou safe rows init nub
  pack := Safe.pack hp hX hf hou safe rows init nub
  half := Safe.half hp hX hf hou safe rows init nub
  bfly := fun he lane hpc => Safe.bfly hp hX hf hou safe rows init nub he lane hpc
  ld := fun he lane => Safe.ldWord hp hX hf hou safe rows init nub he lane
end

section -- NoUbLate
open PTX PTX.Flow PTX.Flow.TyG PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **A data lane has no undefined-behaviour event at a pc from 574 on.** -/
theorem Safe.noUbLate {X : Execution} {g : Nat} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : Iface.BaseRead L X) (hv : Iface.LateValues L X)
    (lane : g % L.block < 128) {k pc : Nat} {f : Fault}
    (he : X.get (g, k) = some ⟨pc, .ub f⟩) (hpc : 574 ≤ pc) : False := by
  have nu := Frame.noUbBefore_of_get hX he
  have hnames : ∀ n P w, (P = 1261 ∨ P = 2603) → Lib.ShflAt X g P n w →
      w = b32 (g % L.block / 32) := fun n P w hP hs => Export.bcast_names hp hX hf hP hs lane
  have hld : ∀ i a bs, X.get (g, i) = some ⟨2252, .rd a bs⟩ → ∃ v, rebuild 3 bs = .ok v :=
    fun _ _ _ h => (hv.ld h lane).imp fun _ h => h.1
  classical
  have hP : ∃ i, ∃ ev, X.get (g, i) = some ev ∧ 574 ≤ ev.pc := ⟨k, _, he, hpc⟩
  obtain ⟨e0, h0, hge0⟩ := Nat.find_spec hP
  have hi0k : Nat.find hP ≤ k := Nat.find_min' hP ⟨_, he, hpc⟩
  obtain ⟨j, hj, ej, hej, h573⟩ := Prologue.Export.soft_start hp hX hf base lane h0 hge0
    (fun i hi => nu i (by omega))
  have hE : ∀ t0 t1 u, Run kernel Assumptions.all L g {} ((X.tr g).take j) (some t0) →
      TauStar kernel Assumptions.all L g t0 t1 →
      EStep kernel Assumptions.all L g t1 ej (some u) →
      u.pc = 574 ∧ u.fault = none ∧ TypedF Iface.entryEnv u := fun t0 t1 u hr hs hes =>
    Prologue.Export.entry_tags hp hX hf base lane hej h573 (fun i hi => nu i (by omega)) hr hs hes
  by_cases hs : pc < 2565
  · exact Softmax.Export.noUb_soft hp hX hf base hv lane hnames hld (by omega) hej he hs hE
  have hs' : 2565 ≤ pc := by omega
  have hQ : ∃ i, ∃ ev, X.get (g, i) = some ev ∧ 2565 ≤ ev.pc := ⟨k, ⟨pc, .ub f⟩, he, hs'⟩
  obtain ⟨ei, hei, hgei⟩ := Nat.find_spec hQ
  have hik : Nat.find hQ ≤ k := Nat.find_min' hQ ⟨⟨pc, .ub f⟩, he, hs'⟩
  have hi0i : Nat.find hP ≤ Nat.find hQ := Nat.find_min' hP ⟨ei, hei, by omega⟩
  obtain ⟨R, hRP, hS, hrcp⟩ := Softmax.Export.late_package hv lane
  have hat := Softmax.Export.epi_entry hp hX hf base hv lane hnames hld
    (by omega : j < Nat.find hQ) hej hei hgei (fun i' ev h1 h2 hev => by
      by_contra hc
      exact Nat.find_min hQ h2 ⟨ev, hev, by omega⟩) hE
  exact Epilogue.Export.noUb_epi hp hX hf hv lane hRP (rcpStep_of hrcp)
    hS hnames hik hat he
end

section -- NoUb
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- **Undefined behaviour is in a data lane at a pc from 574 on**: workers never fault, and a data
lane does not in the prologue. -/
theorem Safe.noUbOutside (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    NoUbOutside L X := by
  intro g k pc f he
  have base : Iface.BaseRead L X := Protocol.Shared.base_read hp hX hf
  obtain ⟨lane, -⟩ := Export.ub_past_startup hp hX hf base
    (fun h => Protocol.Shared.role_bytes hp hX h)
    (fun h site => Protocol.Shared.published_counts hp hX h site) he
  refine ⟨lane, ?_⟩
  by_contra hlt
  exact Prologue.Export.noUb_prologue hp hX hf base he lane (by unfold SoftEpiPc at hlt; omega)

theorem Safe.noUb (hp : Pre Q L m)
    {X : Execution} (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    ¬ HasUb X := by
  rintro ⟨⟨g, k⟩, pc, f, he⟩
  have hou := Safe.noUbOutside hp hX hf
  obtain ⟨lane, hpc⟩ := hou g k pc f he
  have init := initRows_of hp hX hf
  have rows := mbarRows_of hp hX hf
  have nub : ¬ Assumptions.inputReadOnly.ub L m X := fun h =>
    Safe.noAssumptionUb hp hX (Result.output_placed hp hX hf) ⟨_, by simp [Assumptions.all], h⟩
  have race := Safe.noRace hp hX hf rows init (fun h => Protocol.Shared.role_bytes hp hX h) hou
    (Protocol.Shared.global_reads hp hX hf (Protocol.Shared.tensor_input_bytes hp hX hf)) nub
  exact Safe.noUbLate hp hX hf (Protocol.Shared.base_read hp hX hf)
    (Safe.lateValues hp hX hf hou race rows init nub) lane he hpc
end

end PTX.Kernels.InklingRelDecode.Proof.Top
