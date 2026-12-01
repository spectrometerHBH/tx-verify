-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Assumptions
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Domain.Ops
public import Lemmas.V5.Machine

@[expose] public section

/-! # Pure-PCC v5.3 contracts for `FlashAttn4Fwd`

State-free, PC-free, register-free, AST-free, Cert-free shared contract helpers between the
thread refinement layer (`Ref/`) and all upper layers (`Interface/`, `Protocol/`, `Progress/`,
`Safety/`, `Result/`, `Bound/`, `Polls/`):

* `asms` and `asms_localRule_none`: the kernel's assumption list.
* A thread's place in the launch (`ctaOf`, `warpOf`, `rankOf`, `clusterOf`).
* Launch data read from the kernel parameters (`skOf`, `divWord`, `divShift`, `totOf`) and their
  precondition properties (`skOf_eq`, `totOf_eq`, `supplied_*`).
* Static election-mask uniformity (`electMaskOk`, `kernel_electMaskOk`, `elect_full`).
* The `launch_norm` tactic for one-dimensional launch normalization. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The assumptions every site machine evaluates under. -/
abbrev asms : List Assumption := Assumptions.all

/-- No assumption has a local rule for an operation that is no floating or approximate form: the
core rule applies. -/
theorem asms_localRule_none {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hf : Assumption.FloatForm.ofOp op = none := by simp [Assumption.FloatForm.ofOp])
    (ha : Assumption.ApproxForm.ofOp op = none := by simp [Assumption.ApproxForm.ofOp]) :
    ∀ a ∈ asms, a.localRule L g t op = none := by
  intro a ha'
  simp only [asms, Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha'
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Assumption.idealReal_localRule_none fun f h => by rw [hf] at h; cases h
  · rfl
  · exact Assumption.approxExact_localRule_none fun f h => by rw [ha] at h; cases h
  all_goals rfl

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-! ### A thread's place in the launch -/

/-- The thread's CTA. -/
def ctaOf (L : Launch) (g : Nat) : Nat := g / L.block

/-- The thread's warp within its CTA. -/
def warpOf (L : Launch) (g : Nat) : Nat := g % L.block / 32

/-- The thread's rank within its cluster (`%cluster_ctarank`). -/
def rankOf (L : Launch) (g : Nat) : Nat := L.rankOfCta (ctaOf L g)

/-- The thread's cluster (`%clusterid.x`): the first work item of its CTA pair. -/
def clusterOf (L : Launch) (g : Nat) : Nat := L.clusterOfCta (ctaOf L g)

theorem sreg_cluster (hpre : Pre P L mem0) {g : Nat} :
    sregValue L g ⟨.clusterid, some .x⟩ = some (clusterOf L g) := by
  simp [sregValue, ctaOf, clusterOf, Launch.oneDim_clusteridOf hpre.oneDimLaunch.1, Dim3.get]

/-! ### Launch data read from the parameters -/

/-- `seqlen_k`: the first word of `param_1`, the K tensor object. -/
def skOf (L : Launch) : Nat := paramNat L (param "1") 0 4

/-- Word `k` (`k < 2`) of the divmod object `param_i` (divisor, multiplier). -/
def divWord (L : Launch) (i : String) (k : Nat) : Nat := paramNat L (param i) (4 * k) 4

/-- Shift byte `k` (`k < 2`) of the divmod object `param_i`. -/
def divShift (L : Launch) (i : String) (k : Nat) : Nat := paramNat L (param i) (8 + k) 1

/-- `total_blocks_cluster` (`param_13`): the work items of the grid. -/
def totOf (L : Launch) : Nat := ((L.params (param "13")).getD 0).toNat

/-! ### What the precondition says about them -/

theorem warpOf_lt (hpre : Pre P L mem0) (g : Nat) : warpOf L g < 16 := by
  have := Nat.mod_lt g (show 0 < L.block by rw [hpre.block]; decide)
  unfold warpOf
  rw [hpre.block] at this ⊢
  omega

theorem rankOf_eq (hpre : Pre P L mem0) (g : Nat) : rankOf L g = ctaOf L g % 2 := by
  simp [rankOf, ctaOf, Launch.oneDim_rankOfCta hpre.oneDimLaunch.1, hpre.cluster]

theorem clusterOf_eq (hpre : Pre P L mem0) (g : Nat) : clusterOf L g = ctaOf L g / 2 := by
  simp [clusterOf, ctaOf, Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster]

theorem cta_lt {g : Nat} (hg : g < L.threads) : ctaOf L g < L.grid := by
  unfold ctaOf Launch.threads at *
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)

/-- Four parameter bytes holding the little-endian bytes of `x` form `x` modulo `2 ^ 32`. -/
theorem paramNat_four {name : String} {off x : Nat}
    (h : ∀ k < 4, L.paramBytes name (off + k) = some (leByte x k)) :
    paramNat L name off 4 = x % 2 ^ 32 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [paramNat, h0, h1, show off + 1 + 1 = off + 2 by omega,
    h2, show off + 2 + 1 = off + 3 by omega, h3, Option.getD_some, leByte, BitVec.toNat_ofNat]
  omega

theorem skOf_eq (hpre : Pre P L mem0) : skOf L = P.sk := by
  rw [skOf, paramNat_four (x := P.sk) (fun k hk => by simpa using hpre.paramSeqK k hk)]
  exact Nat.mod_eq_of_lt (by have := hpre.skRange; omega)

/-- The launch supplies the bytes of `param_1` the kernel reads. -/
theorem supplied_sk (hpre : Pre P L mem0) : ParamSupplied L (param "1") 0 4 :=
  fun k hk => ⟨_, hpre.paramSeqK (0 + k) (by omega)⟩

/-- The launch supplies the ten bytes of `param_11` the kernel reads. -/
theorem supplied_block (hpre : Pre P L mem0) {off n : Nat} (h : off + n ≤ 10) :
    ParamSupplied L (param "11") off n :=
  fun k hk => ⟨_, hpre.paramBlockDivmod (off + k) (by omega)⟩

/-- The launch supplies the ten bytes of `param_12` the kernel reads. -/
theorem supplied_head (hpre : Pre P L mem0) {off n : Nat} (h : off + n ≤ 10) :
    ParamSupplied L (param "12") off n :=
  fun k hk => ⟨_, hpre.paramHeadDivmod (off + k) (by omega)⟩

theorem clusterOf_lt (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) :
    clusterOf L g < P.clusters := by
  have h := cta_lt hg
  rw [clusterOf_eq hpre, hpre.grid] at *
  omega

theorem clusters_le (hpre : Pre P L mem0) : P.clusters ≤ 2 ^ 31 := by
  have := hpre.scheduleRange
  omega

theorem totOf_eq (hpre : Pre P L mem0) : totOf L = P.items % 2 ^ 64 := by
  simp [totOf, hpre.paramItems, BitVec.toNat_ofNat]

theorem totOf_lt (hpre : Pre P L mem0) : totOf L < 2 ^ 31 := by
  rw [totOf_eq hpre]
  have := hpre.scheduleRange
  have := hpre.clustersPos
  omega

theorem params_tot (hpre : Pre P L mem0) :
    L.params (param "13") = some (BitVec.ofNat 64 (totOf L)) := by
  rw [hpre.paramItems, totOf_eq hpre]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

/-! ### Full-mask elections -/

/-- Every `elect.sync` of the code has the immediate `-1` as its mask operand. -/
def electMaskOk (code : List Instr) : Bool :=
  code.all fun ins =>
    match ins.op with
    | .warp ⟨.elect, _, _, _, some (.imm v)⟩ => v == -1
    | .warp ⟨.elect, _, _, _, _⟩ => false
    | _ => true

theorem kernel_electMaskOk : electMaskOk kernel.code = true := by
  decide +kernel

/-- **Every election event of a consistent execution has the full mask** (`4294967295`). -/
theorem elect_full {L : Launch} {A : List Assumption} {mem0 : Mem0} {X : Execution}
    (hX : Consistent L kernel A mem0 X) {e : EvId} {pc mask inst l : Nat}
    (he : X.Elect e pc mask inst l) : mask = 4294967295 := by
  obtain ⟨g, j⟩ := e
  have hget : (X.tr g)[j]? = some ⟨pc, .elect mask inst l⟩ := he
  have hg : g < L.threads := by
    by_contra h
    rw [hX.outside g (by omega)] at hget
    simp at hget
  have hmem : (⟨pc, .elect mask inst l⟩ : Event) ∈ X.tr g := List.mem_of_getElem? hget
  obtain ⟨ins, ty, d, p, mk, hc, hop, t, bits, hb, hbm⟩ :=
    elect_mask (hX.thr g hg) hmem (e := ⟨pc, .elect mask inst l⟩) rfl
  have hins : ins ∈ kernel.code := List.mem_of_getElem? hc
  have hall := List.all_eq_true.mp kernel_electMaskOk ins hins
  rw [hop] at hall
  cases mk <;> simp at hall
  rename_i v
  have hv : v = -1 := by simpa using hall
  subst hv
  simp only [readBits, truncBits, pure, Except.pure] at hb
  cases hb
  rw [← hbm]
  rfl

/-! ### Event-shape tables -/

/-- **The event-shape table of a site machine**: every event fired at the site of a state, with
the state's concrete-state predicate and invariant, has the state's shape. -/
def Shape {mode : PTX.V5.SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    (C : PTX.V5.SiteMachine mode K A L g) (Ev : C.D → Event → Prop) : Prop :=
  ∀ {d : C.D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}, C.AtD d t → C.inv d →
    K.code[C.pc d]? = some ins → Fires (C.pc d) (eventTmpl A L g t ins.op) e o → Ev d e

end

/-- Rewrite the special-register values a segment evaluates (`%tid`, `%ntid`, `%ctaid`,
`%clusterid`, `%nclusterid`) to their one-dimensional forms under `Pre` (`Launch.oneDim_*`). -/
syntax "launch_norm" term:max : tactic
macro_rules
  | `(tactic| launch_norm $hpre) => `(tactic|
      simp only [Launch.oneDim_tidOf ($hpre).oneDimLaunch.1, ($hpre).oneDimLaunch.1.1,
        Launch.oneDim_ctaidOf ($hpre).oneDimLaunch.1,
        Launch.oneDim_clusteridOf ($hpre).oneDimLaunch.1,
        Launch.oneDim_nclusteridOf ($hpre).oneDimLaunch.1, Dim3.get])

namespace Softmax

/-- The softmax warps' next event. `lp` tells the loop body (`true`) from the first tile. -/
inductive Site where
  /-- `setmaxnreg.inc 176`, the role's first instruction. -/
  | setMaxReg
  /-- The initialization barrier (`bar.sync 2`). -/
  | bar0
  /-- The statistics-empty polls: before the first tile (`0`), before a loop tile (`1`), before
  storing `l` (`2`), after the items (`3`). -/
  | statsW (k : Fin 4)
  /-- The score-full poll of the first tile (`false`) or a loop tile (`true`). -/
  | sW (lp : Bool)
  /-- The four 32-column score loads and their implicit `tcgen05.wait::ld`. -/
  | ld (lp : Bool) (c : Fin 4) | ldW (lp : Bool) (c : Fin 4)
  /-- The store of `α` to the statistics word. -/
  | alphaSt
  /-- The named barrier `k + 3 + 4 st`: after the first tile's maximum (`0`), in a loop trip
  (`1`), after the item (`2`). -/
  | gen (j : Fin 3)
  /-- The store of probability columns `64 + 16 c …` and the two `tcgen05.wait::st`. -/
  | pst (lp : Bool) (c : Fin 4) | pwait (lp : Bool) (h : Fin 2)
  /-- The arrival on the leader's P-ready barrier (`+144 + 8 st`), the warp barrier, the
  election, and the elected lane's arrival on `+160 + 8 st`. -/
  | pArr (lp : Bool) | warpBar (lp : Bool) | el (lp : Bool) | p2Arr (lp : Bool)
  /-- The store of the row sum `l`, the end barrier, the exit. -/
  | lSt | barEnd | exit
  deriving DecidableEq

/-- A shape of a register value. -/
inductive OTy where
  | f32 | sbits | num | h2 | pr (a b : OTy) | pred | any
  deriving DecidableEq

end Softmax

end PTX.Kernels.FlashAttn4Fwd.Proof
