-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Lib.CodeLookup

public import Kernels.TmlFa4Fwd.Proof.Ref.SoftRoundsOps
public import Kernels.TmlFa4Fwd.Proof.Ref.ValuesSoftMath
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Step.TypedBlock
public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.Exec.Assumption.Facts
public import Kernels.TmlFa4Fwd.Proof.Ref.StrictEvent
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
public import Kernels.TmlFa4Fwd.Data.Shard3Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
public import Kernels.TmlFa4Fwd.Data.Shard4Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
public import Kernels.TmlFa4Fwd.Data.Shard5Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Tactics.KernelRfl
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

public section


/-- Local lookup through the certified softmax instruction slices. -/
local notation "sAtS[" pc "]" => (
  ite (PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard6.basePc ≤ pc)
    (PTX.Kernels.TmlFa4Fwd.Proof.CodeLookup.shard6Instr pc)
    (ite (PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard5.basePc ≤ pc)
      (PTX.Kernels.TmlFa4Fwd.Proof.CodeLookup.shard5Instr pc)
      (ite (PTX.Kernels.TmlFa4Fwd.Proof.Cert.Shard4.basePc ≤ pc)
        (PTX.Kernels.TmlFa4Fwd.Proof.CodeLookup.shard4Instr pc)
        (PTX.Kernels.TmlFa4Fwd.Proof.CodeLookup.shard3Instr pc))))

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

/-- A predicate tag. -/
abbrev prdS (r : Nat) : Nat × VTag := (r, .pred)


open PTX.Kernels.TmlFa4Fwd.Proof.Cert in
theorem sAtS_kernel {pc : Nat} {ins : Instr} (h : sAtS[pc] = some ins) :
    kernel.code[pc]? = some ins := by
  split_ifs at h
  · exact shard_code Shard6.shardCode_ok ((CodeLookup.shard6Instr_eq pc) ▸ h)
  · exact shard_code Shard5.shardCode_ok ((CodeLookup.shard5Instr_eq pc) ▸ h)
  · exact shard_code Shard4.shardCode_ok ((CodeLookup.shard4Instr_eq pc) ▸ h)
  · exact shard_code Shard3.shardCode_ok ((CodeLookup.shard3Instr_eq pc) ▸ h)

/-- The straight path of `n` instructions from `lo` (through `sAtS`). -/
@[expose] def pathOfS (lo n : Nat) : List (Nat × Instr) :=
  (List.range n).filterMap fun i => (sAtS[lo + i]).map ((lo + i), ·)

theorem mem_pathOfS {lo n p : Nat} {ins : Instr} (h : (p, ins) ∈ pathOfS lo n) :
    sAtS[p] = some ins ∧ lo ≤ p ∧ p < lo + n := by
  simp only [pathOfS, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff,
    Prod.mk.injEq] at h
  obtain ⟨i, hi, x, hx, rfl, rfl⟩ := h
  exact ⟨hx, by omega, by omega⟩

theorem code_pathOfS (lo n : Nat) : checkCodeTable kernel (pathOfS lo n) := by
  unfold checkCodeTable
  apply List.map_congr_left
  intro e he
  exact sAtS_kernel (mem_pathOfS he).1

/-- The registers the instructions of a straight path write (through `sAtS`). -/
@[expose] def wrOfS (lo n : Nat) : List Nat :=
  ((List.range n).filterMap fun i => sAtS[lo + i]).flatMap fun ins =>
    PTX.Proof.writesRegs ins.op

/-- The names of the scalar parameters the softmax code loads, as literals (`TmlFa4Fwd.param`
renders the index with `toString`, which decided checks cannot evaluate). -/
@[expose] def pnameS : Nat → String
  | 12 => kernel.name ++ "_param_12"
  | 14 => kernel.name ++ "_param_14"
  | 17 => kernel.name ++ "_param_17"
  | 19 => kernel.name ++ "_param_19"
  | 22 => kernel.name ++ "_param_22"
  | i => TmlFa4Fwd.param i

private theorem toString_twoS (n a b : Nat) (sa sb : Char) (hge : 10 ≤ n)
    (hd : n / 10 = a) (hm : n % 10 = b) (ha : a < 10) (hb : b < 10)
    (hca : Nat.digitChar a = sa) (hcb : Nat.digitChar b = sb) :
    toString n = String.singleton sa ++ String.singleton sb := by
  rw [Nat.toString_eq_repr, Nat.repr_eq_repr_append_repr hge, hd, hm,
    Nat.repr_of_lt ha, Nat.repr_of_lt hb, hca, hcb]

set_option maxRecDepth 4096 in
theorem pnameS_eq {i : Nat} (hi : i ∈ [12, 14, 17, 19, 22]) :
    pnameS i = TmlFa4Fwd.param i := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · rw [TmlFa4Fwd.param, toString_twoS 12 1 2 '1' '2' (by decide) rfl rfl (by decide)
      (by decide) (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_two.mpr rfl)]; rfl
  · rw [TmlFa4Fwd.param, toString_twoS 14 1 4 '1' '4' (by decide) rfl rfl (by decide)
      (by decide) (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_four.mpr rfl)]; rfl
  · rw [TmlFa4Fwd.param, toString_twoS 17 1 7 '1' '7' (by decide) rfl rfl (by decide)
      (by decide) (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_seven.mpr rfl)]; rfl
  · rw [TmlFa4Fwd.param, toString_twoS 19 1 9 '1' '9' (by decide) rfl rfl (by decide)
      (by decide) (Nat.digitChar_eq_one.mpr rfl) (Nat.digitChar_eq_nine.mpr rfl)]; rfl
  · rw [TmlFa4Fwd.param, toString_twoS 22 2 2 '2' '2' (by decide) rfl rfl (by decide)
      (by decide) (Nat.digitChar_eq_two.mpr rfl) (Nat.digitChar_eq_two.mpr rfl)]; rfl

end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Infra =====
/-! # Strict landings of the softmax code with carried tags and value classes -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.Cert
open PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

@[expose] section

/-- Value classes beyond `VTag` carried across the softmax code. -/
inductive XC where
  /-- An FP32 real or the `+0` bits. -/
  | zf
  /-- A Bias half: a `bf16` real or the masked bits `0xFF80`. -/
  | half
  /-- A Bias word (`Softmax.biasOk`). -/
  | bw
  /-- An FP32 real or the bits of `1.0`. -/
  | f1
  /-- A pair whose low half is an FP32 real. -/
  | pfn
  /-- Eight bytes whose halves are `zf` values. -/
  | pfz
  /-- Eight bytes whose halves are FP32 reals or `-∞`. -/
  | pni
  /-- An exact value: `k i` is `kval p i`. -/
  | k (i : Nat)
  deriving DecidableEq

end

/-- An FP32 real or the `+0` bits. -/
@[expose] def ZF (v : Value) : Prop := (∃ x, v = .float .f32 x) ∨ v = .bits 32 0

/-- The exact values of the `k` classes: the scale words and the software `exp2` constants. -/
@[expose] def kval (p : Params) : Nat → Value
  | 0 => Softmax.w32 (Softmax.paramW p.scaleLog2Bits)
  | 1 => joinValue (Softmax.w32 (Softmax.paramW p.scaleLog2Bits))
      (Softmax.w32 (Softmax.paramW p.scaleLog2Bits))
  | 2 => Softmax.w32 (Softmax.paramW p.invScaleBits)
  | 3 => joinValue (Softmax.w32 (Softmax.paramW p.invScaleBits))
      (Softmax.w32 (Softmax.paramW p.invScaleBits))
  | 10 => cuteBits 0x4B400000
  | 11 => cutePair 0x4B400000
  | 12 => cuteBits 0x3E6906A4
  | 13 => cutePair 0x3E6906A4
  | 14 => cuteBits 0x3D9DF09D
  | 15 => cutePair 0x3D9DF09D
  | 16 => cuteBits 0x3F31F519
  | 17 => cutePair 0x3F31F519
  | 18 => cuteBits 0x3F800000
  | 19 => cutePair 0x3F800000
  | _ => .pred false

/-- The meaning of a value class. -/
@[expose] def XC.sat (p : Params) (v : Value) : XC → Prop
  | .zf => ZF v
  | .half => (∃ x, v = .float .bf16 x) ∨ v = .bits 16 (BitVec.ofNat 64 0xFF80)
  | .bw => Softmax.biasOk v = true
  | .f1 => (∃ x, v = .float .f32 x) ∨ v = .bits 32 (BitVec.ofNat 64 0x3F800000)
  | .pfn => ∃ x hi, v = .pair (.float .f32 x) hi ∧ hi.bytes = 4
  | .pfz => v.bytes = 8 ∧ ZF (splitValue 64 v).1 ∧ ZF (splitValue 64 v).2
  | .pni => v.bytes = 8 ∧ NegInfOrF32 (splitValue 64 v).1 ∧ NegInfOrF32 (splitValue 64 v).2
  | .k i => v = kval p i

/-- **Registers holding value classes.** -/
@[expose] def XTyped (p : Params) (xs : List (Nat × XC)) (t : TState) : Prop :=
  ∀ r c, (r, c) ∈ xs → ∃ v, t.regs r = some v ∧ c.sat p v

/-- Decided inclusion of class facts. -/
@[expose] def xEntails (xs ys : List (Nat × XC)) : Bool := ys.all fun rc => xs.contains rc

theorem xEntails_sound {p : Params} {xs ys : List (Nat × XC)} {t : TState}
    (he : xEntails xs ys = true) (ht : XTyped p xs t) : XTyped p ys t := by
  intro r c hm
  have := List.all_eq_true.mp he (r, c) hm
  exact ht r c (by simpa using this)

/-- The class facts outside a written set. -/
@[expose] def xKeep (xs : List (Nat × XC)) (W : List Nat) : List (Nat × XC) :=
  xs.filter fun rc => !W.contains rc.1

/-- **Class facts outside the written set are framed.** -/
theorem xTyped_frame {p : Params} {xs : List (Nat × XC)} {W : List Nat} {t u : TState}
    (ht : XTyped p xs t) (hfr : ∀ r, r ∉ W → u.regs r = t.regs r) :
    XTyped p (xKeep xs W) u := by
  intro r c hm
  simp only [xKeep, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hm
  rw [hfr r hm.2]
  exact ht r c hm.1

theorem xTyped_append {p : Params} {xs ys : List (Nat × XC)} {t : TState}
    (h1 : XTyped p xs t) (h2 : XTyped p ys t) : XTyped p (xs ++ ys) t := by
  intro r c hm
  rcases List.mem_append.mp hm with h | h
  · exact h1 r c h
  · exact h2 r c h

theorem xTyped_nil {p : Params} {t : TState} : XTyped p [] t := by
  intro r c hm; cases hm

/-- **Class facts hold along a typed run** whose writes avoid their registers. -/
theorem xTyped_along {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    {ideal decline : List Assumption.FloatForm}
    {approx : List Assumption.ApproxForm} {rules : List (Nat × TypedLocalRule)}
    {writes : List Nat} {envOut : List (Nat × VTag)} {p : Params} {xs : List (Nat × XC)}
    {pc : Nat} {env : List (Nat × VTag)} {path : List (Nat × Instr)} {t : TState}
    (hfix : ∀ r c, (r, c) ∈ xs → r ∉ writes)
    (hc : checkCodeTable K path)
    (hchk : checkTypedIdealGoWith ideal approx pc env writes path envOut rules decline = true)
    (hRules : ∀ q ins rule, (q, ins) ∈ path → rules.lookup q = some rule →
      rule.Sound A L g q ins (XTyped p xs))
    (hOps : ∀ q ins, (q, ins) ∈ path → rules.lookup q = none →
      ∀ s, s.pc = q → TypedOpRules A L g s ins.op ideal decline approx)
    (hpc : t.pc = pc) (hf : t.fault = none) (ht : EnvTyped env t) (h0 : XTyped p xs t) :
    ∀ n u, n < path.length → PTX.V5.Core.run K A L g n t = some u → XTyped p xs u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu
    have hcT : checkCodeTable K (path.take n) := by
      unfold checkCodeTable at hc ⊢
      have := congrArg (List.take n) hc
      simpa [List.map_take] using this
    obtain ⟨t', hr', -, -, -, hfr⟩ := runPath_typedIdealGo_rules_sound (K := K) (A := A)
      (L := L) (g := g) (siteInv := XTyped p xs) (envOut := []) hcT (check_take n hchk)
      (fun q ins rule hm hl => hRules q ins rule (List.mem_of_mem_take hm) hl)
      (fun q ins hm hl => hOps q ins (List.mem_of_mem_take hm) hl)
      (fun m v hm hv => by
        rw [List.length_take] at hm
        exact ih m (by omega) v (by omega) hv) hpc hf ht
    have hl : (path.take n).length = n := by simp; omega
    rw [hl, hu] at hr'
    cases hr'
    intro r c hm
    rw [hfr r (hfix r c hm)]
    exact h0 r c hm


theorem tau_of_execLocalA' {L : Launch} {g : Nat} {t u : TState} {op : Op}
    (hcode : kernel.code[t.pc]? = some ⟨none, op⟩) (hflt : t.fault = none)
    (hloc : op.isLocal = true) (he : execLocalA Assumptions.all L g t op = .ok u) :
    Tau kernel Assumptions.all L g t u := by
  have hstep := localStep_or_dead (A := Assumptions.all) (L := L) (g := g) hcode rfl hflt hloc
  rwa [he] at hstep

theorem lookup_mem' {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (x, y) :: rest, a, b, h => by
    by_cases hx : a = x
    · subst hx; simp [List.lookup] at h; subst h; simp
    · simp [List.lookup, beq_false_of_ne hx] at h
      exact List.mem_cons_of_mem _ (lookup_mem' h)

theorem lookup_filter_of_eq {env : List (Nat × VTag)} {P : Nat × VTag → Bool} {r : Nat}
    (hP : ∀ tg, P (r, tg) = true) : (env.filter P).lookup r = env.lookup r := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨a, b⟩ := hd
    by_cases h : r = a
    · subst h; simp [List.filter, hP, List.lookup]
    · cases hq : P (a, b) <;>
        simp [List.filter, hq, List.lookup, beq_false_of_ne h, ih]

/-! ## Typed blocks with registered rules and class facts -/

section blocks
variable {p : Params} {L : Launch} {g : Nat}

/-- The pcs of a straight path are off the software `exp2` sites, and the pcs without a rule carry
none of the other special local rules. -/
@[expose] def sitesOkR (rules : List (Nat × TypedLocalRule)) (lo n : Nat) : Bool :=
  (List.range n).all fun i => decide (lo + i ∉ Assumptions.swExp2Sites) &&
    ((rules.lookup (lo + i)).isSome || (!Assumptions.lg2Sites.contains (lo + i) &&
      !Assumptions.biasWidenSites.contains (lo + i) &&
      !Assumptions.probPackSites.contains (lo + i)))

/-- The class facts of a block avoid its writes and give every rule its needed facts. -/
@[expose] def xOk (rules : List (Nat × TypedLocalRule)) (xneed : Nat → List (Nat × XC))
    (xs : List (Nat × XC)) (lo n : Nat) : Bool :=
  xs.all (fun rc => !(wrOfS lo n).contains rc.1) &&
    (List.range n).all fun i => (rules.lookup (lo + i)).isNone || xEntails xs (xneed (lo + i))

theorem sound_mono {A : List Assumption} {pc : Nat} {ins : Instr} {rule : TypedLocalRule}
    {P P' : TState → Prop} (h : rule.Sound A L g pc ins P) (hP : ∀ t, P' t → P t) :
    rule.Sound A L g pc ins P' :=
  fun t h1 h2 h3 h4 => h t h1 h2 (hP t h3) h4

/-- **A typed straight crossing with registered rules**, their class facts the site
invariant. -/
@[expose] def blockX (rules : List (Nat × TypedLocalRule)) (xneed : Nat → List (Nat × XC))
    (hR : ∀ pc ins rule, sAtS[pc] = some ins → rules.lookup pc = some rule →
      rule.Sound Assumptions.all L g pc ins (XTyped p (xneed pc)))
    (hspan : ∀ path, typedPathSpan rules path = path.length)
    (lo n : Nat) (env envOut : List (Nat × VTag)) (xs : List (Nat × XC))
    (hacc : checkTypedIdealPathWith idealT approxT env (pathOfS lo n) (wrOfS lo n) envOut rules
      idealT = true)
    (hs : sitesOkR rules lo n = true) (hx : xOk rules xneed xs lo n = true)
    (hlen : (pathOfS lo n).length = n)
    (hst : (pathOfS lo n).head?.map Prod.fst = some lo ∨ pathOfS lo n = []) :
    TypedBlock kernel Assumptions.all L g lo (lo + n) env envOut where
  path := pathOfS lo n
  writes := wrOfS lo n
  ideal := idealT
  approx := approxT
  decline := idealT
  rules := rules
  siteInv := XTyped p xs
  code := code_pathOfS lo n
  start := hst
  finish := by rw [hspan, hlen]
  accept := hacc
  ruleSound := fun pc ins rule hm hl => by
    obtain ⟨h1, h2, h3⟩ := mem_pathOfS hm
    refine sound_mono (hR pc ins rule h1 hl) fun t ht => xEntails_sound ?_ ht
    simp only [xOk, Bool.and_eq_true, List.all_eq_true] at hx
    have := hx.2 (pc - lo) (List.mem_range.mpr (by omega))
    rw [show lo + (pc - lo) = pc by omega, hl] at this
    simpa using this
  opSound := fun pc ins hm hn s hpc => by
    obtain ⟨-, h1, h2⟩ := mem_pathOfS hm
    have hi := List.all_eq_true.mp hs (pc - lo) (List.mem_range.mpr (by omega))
    rw [show lo + (pc - lo) = pc by omega, hn] at hi
    simp only [Option.isSome_none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hi
    obtain ⟨a, ⟨b, c⟩, d⟩ := hi
    exact typedOpRules (hpc ▸ a) (hpc ▸ b) (hpc ▸ c) (hpc ▸ d) ins.op

/-- The prefixes of a typed block's run with one-step rules advance one pc per step. -/
theorem block_run_pc' {s e : Nat} {envIn envOut : List (Nat × VTag)}
    (block : TypedBlock kernel Assumptions.all L g s e envIn envOut)
    (hr : ∀ path, typedPathSpan block.rules path = path.length) {t : TState} (hpc : t.pc = s)
    (hf : t.fault = none) (ht : EnvTyped envIn t)
    (hInv : ∀ n u, n < block.path.length → run kernel Assumptions.all L g n t = some u →
      block.siteInv u) :
    ∀ k v, k ≤ block.path.length → run kernel Assumptions.all L g k t = some v →
      v.pc = s + k := by
  intro k v hk hv
  have hchk : checkTypedIdealGoWith block.ideal block.approx s envIn block.writes
      block.path envOut block.rules block.decline = true := by
    have hstart := block.start
    have h := block.accept
    cases hp : block.path with
    | nil => simpa [hp, checkTypedIdealPathWith, checkTypedIdealGoWith] using h
    | cons q rest =>
      obtain ⟨pc, ins⟩ := q
      have he : pc = s := by simpa [hp] using hstart
      simpa [hp, he, checkTypedIdealPathWith] using h
  have hcT : checkCodeTable kernel (block.path.take k) := by
    have hc := block.code
    unfold checkCodeTable at hc ⊢
    have := congrArg (List.take k) hc
    simpa [List.map_take] using this
  obtain ⟨t', hr', hpc', -, -, -⟩ := runPath_typedIdealGo_rules_sound (K := kernel)
    (A := Assumptions.all) (L := L) (g := g) (siteInv := block.siteInv) (envOut := []) hcT
    (check_take k hchk)
    (fun p ins rule hm hl => block.ruleSound p ins rule (List.mem_of_mem_take hm) hl)
    (fun p ins hm hl => block.opSound p ins (List.mem_of_mem_take hm) hl)
    (fun m u hm hu => hInv m u (by rw [List.length_take] at hm; omega) hu) hpc hf ht
  have hl : (block.path.take k).length = k := by simp; omega
  rw [hl, hv] at hr'
  cases hr'
  rw [hpc', hr, hl]

end blocks

/-! ## Landings with carried tags and class facts -/

section land
variable {p : Params} {L : Launch} {g : Nat}

/-- **A landing with the carried tags and classes**: the local run from `u` reaches, unfaulted, a
non-local site instruction whose guard holds, holding the site's carried tags and classes. -/
@[expose] def LandX (p : Params) (L : Launch) (g : Nat) (qt : Nat → List (Nat × VTag))
    (xt : Nat → List (Nat × XC)) (u : TState) : Prop :=
  ∃ t' ins', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ t'.fault = none ∧
    kernel.code[t'.pc]? = some ins' ∧ ins'.op.isLocal = false ∧
    guardHolds t' ins'.guard = .ok true ∧ EnvTyped (qt t'.pc) t' ∧ XTyped p (xt t'.pc) t'

variable {qt : Nat → List (Nat × VTag)} {xt : Nat → List (Nat × XC)}

theorem LandX.of_rtg {u t : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) (k : LandX p L g qt xt t) :
    LandX p L g qt xt u := by
  obtain ⟨t', ins', hr, h1⟩ := k
  exact ⟨t', ins', h.trans hr, h1⟩

/-- An unguarded non-local instruction. -/
@[expose] def nlOk (pc : Nat) : Bool :=
  match sAtS[pc] with
  | some ins => !ins.op.isLocal && ins.guard.isNone
  | none => false

/-- **A landing at a site** holding its carried tags and classes. -/
theorem LandX.stop {pc : Nat} (hc : nlOk pc = true)
    {env : List (Nat × VTag)} {xs : List (Nat × XC)} (he : envEntails env (qt pc) = true)
    (hx : xEntails xs (xt pc) = true) {u : TState}
    (hpc : u.pc = pc) (hf : u.fault = none) (ht : EnvTyped env u) (hX : XTyped p xs u) :
    LandX p L g qt xt u := by
  unfold nlOk at hc
  cases hs : sAtS[pc] with
  | none => rw [hs] at hc; cases hc
  | some ins =>
    rw [hs] at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hc
    refine ⟨u, ins, .refl, hf, by rw [hpc]; exact sAtS_kernel hs, hc.1, ?_, ?_, ?_⟩
    · rw [hc.2]; rfl
    · rw [hpc]; exact envEntails_sound he ht
    · rw [hpc]; exact xEntails_sound hx hX

/-- **A typed straight block with rules, then a landing.** -/
theorem LandX.seg (rules : List (Nat × TypedLocalRule)) (xneed : Nat → List (Nat × XC))
    (hR : ∀ pc ins rule, sAtS[pc] = some ins → rules.lookup pc = some rule →
      rule.Sound Assumptions.all L g pc ins (XTyped p (xneed pc)))
    (hspan : ∀ path, typedPathSpan rules path = path.length)
    {lo n : Nat} {env envOut : List (Nat × VTag)} {xs : List (Nat × XC)}
    (hacc : checkTypedIdealPathWith idealT approxT env (pathOfS lo n) (wrOfS lo n) envOut rules
      idealT = true)
    (hs : sitesOkR rules lo n = true) (hx : xOk rules xneed xs lo n = true)
    (hlen : (pathOfS lo n).length = n)
    (hst : (pathOfS lo n).head?.map Prod.fst = some lo ∨ pathOfS lo n = []) {u : TState}
    (hpc : u.pc = lo) (hf : u.fault = none) (ht : EnvTyped env u) (hX : XTyped p xs u)
    (hsub : u.sub = 0) (hac : u.acc = [])
    (k : ∀ t1, t1.pc = lo + n → t1.fault = none → EnvTyped envOut t1 → XTyped p xs t1 →
      t1.sub = 0 → t1.acc = [] → (∀ r, r ∉ wrOfS lo n → t1.regs r = u.regs r) →
      LandX p L g qt xt t1) : LandX p L g qt xt u := by
  let block := blockX (p := p) (L := L) (g := g) rules xneed hR hspan lo n env envOut xs hacc
    hs hx hlen hst
  have hxa : ∀ r c, (r, c) ∈ xs → r ∉ wrOfS lo n := by
    intro r c hm hw
    simp only [xOk, Bool.and_eq_true, List.all_eq_true] at hx
    have := hx.1 (r, c) hm
    simp [hw] at this
  have hInv : ∀ m v, m < block.path.length → run kernel Assumptions.all L g m u = some v →
      block.siteInv v := by
    have hchk : checkTypedIdealGoWith idealT approxT lo env (wrOfS lo n) (pathOfS lo n) envOut
        rules idealT = true := by
      rcases hst with h | h
      · cases hp : pathOfS lo n with
        | nil => rw [hp] at h; cases h
        | cons q rest =>
          obtain ⟨pc, ins⟩ := q
          have he : pc = lo := by simpa [hp] using h
          have := hacc
          rw [hp] at this
          simpa [hp, he, checkTypedIdealPathWith] using this
      · have := hacc
        rw [h] at this ⊢
        simpa [checkTypedIdealPathWith, checkTypedIdealGoWith] using this
    exact xTyped_along hxa (code_pathOfS lo n) hchk block.ruleSound block.opSound hpc hf ht hX
  obtain ⟨t1, hrun, h1, h2, h3, h4⟩ := block.sound hpc hf ht hInv
  have hsa := run_subAcc (L := L) (g := g) (lo := lo) (hi := lo + block.path.length)
    (fun q h1 h2 => by
      have hi := List.all_eq_true.mp hs (q - lo) (List.mem_range.mpr (by
        change q < lo + (pathOfS lo n).length at h2; omega))
      rw [show lo + (q - lo) = q by omega] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact hi.1)
    block.path.length (by omega) (by omega) hsub hac
    (fun j v hj hv => by
      rw [block_run_pc' block hspan hpc hf ht hInv j v hj hv, hpc]) hrun
  have hX1 : XTyped p xs t1 := by
    intro r c hm
    rw [h4 r (hxa r c hm)]
    exact hX r c hm
  exact LandX.of_rtg (run_rtg hrun) (k t1 h1 h2 h3 hX1 hsa.1 hsa.2 h4)

end land

/-! ## Class steps, branches -/

section xstep
variable {p : Params} {L : Launch} {g : Nat}
variable {qt : Nat → List (Nat × VTag)} {xt : Nat → List (Nat × XC)}

/-- **A class step** of `len` pcs from `pc`: from the needed tags and classes, the local run
reaches `pc + len` unfaulted with a clean sub-step, holding the output tags and classes and
keeping every register outside `W`. -/
@[expose] def XStepOk (p : Params) (L : Launch) (g pc len : Nat) (nE : List (Nat × VTag))
    (nX : List (Nat × XC)) (oE : List (Nat × VTag)) (oX : List (Nat × XC)) (W : List Nat) :
    Prop :=
  ∀ u : TState, u.pc = pc → u.fault = none → u.sub = 0 → u.acc = [] → EnvTyped nE u →
    XTyped p nX u →
    ∃ u', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u u' ∧ u'.pc = pc + len ∧
      u'.fault = none ∧ u'.sub = 0 ∧ u'.acc = [] ∧ EnvTyped oE u' ∧ XTyped p oX u' ∧
      ∀ r, r ∉ W → u'.regs r = u.regs r

/-- **A one-instruction class step** from its execution. -/
theorem XStepOk.one {pc : Nat} {op : Op} (hc : sAtS[pc] = some ⟨none, op⟩)
    (hloc : op.isLocal = true) (hsw : pc ∉ Assumptions.swExp2Sites)
    {nE oE : List (Nat × VTag)} {nX oX : List (Nat × XC)} {W : List Nat}
    (h : ∀ u : TState, u.pc = pc → u.fault = none → EnvTyped nE u → XTyped p nX u →
      ∃ u', execLocalA Assumptions.all L g u op = .ok u' ∧ u'.pc = pc + 1 ∧
        u'.fault = none ∧ EnvTyped oE u' ∧ XTyped p oX u' ∧
        ∀ r, r ∉ W → u'.regs r = u.regs r) :
    XStepOk p L g pc 1 nE nX oE oX W := by
  intro u hpc hf hsub hac he hx
  obtain ⟨u', hex, h1, h2, h3, h4, h5⟩ := h u hpc hf he hx
  have hT : Tau kernel Assumptions.all L g u u' :=
    tau_of_execLocalA' (by rw [hpc]; exact sAtS_kernel hc) hf hloc hex
  obtain ⟨hs', ha'⟩ := tau_subAcc (hpc ▸ hsw) hsub hac hT
  exact ⟨u', .single hT, h1, h2, hs', ha', h3, h4, h5⟩

/-- The tags outside a written set, after the outputs. -/
@[expose] def envAfter (env oE : List (Nat × VTag)) (W : List Nat) : List (Nat × VTag) :=
  oE ++ env.filter fun rc => !W.contains rc.1 && (oE.lookup rc.1).isNone

theorem envTyped_after {env oE : List (Nat × VTag)} {W : List Nat} {t u : TState}
    (ht : EnvTyped env t) (ho : EnvTyped oE u) (hfr : ∀ r, r ∉ W → u.regs r = t.regs r) :
    EnvTyped (envAfter env oE W) u := by
  intro r tg hl
  unfold envAfter at hl
  rw [List.lookup_append] at hl
  cases ho' : oE.lookup r with
  | some tg' =>
    rw [ho'] at hl
    simp only [Option.some_or] at hl
    cases hl
    exact ho r _ ho'
  | none =>
    rw [ho'] at hl
    simp only [Option.none_or] at hl
    have hm := lookup_mem' hl
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hm
    obtain ⟨-, hW, -⟩ := hm
    have hl' : env.lookup r = some tg := by
      rw [lookup_filter_of_eq (by simp [hW, ho'])] at hl
      exact hl
    rw [hfr r hW]
    exact ht r tg hl'

/-- **A class step, then a landing.** -/
theorem LandX.xstep {pc len : Nat} {nE oE : List (Nat × VTag)} {nX oX : List (Nat × XC)}
    {W : List Nat} (h : XStepOk p L g pc len nE nX oE oX W) {env : List (Nat × VTag)}
    {xs : List (Nat × XC)} (he : envEntails env nE = true) (hx : xEntails xs nX = true)
    {u : TState} (hpc : u.pc = pc) (hf : u.fault = none) (ht : EnvTyped env u)
    (hX : XTyped p xs u) (hsub : u.sub = 0) (hac : u.acc = [])
    (k : ∀ t1, t1.pc = pc + len → t1.fault = none → EnvTyped (envAfter env oE W) t1 →
      XTyped p (oX ++ xKeep xs W) t1 → t1.sub = 0 → t1.acc = [] → LandX p L g qt xt t1) :
    LandX p L g qt xt u := by
  obtain ⟨u', hr, h1, h2, h3, h4, h5, h6, h7⟩ :=
    h u hpc hf hsub hac (envEntails_sound he ht) (xEntails_sound hx hX)
  exact LandX.of_rtg hr (k u' h1 h2 (envTyped_after ht h5 h7)
    (xTyped_append h6 (xTyped_frame hX h7)) h3 h4)

/-- A branch instruction at `pc` with guard `gd`. -/
@[expose] def braOk (pc tgt : Nat) (uni : Bool) (gd : Option (Nat × Bool)) : Bool :=
  match sAtS[pc] with
  | some ins => ins.guard == gd && decide (pc ∉ Assumptions.swExp2Sites) && match ins.op with
    | .bra t u => t == tgt && u == uni
    | _ => false
  | none => false

theorem braOk_code {pc tgt : Nat} {uni : Bool} {gd : Option (Nat × Bool)}
    (h : braOk pc tgt uni gd = true) :
    sAtS[pc] = some ⟨gd, .bra tgt uni⟩ ∧ pc ∉ Assumptions.swExp2Sites := by
  unfold braOk at h
  split at h
  · rename_i ins hs
    obtain ⟨gd', op⟩ := ins
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hsw⟩, h⟩ := h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hs, hsw⟩
    · cases h
  · cases h

/-- **An unconditional branch, then a landing.** -/
theorem LandX.bra {pc tgt : Nat} {uni : Bool}
    (hb : braOk pc tgt uni none = true) {u : TState} (hpc : u.pc = pc)
    (hf : u.fault = none) (hsub : u.sub = 0) (hac : u.acc = [])
    (k : ∀ t1 : TState, t1.pc = tgt → t1.fault = none → t1.regs = u.regs → t1.sub = 0 →
      t1.acc = [] → LandX p L g qt xt t1) :
    LandX p L g qt xt u := by
  obtain ⟨hc, hsw⟩ := braOk_code hb
  have hk := sAtS_kernel hc
  subst hpc
  have hT : Tau kernel Assumptions.all L g u { u with pc := tgt } := by
    simp only [Tau, out, hf, hk]
    simp [execA_core hsw (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
      Except.pure, guardHolds, hf]
  exact LandX.of_rtg (.single hT) (k _ rfl hf rfl hsub hac)

/-- **A guarded branch on a predicate-tagged guard, then a landing** at its target or its
fall-through. -/
theorem LandX.gbra {pc pr tgt : Nat} {neg uni : Bool}
    (hb : braOk pc tgt uni (some (pr, neg)) = true) {env : List (Nat × VTag)}
    (hpr : env.lookup pr = some .pred) {u : TState} (hpc : u.pc = pc) (hf : u.fault = none)
    (ht : EnvTyped env u) (hsub : u.sub = 0) (hac : u.acc = [])
    (k1 : ∀ t1 : TState, t1.pc = tgt → t1.fault = none → t1.regs = u.regs → t1.sub = 0 →
      t1.acc = [] → LandX p L g qt xt t1)
    (k2 : ∀ t1 : TState, t1.pc = pc + 1 → t1.fault = none → t1.regs = u.regs → t1.sub = 0 →
      t1.acc = [] → LandX p L g qt xt t1) :
    LandX p L g qt xt u := by
  obtain ⟨hc, hsw⟩ := braOk_code hb
  have hk := sAtS_kernel hc
  obtain ⟨v, hv, b0, rfl⟩ := ht pr .pred hpr
  subst hpc
  have hg : guardHolds u (some (pr, neg)) = .ok (b0 != neg) := by
    cases b0 <;> cases neg <;> simp [guardHolds, readReg, hv, bind, Except.bind, pure,
      Except.pure]
  cases hb : (b0 != neg) with
  | false =>
    rw [hb] at hg
    have hT : Tau kernel Assumptions.all L g u (skip u) := by
      simp [Tau, out, hf, hk, hg]
    exact LandX.of_rtg (.single hT) (k2 _ rfl hf rfl rfl rfl)
  | true =>
    rw [hb] at hg
    have hT : Tau kernel Assumptions.all L g u { u with pc := tgt } := by
      simp only [Tau, out, hf, hk, hg]
      simp [execA_core hsw (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
        Except.pure, hf]
    exact LandX.of_rtg (.single hT) (k1 _ rfl hf rfl hsub hac)

end xstep

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Chk =====
/-! # A decided checker of straight softmax stretches over tags and classes -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

/-- A registered step: its span, needed tags and classes, output tags and classes, and the
registers it may change. -/
structure Kind where
  len : Nat
  nE : List (Nat × VTag)
  nX : List (Nat × XC)
  oE : List (Nat × VTag)
  oX : List (Nat × XC)
  W : List Nat

/-- The abstract state: tags and classes. -/
abbrev SX := List (Nat × VTag) × List (Nat × XC)

/-- The state after a registered step. -/
@[expose] def Kind.post (k : Kind) (st : SX) : SX :=
  (envAfter st.1 k.oE k.W, k.oX ++ xKeep st.2 k.W)

/-- The instruction shapes a plain step accepts. -/
@[expose] def coreOk (pc : Nat) (ins : Instr) : Bool :=
  ins.guard.isNone && ins.op.isLocal && sitesOk pc 1 &&
    !(match ins.op with | .bra .. => true | _ => false)

/-- A plain step: the typed checker's transfer of one unguarded local non-branch instruction,
keeping the unwritten tags (the checker's output restricted to the written registers). -/
@[expose] def coreStep (pc : Nat) (st : SX) : Option SX :=
  (sAtS[pc]).bind fun ins => if coreOk pc ins then
    (absStepOpIdealWith idealT approxT st.1 ins.op idealT).bind fun r =>
      let W := PTX.Proof.writesRegs ins.op ++ r.2
      let oE := r.1.filter fun x => W.contains x.1
      if checkTypedIdealPathWith idealT approxT st.1 [(pc, ins)] W oE [] idealT then
        some (envAfter st.1 oE W, xKeep st.2 W)
      else none
    else none

/-- **The stretch checker** from `pc` to `hi`. -/
@[expose] def chkTo (kt : Nat → Option Kind) (hi : Nat) : Nat → Nat → SX → Option SX
  | 0, pc, st => if pc = hi then some st else none
  | f + 1, pc, st =>
    if pc = hi then some st else
    match kt pc with
    | some k =>
      if envEntails st.1 k.nE && xEntails st.2 k.nX && decide (0 < k.len) &&
          decide (pc + k.len ≤ hi) then
        chkTo kt hi f (pc + k.len) (k.post st)
      else none
    | none => (coreStep pc st).bind fun st' => chkTo kt hi f (pc + 1) st'

variable {p : Params} {L : Launch} {g : Nat}

/-- The reach of a checked stretch. -/
@[expose] def Reach (p : Params) (L : Launch) (g pc hi : Nat) (st st' : SX) : Prop :=
  ∀ u : TState, u.pc = pc → u.fault = none → u.sub = 0 → u.acc = [] → EnvTyped st.1 u →
    XTyped p st.2 u →
    ∃ u', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u u' ∧ u'.pc = hi ∧
      u'.fault = none ∧ u'.sub = 0 ∧ u'.acc = [] ∧ EnvTyped st'.1 u' ∧ XTyped p st'.2 u'

theorem coreStep_sound {pc : Nat} {st st' : SX} (h : coreStep pc st = some st') :
    Reach p L g pc (pc + 1) st st' := by
  intro u hpc hf hsub hac he hx
  simp only [coreStep, Option.bind_eq_some_iff] at h
  obtain ⟨ins, hs, h⟩ := h
  by_cases hok : coreOk pc ins = true
  · simp only [hok, ↓reduceIte] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨e', ws⟩, -, h⟩ := h
    by_cases hacc : checkTypedIdealPathWith idealT approxT st.1 [(pc, ins)]
        (PTX.Proof.writesRegs ins.op ++ ws)
        (e'.filter fun x => (PTX.Proof.writesRegs ins.op ++ ws).contains x.1) [] idealT = true
    · simp only [hacc, ↓reduceIte] at h
      cases h
      simp only [coreOk, Bool.and_eq_true] at hok
      obtain ⟨⟨⟨-, -⟩, hso⟩, -⟩ := hok
      have hso' := List.all_eq_true.mp hso 0 (by simp)
      simp only [Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hso'
      obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hso'
      have hcode : checkCodeTable kernel [(pc, ins)] := by
        simp [checkCodeTable, sAtS_kernel hs]
      have hchk : checkTypedIdealGoWith idealT approxT pc st.1
          (PTX.Proof.writesRegs ins.op ++ ws) [(pc, ins)]
          (e'.filter fun x => (PTX.Proof.writesRegs ins.op ++ ws).contains x.1) [] idealT =
          true := by
        simpa [checkTypedIdealPathWith] using hacc
      obtain ⟨t', hrun, hpc', hf', ht', hfr⟩ := runPath_typedIdealGo_rules_sound
        (K := kernel) (A := Assumptions.all) (L := L) (g := g) (siteInv := fun _ => True)
        hcode hchk (fun _ _ _ _ hl => by simp at hl)
        (fun q ins' hm _ s hq => by
          simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          exact typedOpRules (hq ▸ a) (hq ▸ b) (hq ▸ c) (hq ▸ d) _)
        (fun _ _ _ _ => trivial) hpc hf he
      have hpc1 : t'.pc = pc + 1 := by simpa [typedPathSpan] using hpc'
      have hrun1 : run kernel Assumptions.all L g 1 u = some t' := by simpa using hrun
      have hsa := run_subAcc (L := L) (g := g) (lo := pc) (hi := pc + 1)
        (fun q h1 h2 => by
          have : q = pc := by omega
          subst this; exact a)
        1 (by omega) (by omega) hsub hac
        (fun j v hj hv => by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
          · simp [run] at hv; subst hv; simp
          · rw [hrun1] at hv; cases hv; omega)
        hrun1
      exact ⟨t', run_rtg hrun1, hpc1, hf', hsa.1, hsa.2, envTyped_after he ht' hfr,
        xTyped_frame hx hfr⟩
    · dsimp only at h
      simp only [hacc, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  · simp [hok] at h

theorem Reach.trans {pc mid hi : Nat} {st st₁ st₂ : SX} (h₁ : Reach p L g pc mid st st₁)
    (h₂ : Reach p L g mid hi st₁ st₂) : Reach p L g pc hi st st₂ := by
  intro u hpc hf hsub hac he hx
  obtain ⟨u₁, hr₁, h1, h2, h3, h4, h5, h6⟩ := h₁ u hpc hf hsub hac he hx
  obtain ⟨u₂, hr₂, k1, k2, k3, k4, k5, k6⟩ := h₂ u₁ h1 h2 h3 h4 h5 h6
  exact ⟨u₂, hr₁.trans hr₂, k1, k2, k3, k4, k5, k6⟩

theorem kind_reach {pc : Nat} {k : Kind} (hk : XStepOk p L g pc k.len k.nE k.nX k.oE k.oX k.W)
    {st : SX} (he : envEntails st.1 k.nE = true) (hx : xEntails st.2 k.nX = true) :
    Reach p L g pc (pc + k.len) st (k.post st) := by
  intro u hpc hf hsub hac ht hX
  obtain ⟨u', hr, h1, h2, h3, h4, h5, h6, h7⟩ :=
    hk u hpc hf hsub hac (envEntails_sound he ht) (xEntails_sound hx hX)
  exact ⟨u', hr, h1, h2, h3, h4, envTyped_after ht h5 h7, xTyped_append h6 (xTyped_frame hX h7)⟩

/-- **A checked stretch reaches its end** with the checked tags and classes. -/
theorem chkTo_sound {kt : Nat → Option Kind}
    (hK : ∀ pc k, kt pc = some k → XStepOk p L g pc k.len k.nE k.nX k.oE k.oX k.W)
    {hi : Nat} : ∀ (f pc : Nat) {st st' : SX}, chkTo kt hi f pc st = some st' →
      Reach p L g pc hi st st'
  | 0, pc, st, st', h => by
    unfold chkTo at h
    split at h
    · rename_i he; cases h; subst he
      intro u hpc hf hsub hac ht hx
      exact ⟨u, .refl, hpc, hf, hsub, hac, ht, hx⟩
    · cases h
  | f + 1, pc, st, st', h => by
    unfold chkTo at h
    split at h
    · rename_i he; cases h; subst he
      intro u hpc hf hsub hac ht hx
      exact ⟨u, .refl, hpc, hf, hsub, hac, ht, hx⟩
    · split at h
      · rename_i k hk
        split at h
        · rename_i hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          exact (kind_reach (hK pc k hk) hok.1.1.1 hok.1.1.2).trans (chkTo_sound hK f _ h)
        · cases h
      · cases hc : coreStep pc st with
        | none => rw [hc] at h; cases h
        | some s1 =>
          rw [hc] at h
          exact (coreStep_sound hc).trans (chkTo_sound hK f _ h)

/-- **A checked stretch, then a landing.** -/
theorem LandX.run {qt : Nat → List (Nat × VTag)} {xt : Nat → List (Nat × XC)}
    {kt : Nat → Option Kind}
    (hK : ∀ pc k, kt pc = some k → XStepOk p L g pc k.len k.nE k.nX k.oE k.oX k.W)
    {lo hi f : Nat} {st st' : SX} (h : chkTo kt hi f lo st = some st') {u : TState}
    (hpc : u.pc = lo) (hf : u.fault = none) (hsub : u.sub = 0) (hac : u.acc = [])
    (ht : EnvTyped st.1 u) (hX : XTyped p st.2 u)
    (k : ∀ t1, t1.pc = hi → t1.fault = none → t1.sub = 0 → t1.acc = [] → EnvTyped st'.1 t1 →
      XTyped p st'.2 t1 → LandX p L g qt xt t1) : LandX p L g qt xt u := by
  obtain ⟨u', hr, h1, h2, h3, h4, h5, h6⟩ := chkTo_sound hK f lo h u hpc hf hsub hac ht hX
  exact LandX.of_rtg hr (k u' h1 h2 h3 h4 h5 h6)

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Kinds =====
/-! # The class steps of the softmax landings -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data (negE_scale negS_eq scale_word scale_pairF
  invScale_pair scales_of)

noncomputable section

variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

theorem negInf_bytes {v : Value} (h : NegInfOrF32 v) : v.bytes = 4 := by
  rcases h with rfl | ⟨x, rfl⟩ <;> rfl

/-- **Joining two FP32-or-`-∞` words** gives eight bytes that split back into them. -/
theorem join_ni {va vb : Value} (ha : NegInfOrF32 va) (hb : NegInfOrF32 vb) :
    (joinValue va vb).bytes = 8 ∧ splitValue 64 (joinValue va vb) = (va, vb) := by
  rcases ha with rfl | ⟨x, rfl⟩ <;> rcases hb with rfl | ⟨y, rfl⟩
  · constructor <;> decide
  all_goals exact ⟨rfl, rfl⟩

theorem typed_reg {env : List (Nat × VTag)} {t : TState} (h : EnvTyped env t) {r : Nat}
    {tg : VTag} (hl : env.lookup r = some tg) : ∃ v, t.regs r = some v ∧ tg.sat v :=
  h r tg hl

theorem xtyped_reg {xs : List (Nat × XC)} {t : TState} (h : XTyped p xs t) {r : Nat} {c : XC}
    (hm : (r, c) ∈ xs) : ∃ v, t.regs r = some v ∧ c.sat p v :=
  h r c hm


theorem env_one {u : TState} {d : Nat} {v : Value} {tg : VTag} (h : tg.sat v) :
    EnvTyped [(d, tg)] (PTX.next (setReg u d v)) := by
  intro r t hl
  simp only [List.lookup_cons, List.lookup_nil] at hl
  split at hl
  · rename_i hr; cases hl; simp only [beq_iff_eq] at hr; subst hr
    exact ⟨v, by simp [PTX.next, setReg], h⟩
  · cases hl

theorem x_one {u : TState} {d : Nat} {v : Value} {c : XC} (h : c.sat p v) :
    XTyped p [(d, c)] (PTX.next (setReg u d v)) := by
  intro r c' hm
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  exact ⟨v, by simp [PTX.next, setReg], h⟩

theorem frame_one {u : TState} {d : Nat} {v : Value} :
    ∀ r, r ∉ [d] → (PTX.next (setReg u d v)).regs r = u.regs r := by
  intro r hr
  have hne : r ≠ d := fun h => hr (by simp [h])
  simp [PTX.next, setReg, Function.update_of_ne hne]

theorem pc_one {u : TState} {d pc : Nat} {v : Value} (h : u.pc = pc) :
    (PTX.next (setReg u d v)).pc = pc + 1 := by simp [PTX.next, setReg, h]

theorem fault_one {u : TState} {d : Nat} {v : Value} (h : u.fault = none) :
    (PTX.next (setReg u d v)).fault = none := by simp [PTX.next, setReg, h]

/-- **`ex2.approx.f32` of an FP32-or-`-∞` word** is an FP32 real. -/
theorem xs_ex2NI {pc d a : Nat} {fz : Bool}
    (hc : sAtS[pc] = some ⟨none, .float { ex2I fz with dsts := [some d], srcs := [.reg a] }⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) :
    XStepOk p L g pc 1 [(a, .floatOrNegInf)] [] [(d, .float .f32)] [] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf he _ => ?_
  obtain ⟨va, ha, hva⟩ := typed_reg he (r := a) (tg := .floatOrNegInf) (by simp [List.lookup])
  have hex := exec_ex2 (L := L) (g := g) (t := u) (fz := fz) (d := d) (hpc ▸ hsw) ha
  have hv : ∃ y, ex2E fz va = .ok (.float .f32 y) := by
    rcases hva with rfl | ⟨x, rfl⟩
    · rw [ex2E_n]; exact ⟨0, rfl⟩
    · exact ⟨_, ex2E_f fz x⟩
  obtain ⟨y, hy⟩ := hv
  rw [hy] at hex
  exact ⟨_, hex, pc_one hpc, fault_one hf, env_one ⟨y, rfl⟩, xTyped_nil, frame_one⟩

/-- **`neg.f32` of the scale word** is an FP32 real. -/
theorem xs_negK (hp : Pre p L m) {pc d a : Nat}
    (hc : sAtS[pc] = some ⟨none, .float { negI with dsts := [some d], srcs := [.reg a] }⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) :
    XStepOk p L g pc 1 [] [(a, .k 0)] [(d, .float .f32)] [] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf _ hx => ?_
  obtain ⟨va, ha, hva⟩ := xtyped_reg hx (r := a) (c := .k 0) (by simp)
  have hex := exec_neg (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) ha
  simp only [XC.sat, kval] at hva
  subst hva
  rw [negE_scale hp, negS_eq] at hex
  exact ⟨_, hex, pc_one hpc, fault_one hf, env_one ⟨_, rfl⟩, xTyped_nil, frame_one⟩

/-- **`mul.f32` of the scale word and an FP32-or-`-∞` word** is FP32-or-`-∞`. -/
theorem xs_mulKNI (hp : Pre p L m) {pc d a b : Nat}
    (hc : sAtS[pc] = some ⟨none, .float { mulI with dsts := [some d], srcs := [.reg a, .reg b] }⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) :
    XStepOk p L g pc 1 [(b, .floatOrNegInf)] [(a, .k 0)] [(d, .floatOrNegInf)] [] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf he hx => ?_
  obtain ⟨va, ha, hva⟩ := xtyped_reg hx (r := a) (c := .k 0) (by simp)
  obtain ⟨vb, hb, hvb⟩ := typed_reg he (r := b) (tg := .floatOrNegInf) (by simp [List.lookup])
  have hex := exec_mul (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) ha hb
  simp only [XC.sat, kval] at hva
  subst hva
  obtain ⟨hrd, hpos⟩ := scale_word hp
  rcases hvb with rfl | ⟨x, rfl⟩
  · rw [mulE_sn hrd hpos] at hex
    exact ⟨_, hex, pc_one hpc, fault_one hf, env_one (Or.inl rfl), xTyped_nil, frame_one⟩
  · rw [mulE_sx hrd x] at hex
    exact ⟨_, hex, pc_one hpc, fault_one hf, env_one (Or.inr ⟨_, rfl⟩), xTyped_nil, frame_one⟩


theorem readEReal_ni {v : Value} (h : NegInfOrF32 v) :
    ∃ x : EReal, readEReal .f32 v = some (.ok x) ∧ (x = ⊥ ∨ ∃ r : ℝ, x = r) := by
  rcases h with rfl | ⟨r, rfl⟩
  · exact ⟨⊥, readEReal_ninf', .inl rfl⟩
  · exact ⟨r, readEReal_ff' r, .inr ⟨r, rfl⟩⟩

/-- An extended real that is `⊥` or real, scaled by a positive real and shifted by a real, gives
an FP32-or-`-∞` word. -/
theorem negInf_fma {x : EReal} (hx : x = ⊥ ∨ ∃ r : ℝ, x = r) {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    NegInfOrF32 (erealValue .f32 (x * σ + s)) := by
  rcases hx with rfl | ⟨r, rfl⟩
  · rw [EReal.bot_mul_of_pos (EReal.coe_pos.mpr hσ), EReal.bot_add, SoftOps.erealValue_bot]
    exact .inl rfl
  · rw [← EReal.coe_mul, ← EReal.coe_add, SoftOps.erealValue_coe]
    exact .inr ⟨_, rfl⟩

theorem pairRead_pni {v : Value} (h : XC.sat p v .pni) :
    ∃ x0 x1 : EReal, pairRead v = some (.ok (x0, x1)) ∧ (x0 = ⊥ ∨ ∃ r : ℝ, x0 = r) ∧
      (x1 = ⊥ ∨ ∃ r : ℝ, x1 = r) := by
  obtain ⟨-, h1, h2⟩ := h
  obtain ⟨x0, hr0, hx0⟩ := readEReal_ni h1
  obtain ⟨x1, hr1, hx1⟩ := readEReal_ni h2
  exact ⟨x0, x1, by simp [pairRead, hr0, hr1, pure, Except.pure], hx0, hx1⟩

/-- The scale-pair classes read as a positive real pair. -/
theorem pairRead_k (hp : Pre p L m) {i : Nat} (hi : i = 1 ∨ i = 3) :
    ∃ σ : ℝ, pairRead (kval p i) = some (.ok ((σ : EReal), (σ : EReal))) ∧ 0 < σ := by
  rcases hi with rfl | rfl
  · exact ⟨_, scale_pairF hp, (scale_word hp).2⟩
  · exact ⟨_, (invScale_pair hp).1, (invScale_pair hp).2⟩

/-- **`fma.rn.f32x2 d, a, k, c`** of a `pni` word, a scale pair and an FP32 pair gives a `pni`
word. -/
theorem xs_fma2KNI (hp : Pre p L m) {pc i d a b c : Nat} (hi : i = 1 ∨ i = 3)
    (hc : sAtS[pc] = some ⟨none, fma2Op d a b c⟩) (hsw : pc ∉ Assumptions.swExp2Sites) :
    XStepOk p L g pc 1 [(c, .floatPair .f32)] [(a, .pni), (b, .k i)] [] [(d, .pni)] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf he hx => ?_
  obtain ⟨va, ha, hva⟩ := xtyped_reg hx (r := a) (c := .pni) (by simp)
  obtain ⟨vb, hb, hvb⟩ := xtyped_reg hx (r := b) (c := .k i) (by simp)
  obtain ⟨vc, hcc, r0, r1, rfl⟩ := typed_reg he (r := c) (tg := .floatPair .f32)
    (by simp [List.lookup])
  simp only [XC.sat] at hvb
  subst hvb
  obtain ⟨x0, x1, hra, hx0, hx1⟩ := pairRead_pni hva
  obtain ⟨σ, hrb, hσ⟩ := pairRead_k hp hi
  have hex := exec_fma2 (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) ha hb hcc
  rw [fma2E_ev hra hrb (show pairRead (.pair (.float .f32 r0) (.float .f32 r1)) =
    some (.ok ((r0 : EReal), (r1 : EReal))) from rfl) rfl hσ.ne' rfl rfl] at hex
  refine ⟨_, hex, pc_one hpc, fault_one hf, by intro r tg hl; simp at hl, x_one ?_, frame_one⟩
  exact ⟨by simp only [Value.bytes]; rw [negInf_bytes (negInf_fma hx0 hσ r0),
      negInf_bytes (negInf_fma hx1 hσ r1)],
    negInf_fma hx0 hσ r0, negInf_fma hx1 hσ r1⟩

/-- **`mov.b64 {lo, hi}, a` of a `pni` word** gives two FP32-or-`-∞` words. -/
theorem xs_unpackNI {pc lo hi a : Nat}
    (hc : sAtS[pc] = some ⟨none, .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) (hne : lo ≠ hi) :
    XStepOk p L g pc 1 [] [(a, .pni)] [(lo, .floatOrNegInf), (hi, .floatOrNegInf)] []
      [lo, hi] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf _ hx => ?_
  obtain ⟨va, ha, h8, h1, h2⟩ := xtyped_reg hx (r := a) (c := .pni) (by simp)
  have hex := exec_unpack (L := L) (g := g) (t := u) (lo := lo) (hi := hi) (hpc ▸ hsw) ha
  simp only [h8, negInf_bytes h1, negInf_bytes h2, and_self, ↓reduceIte] at hex
  refine ⟨_, hex, by simp [PTX.next, setReg, hpc], by simp [PTX.next, setReg, hf], ?_,
    xTyped_nil, ?_⟩
  · intro r tg hl
    simp only [List.lookup_cons, List.lookup_nil] at hl
    by_cases hrl : r = lo
    · subst hrl
      simp at hl; subst hl
      exact ⟨_, by simp [PTX.next, setReg, Function.update_of_ne hne], h1⟩
    · simp [beq_false_of_ne hrl] at hl
      by_cases hrh : r = hi
      · subst hrh; simp at hl; subst hl
        exact ⟨_, by simp [PTX.next, setReg], h2⟩
      · simp [beq_false_of_ne hrh] at hl
  · intro r hr
    have h1' : r ≠ lo := fun h => hr (by simp [h])
    have h2' : r ≠ hi := fun h => hr (by simp [h])
    simp [PTX.next, setReg, Function.update_of_ne h1', Function.update_of_ne h2']

/-- The packed-word instruction. -/
abbrev packOp' (d a b : Nat) : Op := .move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩

/-- **`mov.b64 d, {a, b}` of two FP32-or-`-∞` words** gives a `pni` word. -/
theorem xs_packNI {pc d a b : Nat} (hc : sAtS[pc] = some ⟨none, packOp' d a b⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) (hab : a ≠ b) :
    XStepOk p L g pc 1 [(a, .floatOrNegInf), (b, .floatOrNegInf)] [] [] [(d, .pni)] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf he _ => ?_
  obtain ⟨va, ha, hva⟩ := typed_reg he (r := a) (tg := .floatOrNegInf) (by simp [List.lookup])
  obtain ⟨vb, hb, hvb⟩ := typed_reg he (r := b) (tg := .floatOrNegInf)
    (by simp [List.lookup, beq_false_of_ne (Ne.symm hab)])
  have hex := exec_pack (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) ha hb
  simp only [negInf_bytes hva, negInf_bytes hvb, and_self, ↓reduceIte] at hex
  obtain ⟨h8, hsp⟩ := join_ni hva hvb
  refine ⟨_, hex, by simp [PTX.next, setReg, hpc], by simp [PTX.next, setReg, hf], ?_, ?_, ?_⟩
  · intro r tg hl; simp at hl
  · intro r c hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨_, by simp [PTX.next, setReg], h8, ?_, ?_⟩ <;> rw [hsp] <;> assumption
  · intro r hr
    have hne : r ≠ d := fun h => hr (by simp [h])
    simp [PTX.next, setReg, Function.update_of_ne hne]

/-- **`cvt.f32.bf16 d, a` of a Bias half** at a widening site is FP32-or-`-∞`. -/
theorem xs_widen {pc d a : Nat} (hc : sAtS[pc] = some ⟨none, .cvt (widenC d a)⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) (hw : Assumptions.biasWidenSites.contains pc = true) :
    XStepOk p L g pc 1 [] [(a, .half)] [(d, .floatOrNegInf)] [] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf _ hx => ?_
  obtain ⟨va, ha, hva⟩ := xtyped_reg hx (r := a) (c := .half) (by simp)
  have hex := exec_widen (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) (hpc ▸ hw) ha
  obtain ⟨b, r, rfl⟩ : ∃ b r, va = Softmax.hv16 b r := by
    rcases hva with ⟨x, rfl⟩ | rfl
    · exact ⟨true, x, rfl⟩
    · exact ⟨false, 0, rfl⟩
  rw [widenE_hv, erealValue_ev] at hex
  refine ⟨_, hex, pc_one hpc, fault_one hf, env_one ?_, xTyped_nil, frame_one⟩
  cases b
  · exact .inl rfl
  · exact .inr ⟨r, rfl⟩

/-- **`cvt.rn.bf16x2.f32 d, a, b` of two FP32 reals** at a packing site is a `bf16` pair. -/
theorem xs_cvtP {pc d a b : Nat} (hc : sAtS[pc] = some ⟨none, .cvt (cvtPC d a b)⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) (hw : Assumptions.probPackSites.contains pc = true)
    (hab : a ≠ b) :
    XStepOk p L g pc 1 [(a, .float .f32), (b, .float .f32)] [] [(d, .floatPair .bf16)] [] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf he _ => ?_
  obtain ⟨va, ha, x, rfl⟩ := typed_reg he (r := a) (tg := .float .f32) (by simp [List.lookup])
  obtain ⟨vb, hb, y, rfl⟩ := typed_reg he (r := b) (tg := .float .f32)
    (by simp [List.lookup, beq_false_of_ne (Ne.symm hab)])
  have hex := exec_cvtP (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) (hpc ▸ hw) ha hb
  rw [cvtPE_fin rfl rfl] at hex
  exact ⟨_, hex, pc_one hpc, fault_one hf, env_one ⟨_, _, rfl⟩, xTyped_nil, frame_one⟩

/-- **`fma.rn.f32x2 d, a, k, c`** of FP32 pairs and a scale pair is an FP32 pair. -/
theorem xs_fma2K (hp : Pre p L m) {pc i d a b c : Nat} (hi : i = 1 ∨ i = 3)
    (hc : sAtS[pc] = some ⟨none, fma2Op d a b c⟩) (hsw : pc ∉ Assumptions.swExp2Sites)
    (hac : a ≠ c) :
    XStepOk p L g pc 1 [(a, .floatPair .f32), (c, .floatPair .f32)] [(b, .k i)]
      [(d, .floatPair .f32)] [] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf he hx => ?_
  obtain ⟨vb, hb, hvb⟩ := xtyped_reg hx (r := b) (c := .k i) (by simp)
  obtain ⟨va, ha, x0, x1, rfl⟩ := typed_reg he (r := a) (tg := .floatPair .f32)
    (by simp [List.lookup])
  obtain ⟨vc, hcc, r0, r1, rfl⟩ := typed_reg he (r := c) (tg := .floatPair .f32)
    (by simp [List.lookup, beq_false_of_ne (Ne.symm hac)])
  simp only [XC.sat] at hvb
  subst hvb
  obtain ⟨σ, hrb, hσ⟩ := pairRead_k hp hi
  have hex := exec_fma2 (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) ha hb hcc
  rw [fma2E_ev (show pairRead (.pair (.float .f32 x0) (.float .f32 x1)) =
      some (.ok ((x0 : EReal), (x1 : EReal))) from rfl) hrb
    (show pairRead (.pair (.float .f32 r0) (.float .f32 r1)) =
      some (.ok ((r0 : EReal), (r1 : EReal))) from rfl) rfl hσ.ne' rfl rfl] at hex
  simp only [← EReal.coe_mul, ← EReal.coe_add, SoftOps.erealValue_coe] at hex
  exact ⟨_, hex, pc_one hpc, fault_one hf, env_one ⟨_, _, rfl⟩, xTyped_nil, frame_one⟩

/-- **`mov.b64 d, {a, b}` of two `bf16` pairs** is a float-data pair. -/
theorem xs_packBf {pc d a b : Nat} (hc : sAtS[pc] = some ⟨none, packOp' d a b⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) (hab : a ≠ b) :
    XStepOk p L g pc 1 [(a, .floatPair .bf16), (b, .floatPair .bf16)] []
      [(d, .floatDataPair)] [] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf he _ => ?_
  obtain ⟨va, ha, x0, x1, rfl⟩ := typed_reg he (r := a) (tg := .floatPair .bf16)
    (by simp [List.lookup])
  obtain ⟨vb, hb, y0, y1, rfl⟩ := typed_reg he (r := b) (tg := .floatPair .bf16)
    (by simp [List.lookup, beq_false_of_ne (Ne.symm hab)])
  have hex := exec_pack (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) ha hb
  have h4 : ∀ z0 z1 : ℝ, (Value.pair (.float .bf16 z0) (.float .bf16 z1)).bytes = 4 :=
    fun _ _ => rfl
  simp only [h4, and_self, ↓reduceIte] at hex
  have hdat : ∀ z0 z1 : ℝ, FloatDatum .f32 (.pair (.float .bf16 z0) (.float .bf16 z1)) :=
    fun _ _ => .inl ⟨by simp [Value.bytes, FloatFmt.bytes], by simp [Value.bitPattern]⟩
  exact ⟨_, hex, pc_one hpc, fault_one hf, env_one ⟨_, _, rfl, hdat _ _, hdat _ _⟩,
    xTyped_nil, frame_one⟩

/-- **`mov.b32 {lo, hi}, a`** splits a four-byte value of two two-byte halves. -/
theorem exec_unpack32 {L : Launch} {g : Nat} {t : TState}
    (hpc : t.pc ∉ Assumptions.swExp2Sites) {lo hi a : Nat} {va : Value}
    (ha : t.regs a = some va) :
    execLocalA Assumptions.all L g t (.move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg a]⟩) =
      if va.bytes = 4 ∧ (splitValue 32 va).1.bytes = 2 ∧ (splitValue 32 va).2.bytes = 2 then
        .ok (PTX.next (setReg (setReg t lo (splitValue 32 va).1) hi (splitValue 32 va).2))
      else .error .typeMismatch := by
  rw [execA_core hpc rfl]
  simp only [execLocal_move (m := ⟨.unpack, .int .b 32, [some lo, some hi], [.reg a]⟩) rfl,
    execMove, DType.width, readValue, readReg, ha]
  by_cases h8 : va.bytes = 4 <;>
    by_cases h4 : (splitValue 32 va).1.bytes = 2 ∧ (splitValue 32 va).2.bytes = 2 <;>
    simp [h8, h4, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem half_of_masked {v : Value} (h : Softmax.bfMaskedElem v = true) :
    v.bytes = 2 ∧ XC.sat p v .half := by
  cases v with
  | float f x =>
    simp only [Softmax.bfMaskedElem, decide_eq_true_eq] at h
    subst h; exact ⟨rfl, .inl ⟨x, rfl⟩⟩
  | bits w x =>
    simp only [Softmax.bfMaskedElem, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, .inr rfl⟩
  | _ => simp [Softmax.bfMaskedElem] at h

theorem split_bw {v : Value} (h : Softmax.biasOk v = true) :
    v.bytes = 4 ∧ (splitValue 32 v).1.bytes = 2 ∧ (splitValue 32 v).2.bytes = 2 ∧
      XC.sat p (splitValue 32 v).1 .half ∧ XC.sat p (splitValue 32 v).2 .half := by
  cases v with
  | pair a b =>
    simp only [Softmax.biasOk, Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    obtain ⟨h1, h2⟩ := half_of_masked (p := p) ha
    obtain ⟨h3, h4⟩ := half_of_masked (p := p) hb
    exact ⟨by simp [Value.bytes, h1, h3], h1, h3, h2, h4⟩
  | bits w x =>
    simp only [Softmax.biasOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    obtain ⟨-, k1⟩ := half_of_masked (p := p) h1
    obtain ⟨-, k2⟩ := half_of_masked (p := p) h2
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · simpa [splitValue] using k1
    · have heq : BitVec.ofNat 64 (x.toNat / 2 ^ (32 / 2)) = x >>> 16 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have := x.isLt
        exact Nat.mod_eq_of_lt (by omega)
      show XC.sat p (.bits (32 / 2) (truncBits (32 / 2)
        (BitVec.ofNat 64 (x.toNat / 2 ^ (32 / 2))))) .half
      rw [heq]
      exact k2
  | _ => simp [Softmax.biasOk] at h

/-- **`mov.b32 {lo, hi}, a` of a Bias word** gives two Bias halves. -/
theorem xs_bldUnpack {pc lo hi a : Nat}
    (hc : sAtS[pc] = some ⟨none, .move ⟨.unpack, .int .b 32, [some lo, some hi], [.reg a]⟩⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) (hne : lo ≠ hi) :
    XStepOk p L g pc 1 [] [(a, .bw)] [] [(lo, .half), (hi, .half)] [lo, hi] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf _ hx => ?_
  obtain ⟨va, ha, hva⟩ := xtyped_reg hx (r := a) (c := .bw) (by simp)
  obtain ⟨h4, h1, h2, k1, k2⟩ := split_bw (p := p) hva
  have hex := exec_unpack32 (L := L) (g := g) (t := u) (lo := lo) (hi := hi) (hpc ▸ hsw) ha
  simp only [h4, h1, h2, and_self, ↓reduceIte] at hex
  refine ⟨_, hex, by simp [PTX.next, setReg, hpc], by simp [PTX.next, setReg, hf],
    by intro r tg hl; simp at hl, ?_, ?_⟩
  · intro r c hm
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, by simp [PTX.next, setReg, Function.update_of_ne hne], k1⟩
    · exact ⟨_, by simp [PTX.next, setReg], k2⟩
  · intro r hr
    have h1' : r ≠ lo := fun h => hr (by simp [h])
    have h2' : r ≠ hi := fun h => hr (by simp [h])
    simp [PTX.next, setReg, Function.update_of_ne h1', Function.update_of_ne h2']

theorem readEReal_zf {v : Value} (h : ZF v) :
    ∃ y : ℝ, readEReal .f32 v = some (.ok (y : EReal)) := by
  rcases h with ⟨y, rfl⟩ | rfl
  · exact ⟨y, readEReal_ff' y⟩
  · exact ⟨0, readEReal_b0'⟩

theorem readEReal_f1 {v : Value} (h : XC.sat p v .f1) :
    ∃ y : ℝ, readEReal .f32 v = some (.ok (y : EReal)) := by
  rcases h with ⟨y, rfl⟩ | rfl
  · exact ⟨y, readEReal_ff' y⟩
  · have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 0x3F800000)) = .ok (.fin 1) :=
      classify_bits (fmt := .f32) (by decide) (by decide +kernel)
    exact ⟨1, by simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure]; norm_num⟩

theorem mulE_xs {w : Value} {σ : ℝ} (hσ : readEReal .f32 w = some (.ok (σ : EReal))) (x : ℝ) :
    mulE (.float .f32 x) w = .ok (.float .f32 (x * σ)) := by
  unfold mulE
  simp only [idealMul, hσ, readEReal_ff', bindRead, mulEReal, EReal.coe_ne_top,
    EReal.coe_ne_bot, or_self, and_false, ↓reduceIte, Option.map_some, ← EReal.coe_mul,
    SoftOps.erealValue_coe, pure, Except.pure]

/-- **`sub.f32` of an FP32-or-`-∞` word and a `zf` word** is FP32-or-`-∞`. -/
theorem xs_subNIZF {pc d a b : Nat}
    (hc : sAtS[pc] = some ⟨none, .float { subI with dsts := [some d], srcs := [.reg a, .reg b] }⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) :
    XStepOk p L g pc 1 [(a, .floatOrNegInf)] [(b, .zf)] [(d, .floatOrNegInf)] [] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf he hx => ?_
  obtain ⟨va, ha, hva⟩ := typed_reg he (r := a) (tg := .floatOrNegInf) (by simp [List.lookup])
  obtain ⟨vb, hb, hvb⟩ := xtyped_reg hx (r := b) (c := .zf) (by simp)
  obtain ⟨y, hy⟩ := readEReal_zf hvb
  have hex := exec_sub (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) ha hb
  rcases hva with rfl | ⟨x, rfl⟩
  · rw [subE_nx hy] at hex
    exact ⟨_, hex, pc_one hpc, fault_one hf, env_one (Or.inl rfl), xTyped_nil, frame_one⟩
  · rw [subE_fx hy] at hex
    exact ⟨_, hex, pc_one hpc, fault_one hf, env_one (Or.inr ⟨_, rfl⟩), xTyped_nil, frame_one⟩

/-- **`mul.f32` of a `zf` word and an FP32 real** is an FP32 real. -/
theorem xs_mulZF {pc d a b : Nat}
    (hc : sAtS[pc] = some ⟨none, .float { mulI with dsts := [some d], srcs := [.reg a, .reg b] }⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) :
    XStepOk p L g pc 1 [(b, .float .f32)] [(a, .zf)] [(d, .float .f32)] [] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf he hx => ?_
  obtain ⟨va, ha, hva⟩ := xtyped_reg hx (r := a) (c := .zf) (by simp)
  obtain ⟨vb, hb, x, rfl⟩ := typed_reg he (r := b) (tg := .float .f32) (by simp [List.lookup])
  obtain ⟨y, hy⟩ := readEReal_zf hva
  have hex := exec_mul (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) ha hb
  rw [mulE_sx hy x] at hex
  exact ⟨_, hex, pc_one hpc, fault_one hf, env_one ⟨_, rfl⟩, xTyped_nil, frame_one⟩

/-- **`mul.f32` of an FP32 real and an `f1` word** is an FP32 real. -/
theorem xs_mulF1 {pc d a b : Nat}
    (hc : sAtS[pc] = some ⟨none, .float { mulI with dsts := [some d], srcs := [.reg a, .reg b] }⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) :
    XStepOk p L g pc 1 [(a, .float .f32)] [(b, .f1)] [(d, .float .f32)] [] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf he hx => ?_
  obtain ⟨va, ha, x, rfl⟩ := typed_reg he (r := a) (tg := .float .f32) (by simp [List.lookup])
  obtain ⟨vb, hb, hvb⟩ := xtyped_reg hx (r := b) (c := .f1) (by simp)
  obtain ⟨y, hy⟩ := readEReal_f1 hvb
  have hex := exec_mul (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) ha hb
  rw [mulE_xs hy x] at hex
  exact ⟨_, hex, pc_one hpc, fault_one hf, env_one ⟨_, rfl⟩, xTyped_nil, frame_one⟩

/-- **`mov.b32 d, 0f00000000`** writes the `+0` bits. -/
theorem xs_movZ {pc d : Nat}
    (hc : sAtS[pc] = some ⟨none, .move ⟨.scalar, .int .b 32, [some d], [.f32imm 0]⟩⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) :
    XStepOk p L g pc 1 [] [] [(d, .bits 32)] [(d, .zf)] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf _ _ => ?_
  have hex := exec_movImm (L := L) (g := g) (t := u) (d := d) (b := 0) (hpc ▸ hsw)
  exact ⟨_, hex, pc_one hpc, fault_one hf, env_one ⟨_, rfl⟩, x_one (.inr rfl), frame_one⟩

theorem zf_bytes {v : Value} (h : ZF v) : v.bytes = 4 := by
  rcases h with ⟨y, rfl⟩ | rfl <;> rfl

/-- **Joining two `zf` words** gives a `pfz` word. -/
theorem join_zf {va vb : Value} (ha : ZF va) (hb : ZF vb) : XC.sat p (joinValue va vb) .pfz := by
  rcases ha with ⟨x, rfl⟩ | rfl <;> rcases hb with ⟨y, rfl⟩ | rfl
  · exact ⟨rfl, .inl ⟨x, rfl⟩, .inl ⟨y, rfl⟩⟩
  · exact ⟨rfl, .inl ⟨x, rfl⟩, .inr rfl⟩
  · exact ⟨rfl, .inr rfl, .inl ⟨y, rfl⟩⟩
  · refine ⟨by decide, .inr ?_, .inr ?_⟩ <;> decide

theorem zf_of_mixed {t : TState} {r : Nat}
    (h : (∃ v, t.regs r = some v ∧ (VTag.float .f32).sat v) ∨
      (∃ v, t.regs r = some v ∧ XC.sat p v .zf)) : ∃ v, t.regs r = some v ∧ ZF v := by
  rcases h with ⟨v, hv, x, rfl⟩ | ⟨v, hv, h⟩
  · exact ⟨_, hv, .inl ⟨x, rfl⟩⟩
  · exact ⟨v, hv, h⟩

/-- **`mov.b64 d, {a, b}` of two `zf` words** gives a `pfz` word. -/
theorem xs_packFZ {pc d a b : Nat} (hc : sAtS[pc] = some ⟨none, packOp' d a b⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) {nE : List (Nat × VTag)} {nX : List (Nat × XC)}
    (ha : ∀ t, EnvTyped nE t → XTyped p nX t → ∃ v, t.regs a = some v ∧ ZF v)
    (hb : ∀ t, EnvTyped nE t → XTyped p nX t → ∃ v, t.regs b = some v ∧ ZF v) :
    XStepOk p L g pc 1 nE nX [] [(d, .pfz)] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf he hx => ?_
  obtain ⟨va, hra, hva⟩ := ha u he hx
  obtain ⟨vb, hrb, hvb⟩ := hb u he hx
  have hex := exec_pack (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) hra hrb
  simp only [zf_bytes hva, zf_bytes hvb, and_self, ↓reduceIte] at hex
  exact ⟨_, hex, pc_one hpc, fault_one hf, by intro r tg hl; simp at hl, x_one (join_zf hva hvb),
    frame_one⟩

/-- **`add.rn.f32x2` of a `pfz` word and an FP32 pair** is an FP32 pair. -/
theorem xs_add2FZ {pc d a b : Nat}
    (hc : sAtS[pc] = some ⟨none, .float { add2I with dsts := [some d], srcs := [.reg a, .reg b] }⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) :
    XStepOk p L g pc 1 [(b, .floatPair .f32)] [(a, .pfz)] [(d, .floatPair .f32)] [] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf he hx => ?_
  obtain ⟨va, ha, -, h1, h2⟩ := xtyped_reg hx (r := a) (c := .pfz) (by simp)
  obtain ⟨vb, hb, y0, y1, rfl⟩ := typed_reg he (r := b) (tg := .floatPair .f32)
    (by simp [List.lookup])
  obtain ⟨x0, hx0⟩ := readEReal_zf h1
  obtain ⟨x1, hx1⟩ := readEReal_zf h2
  have hex := exec_add2 (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) ha hb
  rw [add2E_pp (a := x0) (b := x1) (by simp [pairRead, hx0, hx1, pure, Except.pure])
    (show pairRead (.pair (.float .f32 y0) (.float .f32 y1)) =
      some (.ok ((y0 : EReal), (y1 : EReal))) from rfl)] at hex
  exact ⟨_, hex, pc_one hpc, fault_one hf, env_one ⟨_, _, rfl⟩, xTyped_nil, frame_one⟩

/-- **`mov.b64 d, {a, b}` of an FP32 real and an FP32-or-`-∞` word** gives a `pfn` word. -/
theorem xs_packFN {pc d a b : Nat} (hc : sAtS[pc] = some ⟨none, packOp' d a b⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) (hab : a ≠ b) :
    XStepOk p L g pc 1 [(a, .float .f32), (b, .floatOrNegInf)] [] [] [(d, .pfn)] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf he _ => ?_
  obtain ⟨va, ha, x, rfl⟩ := typed_reg he (r := a) (tg := .float .f32) (by simp [List.lookup])
  obtain ⟨vb, hb, hvb⟩ := typed_reg he (r := b) (tg := .floatOrNegInf)
    (by simp [List.lookup, beq_false_of_ne (Ne.symm hab)])
  have hex := exec_pack (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) ha hb
  simp only [show (Value.float .f32 x).bytes = 4 from rfl, negInf_bytes hvb, and_self,
    ↓reduceIte, joinValue_fl] at hex
  exact ⟨_, hex, pc_one hpc, fault_one hf, by intro r tg hl; simp at hl,
    x_one ⟨x, vb, rfl, negInf_bytes hvb⟩, frame_one⟩

/-- **`mov.b64 {lo, _}, a` of a `pfn` word** gives an FP32 real. -/
theorem xs_unpackFN {pc lo a : Nat}
    (hc : sAtS[pc] = some ⟨none, .move ⟨.unpack, .int .b 64, [some lo, none], [.reg a]⟩⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) :
    XStepOk p L g pc 1 [] [(a, .pfn)] [(lo, .float .f32)] [] [lo] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf _ hx => ?_
  obtain ⟨va, ha, x, hi, rfl, h4⟩ := xtyped_reg hx (r := a) (c := .pfn) (by simp)
  have hex := exec_unpackLo (L := L) (g := g) (t := u) (lo := lo) (hpc ▸ hsw) ha
  have h8 : (Value.pair (.float .f32 x) hi).bytes = 8 := by simp [Value.bytes, h4]; rfl
  simp only [h8, split_pair, h4, true_and] at hex
  exact ⟨_, hex, pc_one hpc, fault_one hf, env_one ⟨x, rfl⟩, xTyped_nil, frame_one⟩

/-- **`mov.b64 d, {a, a}` of a scale word** gives its scale pair. -/
theorem xs_packK {pc d a i : Nat} (hi : i = 0 ∨ i = 2) (hc : sAtS[pc] = some ⟨none, packOp' d a a⟩)
    (hsw : pc ∉ Assumptions.swExp2Sites) :
    XStepOk p L g pc 1 [] [(a, .k i)] [] [(d, .k (i + 1))] [d] := by
  refine XStepOk.one hc rfl hsw fun u hpc hf _ hx => ?_
  obtain ⟨va, ha, hva⟩ := xtyped_reg hx (r := a) (c := .k i) (by simp)
  simp only [XC.sat] at hva
  subst hva
  have hex := exec_pack (L := L) (g := g) (t := u) (d := d) (hpc ▸ hsw) ha ha
  rcases hi with rfl | rfl <;>
  · simp only [kval, show (Softmax.w32 (Softmax.paramW p.scaleLog2Bits)).bytes = 4 from rfl,
      show (Softmax.w32 (Softmax.paramW p.invScaleBits)).bytes = 4 from rfl, and_self,
      ↓reduceIte] at hex
    exact ⟨_, hex, pc_one hpc, fault_one hf, by intro r tg hl; simp at hl, x_one rfl,
      frame_one⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Cl =====
/-! # Cluster class steps of the softmax landings -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data (scale_word)

noncomputable section

variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

theorem envTyped_of_mem {l : List (Nat × VTag)} {t : TState}
    (h : ∀ r tg, (r, tg) ∈ l → ∃ v, t.regs r = some v ∧ tg.sat v) : EnvTyped l t :=
  fun r tg hl => h r tg (lookup_mem' hl)

/-- The value points of a plain round (pcs 6877 to 6885). -/
@[expose] def itC3 : List Item :=
  [.setp (.unord .ne) 645 5509 4286578688, .selp 5510 (.reg 5509) (.f32imm 0) 645,
   .sub 5511 7255 5510, .mul 5512 7133 5511, .ex2 true 5513 5512,
   .setp (.ord .ge) 646 5512 3238002688, .selp 7256 (.reg 7255) (.reg 5509) 646,
   .selp 5514 (.reg 7255) (.reg 5510) 646, .selp 1492 (.f32imm 1065353216) (.reg 5513) 646]

@[expose] def domC3 : List Nat := [5509, 7255, 7133]

theorem c3_runOk : runOk (fun pc => sAtS[pc]) 6877 domC3 itC3 = true := by decide +kernel

/-- The facts of the plain round's values. -/
@[expose] def C3Out (p : Params) (R : Nat → Value) : Prop :=
  (∃ b, R 645 = .pred b) ∧ NegInfOrF32 (R 5511) ∧ NegInfOrF32 (R 5512) ∧
    (∃ y, R 5513 = .float .f32 y) ∧ (∃ b, R 646 = .pred b) ∧ NegInfOrF32 (R 7256) ∧
    XC.sat p (R 5510) .zf ∧ XC.sat p (R 5514) .zf ∧ XC.sat p (R 1492) .f1

theorem c3_ok (V : Nat → Value) (h59 : NegInfOrF32 (V 5509))
    (h55 : NegInfOrF32 (V 7255)) {σ : ℝ}
    (hσ : readEReal .f32 (V 7133) = some (.ok (σ : EReal))) (h0 : 0 < σ) :
    RunOkV V itC3 ∧ C3Out p (runV V itC3) := by
  have hb0 := readEReal_b0'
  rcases h59 with h59 | ⟨M, h59⟩ <;> rcases h55 with h55 | ⟨m, h55⟩
  · simp [RunOkV, C3Out, XC.sat, ZF, NegInfOrF32, itC3, Item.out, Item.upd, Item.vals, Item.one,
      opndVal, h59, h55, setpE_ne_nn, subE_nx hb0, mulE_sn hσ h0, ex2E_n,
      setpE_ge_n _ readEReal_m8', Function.update, Value.bytes, okPred, Except.map, FVal.toValue,
      FloatFmt.bytes, okVal]
  · by_cases hk : -8 ≤ σ * m <;>
    simp [RunOkV, C3Out, XC.sat, ZF, NegInfOrF32, itC3, Item.out, Item.upd, Item.vals, Item.one,
      opndVal, h59, h55, setpE_ne_nn, subE_fx hb0, mulE_sx hσ, ex2E_f, setpE_ge_f, hk,
      Function.update, Value.bytes, okPred, Except.map, FloatFmt.bytes, okVal]
  · simp [RunOkV, C3Out, XC.sat, ZF, NegInfOrF32, itC3, Item.out, Item.upd, Item.vals, Item.one,
      opndVal, h59, h55, setpE_ne_fn, subE_nx (readEReal_ff' M), mulE_sn hσ h0, ex2E_n,
      setpE_ge_n _ readEReal_m8', Function.update, Value.bytes, okPred, Except.map, FVal.toValue,
      FloatFmt.bytes, okVal]
  · by_cases hk : -8 ≤ σ * (m - M) <;>
    simp [RunOkV, C3Out, XC.sat, ZF, NegInfOrF32, itC3, Item.out, Item.upd, Item.vals, Item.one,
      opndVal, h59, h55, setpE_ne_fn, subE_fx (readEReal_ff' M), mulE_sx hσ, ex2E_f, setpE_ge_f,
      hk, Function.update, Value.bytes, okPred, Except.map, FloatFmt.bytes, okVal]

/-- The outputs of the plain round's value points. -/
@[expose] def oEC3 : List (Nat × VTag) :=
  [prdS 645, (5511, .floatOrNegInf), (5512, .floatOrNegInf), (5513, .float .f32),
   prdS 646, (7256, .floatOrNegInf)]

@[expose] def oXC3 : List (Nat × XC) := [(5510, .zf), (5514, .zf), (1492, .f1)]

theorem xs_C3 (hp : Pre p L m) :
    XStepOk p L g 6877 9 [(5509, .floatOrNegInf), (7255, .floatOrNegInf)] [(7133, .k 0)]
      oEC3 oXC3 (runW itC3) := by
  intro u hpc hf hsub hac he hx
  obtain ⟨v59, h59, hv59⟩ := typed_reg he (r := 5509) (tg := .floatOrNegInf) (by decide)
  obtain ⟨v55, h55, hv55⟩ := typed_reg he (r := 7255) (tg := .floatOrNegInf) (by decide)
  obtain ⟨v33, h33, hv33⟩ := xtyped_reg hx (r := 7133) (c := .k 0) (by simp)
  simp only [XC.sat, kval] at hv33
  subst hv33
  obtain ⟨hrd, hpos⟩ := scale_word hp
  let V : Nat → Value := fun r => (u.regs r).getD (.bits 32 0)
  have e59 : V 5509 = v59 := by simp [V, h59]
  have e55 : V 7255 = v55 := by simp [V, h55]
  have e33 : V 7133 = Softmax.w32 (Softmax.paramW p.scaleLog2Bits) := by simp [V, h33]
  obtain ⟨hok, hout⟩ := c3_ok (p := p) V (e59 ▸ hv59) (e55 ▸ hv55) (e33 ▸ hrd) hpos
  have hq : runReq V itC3 = true := by
    simp [runReq, itC3, Item.req, Item.upd, Item.vals, Function.update, isPred, isRegOrF32,
      fcmpBase]
  have hS := run_stepsS (L := L) (g := g) (fun _ _ h => sAtS_kernel h) itC3 6877 domC3 V
    c3_runOk rfl hq (runFn_of_noFn _ _ rfl) hok
  obtain ⟨t', hr, h1, h2, h3, h4, h5, h6⟩ := hS u hpc hsub hac hf (by
    intro r hr
    simp only [domC3, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [h59, e59]
    · rw [h55, e55]
    · rw [h33, e33])
  have hd : ∀ r, r ∈ runDom domC3 itC3 → t'.regs r = some (runV V itC3 r) := h6
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := hout
  refine ⟨t', hr, h1, h4, h2, h3, envTyped_of_mem ?_, ?_, h5⟩
  · intro r tg hm
    simp only [oEC3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, hd _ (by decide), o1⟩
    · exact ⟨_, hd _ (by decide), o2⟩
    · exact ⟨_, hd _ (by decide), o3⟩
    · exact ⟨_, hd _ (by decide), o4⟩
    · exact ⟨_, hd _ (by decide), o5⟩
    · exact ⟨_, hd _ (by decide), o6⟩
  · intro r c hm
    simp only [oXC3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, hd _ (by decide), o7⟩
    · exact ⟨_, hd _ (by decide), o8⟩
    · exact ⟨_, hd _ (by decide), o9⟩

/-- The value points of a bias round (pcs 5666 to 5674). -/
@[expose] def itC2 : List Item :=
  [.setp (.unord .ne) 635 4560 4286578688, .selp 4561 (.reg 4560) (.f32imm 0) 635,
   .sub 4562 7251 4561, .mul 4563 7132 4562, .ex2 true 4564 4563,
   .setp (.ord .ge) 636 4563 3238002688, .selp 7256 (.reg 7251) (.reg 4560) 636,
   .selp 4565 (.reg 7251) (.reg 4561) 636, .selp 1362 (.f32imm 1065353216) (.reg 4564) 636]

@[expose] def domC2 : List Nat := [4560, 7251, 7132]

theorem c2_runOk : runOk (fun pc => sAtS[pc]) 5666 domC2 itC2 = true := by decide +kernel

/-- The facts of the bias round's values. -/
@[expose] def C2Out (p : Params) (R : Nat → Value) : Prop :=
  (∃ b, R 635 = .pred b) ∧ NegInfOrF32 (R 4562) ∧ NegInfOrF32 (R 4563) ∧
    (∃ y, R 4564 = .float .f32 y) ∧ (∃ b, R 636 = .pred b) ∧ NegInfOrF32 (R 7256) ∧
    XC.sat p (R 4561) .zf ∧ XC.sat p (R 4565) .zf ∧ XC.sat p (R 1362) .f1

theorem c2_ok (V : Nat → Value) (h59 : NegInfOrF32 (V 4560))
    (h55 : NegInfOrF32 (V 7251)) {σ : ℝ}
    (hσ : readEReal .f32 (V 7132) = some (.ok (σ : EReal))) (h0 : 0 < σ) :
    RunOkV V itC2 ∧ C2Out p (runV V itC2) := by
  have hb0 := readEReal_b0'
  rcases h59 with h59 | ⟨M, h59⟩ <;> rcases h55 with h55 | ⟨m, h55⟩
  · simp [RunOkV, C2Out, XC.sat, ZF, NegInfOrF32, itC2, Item.out, Item.upd, Item.vals, Item.one,
      opndVal, h59, h55, setpE_ne_nn, subE_nx hb0, mulE_sn hσ h0, ex2E_n,
      setpE_ge_n _ readEReal_m8', Function.update, Value.bytes, okPred, Except.map, FVal.toValue,
      FloatFmt.bytes, okVal]
  · by_cases hk : -8 ≤ σ * m <;>
    simp [RunOkV, C2Out, XC.sat, ZF, NegInfOrF32, itC2, Item.out, Item.upd, Item.vals, Item.one,
      opndVal, h59, h55, setpE_ne_nn, subE_fx hb0, mulE_sx hσ, ex2E_f, setpE_ge_f, hk,
      Function.update, Value.bytes, okPred, Except.map, FloatFmt.bytes, okVal]
  · simp [RunOkV, C2Out, XC.sat, ZF, NegInfOrF32, itC2, Item.out, Item.upd, Item.vals, Item.one,
      opndVal, h59, h55, setpE_ne_fn, subE_nx (readEReal_ff' M), mulE_sn hσ h0, ex2E_n,
      setpE_ge_n _ readEReal_m8', Function.update, Value.bytes, okPred, Except.map, FVal.toValue,
      FloatFmt.bytes, okVal]
  · by_cases hk : -8 ≤ σ * (m - M) <;>
    simp [RunOkV, C2Out, XC.sat, ZF, NegInfOrF32, itC2, Item.out, Item.upd, Item.vals, Item.one,
      opndVal, h59, h55, setpE_ne_fn, subE_fx (readEReal_ff' M), mulE_sx hσ, ex2E_f, setpE_ge_f,
      hk, Function.update, Value.bytes, okPred, Except.map, FloatFmt.bytes, okVal]

/-- The outputs of the bias round's value points. -/
@[expose] def oEC2 : List (Nat × VTag) :=
  [prdS 635, (4562, .floatOrNegInf), (4563, .floatOrNegInf), (4564, .float .f32),
   prdS 636, (7256, .floatOrNegInf)]

@[expose] def oXC2 : List (Nat × XC) := [(4561, .zf), (4565, .zf), (1362, .f1)]

theorem xs_C2 (hp : Pre p L m) :
    XStepOk p L g 5666 9 [(4560, .floatOrNegInf), (7251, .floatOrNegInf)] [(7132, .k 0)]
      oEC2 oXC2 (runW itC2) := by
  intro u hpc hf hsub hac he hx
  obtain ⟨v59, h59, hv59⟩ := typed_reg he (r := 4560) (tg := .floatOrNegInf) (by decide)
  obtain ⟨v55, h55, hv55⟩ := typed_reg he (r := 7251) (tg := .floatOrNegInf) (by decide)
  obtain ⟨v33, h33, hv33⟩ := xtyped_reg hx (r := 7132) (c := .k 0) (by simp)
  simp only [XC.sat, kval] at hv33
  subst hv33
  obtain ⟨hrd, hpos⟩ := scale_word hp
  let V : Nat → Value := fun r => (u.regs r).getD (.bits 32 0)
  have e59 : V 4560 = v59 := by simp [V, h59]
  have e55 : V 7251 = v55 := by simp [V, h55]
  have e33 : V 7132 = Softmax.w32 (Softmax.paramW p.scaleLog2Bits) := by simp [V, h33]
  obtain ⟨hok, hout⟩ := c2_ok (p := p) V (e59 ▸ hv59) (e55 ▸ hv55) (e33 ▸ hrd) hpos
  have hq : runReq V itC2 = true := by
    simp [runReq, itC2, Item.req, Item.upd, Item.vals, Function.update, isPred, isRegOrF32,
      fcmpBase]
  have hS := run_stepsS (L := L) (g := g) (fun _ _ h => sAtS_kernel h) itC2 5666 domC2 V
    c2_runOk rfl hq (runFn_of_noFn _ _ rfl) hok
  obtain ⟨t', hr, h1, h2, h3, h4, h5, h6⟩ := hS u hpc hsub hac hf (by
    intro r hr
    simp only [domC2, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [h59, e59]
    · rw [h55, e55]
    · rw [h33, e33])
  have hd : ∀ r, r ∈ runDom domC2 itC2 → t'.regs r = some (runV V itC2 r) := h6
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := hout
  refine ⟨t', hr, h1, h4, h2, h3, envTyped_of_mem ?_, ?_, h5⟩
  · intro r tg hm
    simp only [oEC2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, hd _ (by decide), o1⟩
    · exact ⟨_, hd _ (by decide), o2⟩
    · exact ⟨_, hd _ (by decide), o3⟩
    · exact ⟨_, hd _ (by decide), o4⟩
    · exact ⟨_, hd _ (by decide), o5⟩
    · exact ⟨_, hd _ (by decide), o6⟩
  · intro r c hm
    simp only [oXC2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, hd _ (by decide), o7⟩
    · exact ⟨_, hd _ (by decide), o8⟩
    · exact ⟨_, hd _ (by decide), o9⟩

/-- The value points of a first round (pcs 4395, 4396). -/
@[expose] def itC1 : List Item :=
  [.setp (.unord .ne) 622 7256 4286578688, .selp 3685 (.reg 7256) (.f32imm 0) 622]

@[expose] def domC1 : List Nat := [7256]

theorem c1_runOk : runOk (fun pc => sAtS[pc]) 4395 domC1 itC1 = true := by decide +kernel

theorem c1_ok (V : Nat → Value) (h56 : NegInfOrF32 (V 7256)) :
    RunOkV V itC1 ∧ (∃ b, runV V itC1 622 = .pred b) ∧ XC.sat p (runV V itC1 3685) .zf := by
  rcases h56 with h56 | ⟨M, h56⟩
  · simp [RunOkV, XC.sat, ZF, itC1, Item.out, Item.upd, Item.vals, opndVal, h56, setpE_ne_nn,
      Function.update, Value.bytes, okPred, Except.map]
  · simp [RunOkV, XC.sat, ZF, itC1, Item.out, Item.upd, Item.vals, opndVal, h56, setpE_ne_fn,
      Function.update, Value.bytes, okPred, Except.map, FloatFmt.bytes]

theorem xs_C1 :
    XStepOk p L g 4395 2 [(7256, .floatOrNegInf)] [] [prdS 622] [(3685, .zf)]
      (runW itC1) := by
  intro u hpc hf hsub hac he _
  obtain ⟨v56, h56, hv56⟩ := typed_reg he (r := 7256) (tg := .floatOrNegInf) (by decide)
  let V : Nat → Value := fun r => (u.regs r).getD (.bits 32 0)
  have e56 : V 7256 = v56 := by simp [V, h56]
  obtain ⟨hok, o1, o2⟩ := c1_ok (p := p) V (e56 ▸ hv56)
  have hq : runReq V itC1 = true := by
    simp [runReq, itC1, Item.req, Item.upd, Item.vals, Function.update, isPred, isRegOrF32,
      fcmpBase]
  have hS := run_stepsS (L := L) (g := g) (fun _ _ h => sAtS_kernel h) itC1 4395 domC1 V
    c1_runOk rfl hq (runFn_of_noFn _ _ rfl) hok
  obtain ⟨t', hr, h1, h2, h3, h4, h5, h6⟩ := hS u hpc hsub hac hf (by
    intro r hr
    simp only [domC1, List.mem_cons, List.mem_nil_iff, or_false] at hr
    subst hr; rw [h56, e56])
  have hd : ∀ r, r ∈ runDom domC1 itC1 → t'.regs r = some (runV V itC1 r) := h6
  refine ⟨t', hr, h1, h4, h2, h3, envTyped_of_mem ?_, ?_, h5⟩
  · intro r tg hm
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨_, hd _ (by decide), o1⟩
  · intro r c hm
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨_, hd _ (by decide), o2⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Sg =====
/-! # Software `exp2` and parameter class steps -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

/-- The class index of a software `exp2` constant slot. -/
@[expose] def slotK : CuteSlot → Nat
  | .kM => 10 | .cM => 11 | .k2 => 12 | .c2 => 13 | .k3 => 14 | .c3 => 15 | .k1 => 16
  | .c1 => 17 | .k0 => 18 | .c0 => 19 | _ => 0

/-- The lane inputs, lane outputs and constant classes of an instance. -/
@[expose] def segIn (sm : SegMatch CuteSlot) : List Nat := sm.shape.io.map fun q => segReg sm q.1
@[expose] def segOut (sm : SegMatch CuteSlot) : List Nat := sm.shape.io.map fun q => segReg sm q.2
@[expose] def segCR (sm : SegMatch CuteSlot) : List Nat :=
  sm.shape.consts.map fun q => segReg sm q.1
@[expose] def segK (sm : SegMatch CuteSlot) : List (Nat × XC) :=
  sm.shape.consts.map fun q => (segReg sm q.1, .k (slotK q.1))
@[expose] def segNE (sm : SegMatch CuteSlot) : List (Nat × VTag) :=
  (segIn sm).map (·, .floatOrNegInf)
@[expose] def segNX (sm : SegMatch CuteSlot) : List (Nat × XC) :=
  if sm.shape.defines then [] else segK sm
@[expose] def segOE (sm : SegMatch CuteSlot) : List (Nat × VTag) :=
  (segOut sm).map (·, .float .f32)
@[expose] def segOX (sm : SegMatch CuteSlot) : List (Nat × XC) :=
  if sm.shape.defines then segK sm else []

theorem lookup_map_tag {tg : VTag} {l : List Nat} {r : Nat} {t : VTag}
    (h : (l.map (·, tg)).lookup r = some t) : r ∈ l ∧ t = tg := by
  have hm := lookup_mem' h
  simp only [List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨a, ha, rfl, rfl⟩ := hm
  exact ⟨ha, rfl⟩

/-- **A software `exp2` instance** from real-or-`-∞` inputs (and, reusing, its constants)
gives FP32 outputs (and, defining, its constants). -/
theorem xs_seg {pc : Nat} {sm : SegMatch CuteSlot} {op : Op}
    (hc : sAtS[pc] = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hs : Assumptions.swExp2Sites.contains pc = true) (hm : cuteExp2.matchAt kernel pc = some sm)
    (hst : pc ≤ sm.stop) (hno : (segOut sm).Nodup) (hnc : (segCR sm).Nodup)
    (hdis : ∀ r ∈ segCR sm, r ∉ segOut sm)
    (hk : ∀ q ∈ sm.shape.consts, kval p (slotK q.1) = q.2) :
    XStepOk p L g pc (sm.stop - pc) (segNE sm) (segNX sm) (segOE sm) (segOX sm) (segW sm) := by
  intro u hpc hf hsub hac he hx
  let V : Nat → Value := fun r => (u.regs r).getD (.bits 32 0)
  let dom : List Nat := segIn sm ++ (if sm.shape.defines then [] else segCR sm)
  have hinV : ∀ q ∈ sm.shape.io, u.regs (segReg sm q.1) = some (V (segReg sm q.1)) ∧
      NegInfOrF32 (V (segReg sm q.1)) := by
    intro q hq
    obtain ⟨v, hv, hs⟩ := he (segReg sm q.1) .floatOrNegInf
      (Softmax.Data.S10.lookup_const (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have e : V (segReg sm q.1) = v := by simp [V, hv]
    exact ⟨by rw [hv, e], e ▸ hs⟩
  have hkV : sm.shape.defines = false → ∀ q ∈ sm.shape.consts,
      u.regs (segReg sm q.1) = some (V (segReg sm q.1)) ∧ V (segReg sm q.1) = q.2 := by
    intro hd q hq
    have hmem : (segReg sm q.1, XC.k (slotK q.1)) ∈ segNX sm := by
      simp only [segNX, hd, Bool.false_eq_true, ↓reduceIte, segK]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    obtain ⟨v, hv, hsat⟩ := hx _ _ hmem
    simp only [XC.sat] at hsat
    have e : V (segReg sm q.1) = v := by simp [V, hv]
    exact ⟨by rw [hv, e], e ▸ hsat.trans (hk q hq)⟩
  have hdom : ∀ r ∈ dom, u.regs r = some (V r) := by
    intro r hr
    simp only [dom, List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      exact (hinV q hq).1
    · cases hd : sm.shape.defines
      · rw [hd] at hr
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        exact (hkV hd q hq).1
      · rw [hd] at hr; cases hr
  have hS := sw_stepsS (L := L) (g := g) (code := fun pc => sAtS[pc])
    (fun _ _ h => sAtS_kernel h) hc hl hs hm
    (dom := dom) (fun q hq => List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)) hno hnc
    (V := V) (fun t htp hd => by
      refine execSwExp2_ok ?_ ?_
      · cases hdf : sm.shape.defines
        · refine .inr fun q hq => ?_
          rw [hd _ (List.mem_append_right _ (by
            simp only [hdf, Bool.false_eq_true, ↓reduceIte, segCR]
            exact List.mem_map.mpr ⟨q, hq, rfl⟩)), (hkV hdf q hq).2]
        · exact .inl rfl
      · intro q hq
        refine ⟨_, hd _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)), ?_⟩
        rcases (hinV q hq).2 with h | h
        · exact swExp2Lane_ok (.inr h)
        · exact swExp2Lane_ok (.inl h))
  obtain ⟨t', hr, h1, h2, h3, h4, h5, h6⟩ := hS u hpc hsub hac hf hdom
  refine ⟨t', hr, by omega, h4, h2, h3, ?_, ?_, h5⟩
  · intro r tg hlk
    obtain ⟨hr', rfl⟩ := lookup_map_tag hlk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr'
    refine ⟨_, h6 _ ?_, swLane (V (segReg sm q.1)), ?_⟩
    · simp only [Piece.dom, segKeys, List.mem_append]
      exact .inl (.inl (List.mem_map.mpr ⟨q, hq, rfl⟩))
    · simp only [valueEx, segVals]
      rw [lookup_append_some (lookup_map_mem (k := fun io : CuteSlot × CuteSlot => segReg sm io.2)
        (w := fun io => Value.float .f32 (swLane (V (segReg sm io.1)))) _ hno q hq)]
      rfl
  · intro r c hmem
    cases hdf : sm.shape.defines
    · simp [segOX, hdf] at hmem
    · simp only [segOX, hdf, ↓reduceIte, segK, List.mem_map, Prod.mk.injEq] at hmem
      obtain ⟨q, hq, rfl, rfl⟩ := hmem
      have hcr : segReg sm q.1 ∈ segCR sm := List.mem_map.mpr ⟨q, hq, rfl⟩
      refine ⟨_, h6 _ ?_, ?_⟩
      · simp only [Piece.dom, segKeys, hdf, ↓reduceIte, List.mem_append]
        exact .inl (.inr hcr)
      · simp only [XC.sat, valueEx, segVals, hdf, ↓reduceIte]
        rw [lookup_append_none (lookup_map_none _ (hdis _ hcr)),
          lookup_map_mem (k := fun q : CuteSlot × Value => segReg sm q.1) (w := Prod.snd) _ hnc
            q hq]
        exact (hk q hq).symm

/-- The shape of a 32-bit parameter load into `d`. -/
@[expose] def ldpOkS (ins : Instr) (d : Nat) : Bool :=
  ins.guard.isNone && match ins.op with
  | .mem a => a.rule == some .threadMove && a.regs == [d] && a.elem.width == 32 &&
      a.ext == .same && (Op.mem a).isLocal
  | _ => false

/-- The parameter a load names. -/
@[expose] def ldpBaseS (ins : Instr) : Option String :=
  match ins.op with
  | .mem a => match a.addr.base with
    | .param nm false => some nm
    | _ => none
  | _ => none

/-- **A 32-bit parameter load** gives the parameter's low word. -/
theorem xs_paramV {pc d : Nat} {ins : Instr} {nm : String} {x : BitVec 64}
    (hc : sAtS[pc] = some ins) (hsw : pc ∉ Assumptions.swExp2Sites) (hok : ldpOkS ins d = true)
    (hb : ldpBaseS ins = some nm) (hx : L.params nm = some x) {oX : List (Nat × XC)}
    (hX : ∀ r c, (r, c) ∈ oX → r = d ∧ c.sat p (.bits 32 (truncBits 32 x))) :
    XStepOk p L g pc 1 [] [] [(d, .bits 32)] oX [d] := by
  obtain ⟨gd, op⟩ := ins
  simp only [ldpOkS, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨rfl, hop⟩ := hok
  cases op with
  | mem a =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hop
    obtain ⟨⟨⟨⟨hr, hd⟩, hw⟩, he⟩, hloc⟩ := hop
    have hb' : a.addr.base = .param nm false := by
      simp only [ldpBaseS] at hb
      split at hb <;> cases hb
      assumption
    have hcore : Assumptions.coreOp (.mem a) = true := rfl
    refine XStepOk.one hc hloc hsw fun u hpc hf _ _ => ?_
    refine ⟨next (setReg u d (.bits 32 (truncBits 32 x))), ?_, pc_one hpc, fault_one hf,
      env_one ⟨_, rfl⟩, ?_, frame_one⟩
    · rw [execA_core (hpc ▸ hsw) hcore]
      simp only [execLocal, Op.rule, hr, execMove, hb', hd, hw, hx, he, MemExt.extendBits]
      rfl
    · intro r c hm
      obtain ⟨rfl, hs⟩ := hX r c hm
      exact ⟨_, by simp [next, setReg], hs⟩
  | _ => simp at hop

/-- The scalar parameter words the softmax code loads. -/
@[expose] def pval (p : Params) : Nat → Nat
  | 12 => p.scaleLog2Bits | 14 => p.invScaleBits | 17 => p.heads | 19 => p.batch | 22 => 800
  | _ => 0

theorem param_val (hp : Pre p L m) {i : Nat} (hi : i ∈ [12, 14, 17, 19, 22]) :
    L.params (param i) = some (BitVec.ofNat 64 (pval p i)) := by
  refine (hp.values (i, pval p i) ?_).2
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [Params.scalarWords, pval]

/-- **A checked parameter load** with its class (`k 0`: the scale word, `k 2`: the inverse
scale word). -/
theorem xs_param (hp : Pre p L m) {pc d i : Nat} {k : Option Nat} {ins : Instr}
    (hc : sAtS[pc] = some ins) (hsw : pc ∉ Assumptions.swExp2Sites) (hok : ldpOkS ins d = true)
    (hb : ldpBaseS ins = some (param i)) (hi : i ∈ [12, 14, 17, 19, 22])
    (hk : k = none ∨ (k = some 0 ∧ i = 12) ∨ (k = some 2 ∧ i = 14)) :
    XStepOk p L g pc 1 [] [] [(d, .bits 32)] (k.toList.map (d, .k ·)) [d] := by
  refine xs_paramV hc hsw hok hb (param_val hp hi) fun r c hm => ?_
  rcases hk with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hm
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton,
      Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨rfl, rfl⟩
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton,
      Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨rfl, rfl⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Tab =====
/-! # The registered class steps of the softmax landings, decided by a table -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

/-- A registered class step. -/
inductive KS where
  | ex2NI (fz : Bool) (d a : Nat)
  | negK (d a : Nat)
  | mulKNI (d a b : Nat)
  | fma2KNI (i d a b c : Nat)
  | unpackNI (lo hi a : Nat)
  | packNI (d a b : Nat)
  | widen (d a : Nat)
  | cvtP (d a b : Nat)
  | fma2K (i d a b c : Nat)
  | packBf (d a b : Nat)
  | bldUnpack (lo hi a : Nat)
  | subNIZF (d a b : Nat)
  | mulZF (d a b : Nat)
  | mulF1 (d a b : Nat)
  | movZ (d : Nat)
  | packFZ (d a b : Nat) (fa fb : Bool)
  | add2FZ (d a b : Nat)
  | packFN (d a b : Nat)
  | unpackFN (lo a : Nat)
  | packK (i d a : Nat)
  | param (i d : Nat) (k : Option Nat)
  | seg
  | c1
  | c2
  | c3
  deriving Repr

/-- The software `exp2` instances by their first pc. -/
@[expose] noncomputable def segList : List (Nat × SegMatch CuteSlot) :=
  [(6059, m6059), (6091, m6091), (6131, m6131), (6153, m6153), (6193, m6193), (6215, m6215),
   (6255, m6255), (6277, m6277), (7090, m7090), (7121, m7121), (7154, m7154), (7175, m7175),
   (7232, m7232), (7253, m7253), (7286, m7286), (7307, m7307)]

/-- The `mov.b64 {lo, hi}, a` and `mov.b32 {lo, hi}, a` unpacks. -/
abbrev unpackOp (w lo hi a : Nat) : Op :=
  .move ⟨.unpack, .int .b w, [some lo, some hi], [.reg a]⟩

/-- The instruction a one-instruction class step reads (`none`: no fixed instruction). -/
@[expose] def KS.op : KS → Option Op
  | .ex2NI fz d a => some (.float { ex2I fz with dsts := [some d], srcs := [.reg a] })
  | .negK d a => some (.float { negI with dsts := [some d], srcs := [.reg a] })
  | .mulKNI d a b | .mulZF d a b | .mulF1 d a b =>
    some (.float { mulI with dsts := [some d], srcs := [.reg a, .reg b] })
  | .fma2KNI _ d a b c | .fma2K _ d a b c => some (fma2Op d a b c)
  | .unpackNI lo hi a => some (unpackOp 64 lo hi a)
  | .bldUnpack lo hi a => some (unpackOp 32 lo hi a)
  | .packNI d a b | .packBf d a b | .packFZ d a b .. | .packFN d a b => some (packOp' d a b)
  | .packK _ d a => some (packOp' d a a)
  | .widen d a => some (.cvt (widenC d a))
  | .cvtP d a b => some (.cvt (cvtPC d a b))
  | .subNIZF d a b => some (.float { subI with dsts := [some d], srcs := [.reg a, .reg b] })
  | .movZ d => some (.move ⟨.scalar, .int .b 32, [some d], [.f32imm 0]⟩)
  | .add2FZ d a b => some (.float { add2I with dsts := [some d], srcs := [.reg a, .reg b] })
  | .unpackFN lo a => some (.move ⟨.unpack, .int .b 64, [some lo, none], [.reg a]⟩)
  | _ => none

/-- The FP32-or-`zf` needs of a `packFZ` operand. -/
@[expose] def fzE (r : Nat) (f : Bool) : List (Nat × VTag) := if f then [(r, .float .f32)] else []
@[expose] def fzX (r : Nat) (f : Bool) : List (Nat × XC) := if f then [] else [(r, .zf)]

/-- The class step of a software `exp2` instance at `pc`. -/
@[expose] noncomputable def segKind (pc : Nat) : Kind :=
  match segList.lookup pc with
  | some sm => ⟨sm.stop - pc, segNE sm, segNX sm, segOE sm, segOX sm, segW sm⟩
  | none => ⟨0, [], [], [], [], []⟩

/-- **The class step of a table entry** at `pc`, the instances' steps `sk`. -/
@[expose] def KS.toKindW (sk : Nat → Kind) (pc : Nat) : KS → Kind
  | .ex2NI _ d a => ⟨1, [(a, .floatOrNegInf)], [], [(d, .float .f32)], [], [d]⟩
  | .negK d a => ⟨1, [], [(a, .k 0)], [(d, .float .f32)], [], [d]⟩
  | .mulKNI d a b => ⟨1, [(b, .floatOrNegInf)], [(a, .k 0)], [(d, .floatOrNegInf)], [], [d]⟩
  | .fma2KNI i d a b c => ⟨1, [(c, .floatPair .f32)], [(a, .pni), (b, .k i)], [], [(d, .pni)], [d]⟩
  | .unpackNI lo hi a =>
    ⟨1, [], [(a, .pni)], [(lo, .floatOrNegInf), (hi, .floatOrNegInf)], [], [lo, hi]⟩
  | .packNI d a b => ⟨1, [(a, .floatOrNegInf), (b, .floatOrNegInf)], [], [], [(d, .pni)], [d]⟩
  | .widen d a => ⟨1, [], [(a, .half)], [(d, .floatOrNegInf)], [], [d]⟩
  | .cvtP d a b => ⟨1, [(a, .float .f32), (b, .float .f32)], [], [(d, .floatPair .bf16)], [], [d]⟩
  | .fma2K i d a b c =>
    ⟨1, [(a, .floatPair .f32), (c, .floatPair .f32)], [(b, .k i)], [(d, .floatPair .f32)], [], [d]⟩
  | .packBf d a b =>
    ⟨1, [(a, .floatPair .bf16), (b, .floatPair .bf16)], [], [(d, .floatDataPair)], [], [d]⟩
  | .bldUnpack lo hi a => ⟨1, [], [(a, .bw)], [], [(lo, .half), (hi, .half)], [lo, hi]⟩
  | .subNIZF d a b => ⟨1, [(a, .floatOrNegInf)], [(b, .zf)], [(d, .floatOrNegInf)], [], [d]⟩
  | .mulZF d a b => ⟨1, [(b, .float .f32)], [(a, .zf)], [(d, .float .f32)], [], [d]⟩
  | .mulF1 d a b => ⟨1, [(a, .float .f32)], [(b, .f1)], [(d, .float .f32)], [], [d]⟩
  | .movZ d => ⟨1, [], [], [(d, .bits 32)], [(d, .zf)], [d]⟩
  | .packFZ d a b fa fb => ⟨1, fzE a fa ++ fzE b fb, fzX a fa ++ fzX b fb, [], [(d, .pfz)], [d]⟩
  | .add2FZ d a b => ⟨1, [(b, .floatPair .f32)], [(a, .pfz)], [(d, .floatPair .f32)], [], [d]⟩
  | .packFN d a b => ⟨1, [(a, .float .f32), (b, .floatOrNegInf)], [], [], [(d, .pfn)], [d]⟩
  | .unpackFN lo a => ⟨1, [], [(a, .pfn)], [(lo, .float .f32)], [], [lo]⟩
  | .packK i d a => ⟨1, [], [(a, .k i)], [], [(d, .k (i + 1))], [d]⟩
  | .param _ d k => ⟨1, [], [], [(d, .bits 32)], k.toList.map (d, .k ·), [d]⟩
  | .seg => sk pc
  | .c1 => ⟨2, [(7256, .floatOrNegInf)], [], [prdS 622], [(3685, .zf)], runW itC1⟩
  | .c2 => ⟨9, [(4560, .floatOrNegInf), (7251, .floatOrNegInf)], [(7132, .k 0)], oEC2, oXC2,
      runW itC2⟩
  | .c3 => ⟨9, [(5509, .floatOrNegInf), (7255, .floatOrNegInf)], [(7133, .k 0)], oEC3, oXC3,
      runW itC3⟩

/-- **The class step of a table entry** at `pc`. -/
@[expose] noncomputable def KS.toKind (pc : Nat) (ks : KS) : Kind := ks.toKindW segKind pc

/-- The decided side conditions of a software `exp2` instance at `pc`. -/
@[expose] noncomputable def segOk (pc : Nat) : Bool :=
  Assumptions.swExp2Sites.contains pc &&
  (match sAtS[pc] with | some ⟨none, op⟩ => op.isLocal | _ => false) &&
  match segList.lookup pc with
  | some sm => decide (pc ≤ sm.stop) && decide (segOut sm).Nodup && decide (segCR sm).Nodup &&
      (segCR sm).all fun r => !(segOut sm).contains r
  | none => false

/-- The side conditions of a one-instruction table entry at `pc`. -/
@[expose] def KS.side (pc : Nat) : KS → Bool
  | .fma2KNI i .. => i == 1 || i == 3
  | .unpackNI lo hi _ | .bldUnpack lo hi _ => lo != hi
  | .packNI _ a b | .packBf _ a b | .packFN _ a b => a != b
  | .widen .. => Assumptions.biasWidenSites.contains pc
  | .cvtP _ a b => Assumptions.probPackSites.contains pc && a != b
  | .fma2K i _ a _ c => (i == 1 || i == 3) && a != c
  | .packK i .. => i == 0 || i == 2
  | .param i d k => (sAtS[pc]).any (ldpOkS · d) &&
      (sAtS[pc]).bind ldpBaseS == some (pnameS i) && [12, 14, 17, 19, 22].contains i &&
      (k == none || (k == some 0 && i == 12) || (k == some 2 && i == 14))
  | .c1 => pc == 4395
  | .c2 => pc == 5666
  | .c3 => pc == 6877
  | _ => true

/-- The decided side conditions of a table entry at `pc`. -/
@[expose] noncomputable def KS.ok (pc : Nat) : KS → Bool
  | .seg => segOk pc
  | ks => decide (pc ∉ Assumptions.swExp2Sites) && (ks.op.all fun op => instrB (sAtS[pc]) op) &&
      ks.side pc

end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Snd =====
/-! # Soundness of the class-step table -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}

theorem xs_zf {xs : List (Nat × XC)} {t : TState} {r : Nat} (h : XTyped p xs t)
    (hm : (r, XC.zf) ∈ xs) : ∃ v, t.regs r = some v ∧ ZF v := h r .zf hm

theorem kval_define : ∀ q ∈ cuteExp2Define.consts, kval p (slotK q.1) = q.2 := by
  intro q hq
  simp only [cuteExp2Define, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem kval_reuse : ∀ q ∈ cuteExp2Reuse.consts, kval p (slotK q.1) = q.2 := by
  intro q hq
  simp only [cuteExp2Reuse, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem segList_ok : ∀ e ∈ segList, cuteExp2.matchAt kernel e.1 = some e.2 ∧
    ∀ q ∈ e.2.shape.consts, kval p (slotK q.1) = q.2 := by
  simp only [segList, List.mem_cons, List.mem_nil_iff, or_false]
  rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl)
  exacts [⟨swMatch_6059, kval_define⟩, ⟨swMatch_6091, kval_reuse⟩, ⟨swMatch_6131, kval_reuse⟩,
    ⟨swMatch_6153, kval_reuse⟩, ⟨swMatch_6193, kval_reuse⟩, ⟨swMatch_6215, kval_reuse⟩,
    ⟨swMatch_6255, kval_reuse⟩, ⟨swMatch_6277, kval_reuse⟩, ⟨swMatch_7090, kval_define⟩,
    ⟨swMatch_7121, kval_reuse⟩, ⟨swMatch_7154, kval_reuse⟩, ⟨swMatch_7175, kval_reuse⟩,
    ⟨swMatch_7232, kval_reuse⟩, ⟨swMatch_7253, kval_reuse⟩, ⟨swMatch_7286, kval_reuse⟩,
    ⟨swMatch_7307, kval_reuse⟩]

theorem segKind_sound {pc : Nat} (h : segOk pc = true) :
    let k := segKind pc; XStepOk p L g pc k.len k.nE k.nX k.oE k.oX k.W := by
  unfold segOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hs, hc⟩, h⟩ := h
  cases hl : segList.lookup pc with
  | none => rw [hl] at h; cases h
  | some sm =>
    rw [hl] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨hst, hno⟩, hnc⟩, hdis⟩ := h
    obtain ⟨hm, hk⟩ := segList_ok (p := p) _ (lookup_mem' hl)
    cases hs' : sAtS[pc] with
    | none => rw [hs'] at hc; cases hc
    | some ins =>
      obtain ⟨gd, op⟩ := ins
      rw [hs'] at hc
      cases gd with
      | some _ => cases hc
      | none =>
        simp only [segKind, hl]
        exact xs_seg hs' hc hs hm hst hno hnc hdis hk

theorem ok_parts {pc : Nat} {ks : KS} (hs : ks ≠ .seg) (h : ks.ok pc = true) :
    pc ∉ Assumptions.swExp2Sites ∧ (ks.op.all fun op => instrB (sAtS[pc]) op) = true ∧
      ks.side pc = true := by
  cases ks <;> first | exact absurd rfl hs | simpa [KS.ok, Bool.and_eq_true, and_assoc] using h

theorem op_of {pc : Nat} {op : Op} (h : (some op).all (fun op => instrB (sAtS[pc]) op) = true) :
    sAtS[pc] = some ⟨none, op⟩ := instrB_eq (by simpa using h)

/-- **Every decided table entry is a class step.** -/
theorem KS.sound (hp : Pre p L m) {pc : Nat} {ks : KS} (h : ks.ok pc = true) :
    let k := ks.toKind pc; XStepOk p L g pc k.len k.nE k.nX k.oE k.oX k.W := by
  cases ks with
  | seg => exact segKind_sound h
  | c1 =>
    simp only [KS.ok, KS.side, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.2]; exact xs_C1
  | c2 =>
    simp only [KS.ok, KS.side, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.2]; exact xs_C2 hp
  | c3 =>
    simp only [KS.ok, KS.side, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.2]; exact xs_C3 hp
  | param i d k =>
    simp only [KS.ok, KS.side, KS.op, Option.all_none, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨hsw, ⟨⟨hld, hb⟩, hi⟩, hk⟩ := h
    cases hs : sAtS[pc] with
    | none => rw [hs] at hld; cases hld
    | some ins =>
      rw [hs] at hld hb
      simp only [Option.any_some] at hld
      simp only [Option.bind_some, beq_iff_eq] at hb
      have hi' : i ∈ [12, 14, 17, 19, 22] := by simpa using hi
      refine xs_param hp hs hsw hld (by rw [hb, pnameS_eq hi']) hi' ?_
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
      exact or_assoc.mp hk
  | packFZ d a b fa fb =>
    simp only [KS.ok, KS.side, KS.op, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
    refine xs_packFZ (op_of h.2) h.1 ?_ ?_
    · intro t he hx
      cases fa
      · exact xs_zf hx (by simp [KS.toKind, KS.toKindW, fzX])
      · exact zf_of_mixed (p := p) (.inl (he a _ (by simp [KS.toKind, KS.toKindW, fzE])))
    · intro t he hx
      cases fb
      · exact xs_zf hx (by simp [KS.toKind, KS.toKindW, fzX])
      · refine zf_of_mixed (p := p) (.inl (he b _ ?_))
        cases fa
        · simp [KS.toKind, KS.toKindW, fzE]
        · simp only [KS.toKind, KS.toKindW, fzE, ↓reduceIte, List.cons_append, List.nil_append,
            List.lookup_cons, List.lookup_nil]
          split <;> simp
  | ex2NI fz d a =>
    obtain ⟨hsw, hop, -⟩ := ok_parts (by nofun) h
    exact xs_ex2NI (op_of hop) hsw
  | negK d a =>
    obtain ⟨hsw, hop, -⟩ := ok_parts (by nofun) h
    exact xs_negK hp (op_of hop) hsw
  | mulKNI d a b =>
    obtain ⟨hsw, hop, -⟩ := ok_parts (by nofun) h
    exact xs_mulKNI hp (op_of hop) hsw
  | fma2KNI i d a b c =>
    obtain ⟨hsw, hop, hsd⟩ := ok_parts (by nofun) h
    simp only [KS.side, Bool.or_eq_true, beq_iff_eq] at hsd
    exact xs_fma2KNI hp hsd (op_of hop) hsw
  | unpackNI lo hi a =>
    obtain ⟨hsw, hop, hsd⟩ := ok_parts (by nofun) h
    simp only [KS.side, bne_iff_ne] at hsd
    exact xs_unpackNI (op_of hop) hsw hsd
  | packNI d a b =>
    obtain ⟨hsw, hop, hsd⟩ := ok_parts (by nofun) h
    simp only [KS.side, bne_iff_ne] at hsd
    exact xs_packNI (op_of hop) hsw hsd
  | widen d a =>
    obtain ⟨hsw, hop, hsd⟩ := ok_parts (by nofun) h
    exact xs_widen (op_of hop) hsw hsd
  | cvtP d a b =>
    obtain ⟨hsw, hop, hsd⟩ := ok_parts (by nofun) h
    simp only [KS.side, Bool.and_eq_true, bne_iff_ne] at hsd
    exact xs_cvtP (op_of hop) hsw (by simpa using hsd.1) hsd.2
  | fma2K i d a b c =>
    obtain ⟨hsw, hop, hsd⟩ := ok_parts (by nofun) h
    simp only [KS.side, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hsd
    exact xs_fma2K hp hsd.1 (op_of hop) hsw hsd.2
  | packBf d a b =>
    obtain ⟨hsw, hop, hsd⟩ := ok_parts (by nofun) h
    simp only [KS.side, bne_iff_ne] at hsd
    exact xs_packBf (op_of hop) hsw hsd
  | bldUnpack lo hi a =>
    obtain ⟨hsw, hop, hsd⟩ := ok_parts (by nofun) h
    simp only [KS.side, bne_iff_ne] at hsd
    exact xs_bldUnpack (op_of hop) hsw hsd
  | subNIZF d a b =>
    obtain ⟨hsw, hop, -⟩ := ok_parts (by nofun) h
    exact xs_subNIZF (op_of hop) hsw
  | mulZF d a b =>
    obtain ⟨hsw, hop, -⟩ := ok_parts (by nofun) h
    exact xs_mulZF (op_of hop) hsw
  | mulF1 d a b =>
    obtain ⟨hsw, hop, -⟩ := ok_parts (by nofun) h
    exact xs_mulF1 (op_of hop) hsw
  | movZ d =>
    obtain ⟨hsw, hop, -⟩ := ok_parts (by nofun) h
    exact xs_movZ (op_of hop) hsw
  | add2FZ d a b =>
    obtain ⟨hsw, hop, -⟩ := ok_parts (by nofun) h
    exact xs_add2FZ (op_of hop) hsw
  | packFN d a b =>
    obtain ⟨hsw, hop, hsd⟩ := ok_parts (by nofun) h
    simp only [KS.side, bne_iff_ne] at hsd
    exact xs_packFN (op_of hop) hsw hsd
  | unpackFN lo a =>
    obtain ⟨hsw, hop, -⟩ := ok_parts (by nofun) h
    exact xs_unpackFN (op_of hop) hsw
  | packK i d a =>
    obtain ⟨hsw, hop, hsd⟩ := ok_parts (by nofun) h
    simp only [KS.side, Bool.or_eq_true, beq_iff_eq] at hsd
    exact xs_packK hsd (op_of hop) hsw

/-- **A decided table gives class steps.** -/
theorem kt_sound (hp : Pre p L m) {tab : List (Nat × KS)}
    (hok : tab.all (fun e => e.2.ok e.1) = true) :
    ∀ pc k, (tab.lookup pc).map (KS.toKind pc) = some k →
      XStepOk p L g pc k.len k.nE k.nX k.oE k.oX k.W := by
  intro pc k hk
  cases hl : tab.lookup pc with
  | none => rw [hl] at hk; cases hk
  | some ks =>
    rw [hl] at hk
    cases hk
    exact KS.sound hp (by simpa using List.all_eq_true.mp hok _ (lookup_mem' hl))

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== Land =====
/-! # Landing combinators over the decided table -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps


/-- The class step of a table. -/
@[expose] noncomputable def ktOf (tab : List (Nat × KS)) (pc : Nat) : Option Kind :=
  (tab.lookup pc).map (KS.toKind pc)

/-- Forgetting the facts of the registers `D`. -/
@[expose] def dropS (D : List Nat) (st : SX) : SX :=
  (st.1.filter fun x => !D.contains x.1, st.2.filter fun x => !D.contains x.1)

/-- The drops of a table at the checkpoints (`pc % 8 = 0`). -/
@[expose] def dpOf (tab : List (Nat × List Nat)) (pc : Nat) : List Nat :=
  if pc % 8 = 0 then (tab.lookup pc).getD [] else []

/-- **The stretch checker with drops.** -/
@[expose] def chkToD (kt : Nat → Option Kind) (dp : Nat → List Nat) (hi : Nat) :
    Nat → Nat → SX → Option SX
  | 0, pc, st => if pc = hi then some st else none
  | f + 1, pc, st0 =>
    if pc = hi then some st0 else
    let st := dropS (dp pc) st0
    match kt pc with
    | some k =>
      if envEntails st.1 k.nE && xEntails st.2 k.nX && decide (0 < k.len) &&
          decide (pc + k.len ≤ hi) then
        chkToD kt dp hi f (pc + k.len) (k.post st)
      else none
    | none => (coreStep pc st).bind fun st' => chkToD kt dp hi f (pc + 1) st'

/-- The state after a checked stretch. -/
@[expose] noncomputable def runOut (tab : List (Nat × KS)) (dt : List (Nat × List Nat))
    (lo hi : Nat) (st : SX) : SX :=
  (chkToD (ktOf tab) (dpOf dt) hi (hi - lo) lo st).getD ([], [])


theorem lookup_filterKey (P : Nat → Bool) (r : Nat) :
    ∀ l : List (Nat × VTag), (l.filter fun x => P x.1).lookup r = if P r then l.lookup r else none
  | [] => by simp
  | (a, b) :: l => by
    have ih := lookup_filterKey P r l
    by_cases hra : r = a
    · subst hra
      cases hp : P r <;> simp [List.filter, hp, List.lookup, ih]
    · cases hp : P a <;> simp [List.filter, hp, List.lookup, beq_false_of_ne hra, ih]

theorem envTyped_drop {D : List Nat} {st : SX} {u : TState} (h : EnvTyped st.1 u) :
    EnvTyped (dropS D st).1 u := by
  intro r tg hl
  simp only [dropS] at hl
  rw [lookup_filterKey (fun x => !D.contains x)] at hl
  split at hl
  · exact h r tg hl
  · cases hl

theorem xTyped_drop {p : Params} {D : List Nat} {st : SX} {u : TState} (h : XTyped p st.2 u) :
    XTyped p (dropS D st).2 u := fun r c hm => h r c (List.mem_filter.mp hm).1

theorem Reach.drop {p : Params} {L : Launch} {g : Nat} {pc hi : Nat} {D : List Nat}
    {st st' : SX} (h : Reach p L g pc hi (dropS D st) st') : Reach p L g pc hi st st' :=
  fun u hpc hf hsub hac he hx => h u hpc hf hsub hac (envTyped_drop he) (xTyped_drop hx)

theorem chkToD_sound {p : Params} {L : Launch} {g : Nat} {kt : Nat → Option Kind}
    {dp : Nat → List Nat}
    (hK : ∀ pc k, kt pc = some k → XStepOk p L g pc k.len k.nE k.nX k.oE k.oX k.W)
    {hi : Nat} : ∀ (f pc : Nat) {st st' : SX}, chkToD kt dp hi f pc st = some st' →
      Reach p L g pc hi st st'
  | 0, pc, st, st', h => by
    unfold chkToD at h
    split at h
    · rename_i he; cases h; subst he
      intro u hpc hf hsub hac ht hx
      exact ⟨u, .refl, hpc, hf, hsub, hac, ht, hx⟩
    · cases h
  | f + 1, pc, st, st', h => by
    unfold chkToD at h
    split at h
    · rename_i he; cases h; subst he
      intro u hpc hf hsub hac ht hx
      exact ⟨u, .refl, hpc, hf, hsub, hac, ht, hx⟩
    · refine Reach.drop (D := dp pc) ?_
      dsimp only at h
      split at h
      · rename_i k hk
        split at h
        · rename_i hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          exact (kind_reach (hK pc k hk) hok.1.1.1 hok.1.1.2).trans (chkToD_sound hK f _ h)
        · cases h
      · cases hc : coreStep pc (dropS (dp pc) st) with
        | none => rw [hc] at h; cases h
        | some s1 =>
          rw [hc] at h
          exact (coreStep_sound hc).trans (chkToD_sound hK f _ h)

noncomputable section

variable {p : Params} {L : Launch} {g : Nat} {m : Mem0}
variable {qt : Nat → List (Nat × VTag)} {xt : Nat → List (Nat × XC)}

/-- **A checked stretch over a decided table, then a landing.** -/
theorem LandX.runT (hp : Pre p L m) {tab : List (Nat × KS)}
    (hok : tab.all (fun e => e.2.ok e.1) = true) (dt : List (Nat × List Nat)) {lo hi : Nat}
    {st : SX} (h : (chkToD (ktOf tab) (dpOf dt) hi (hi - lo) lo st).isSome = true) {u : TState}
    (hpc : u.pc = lo) (hf : u.fault = none) (hsub : u.sub = 0) (hac : u.acc = [])
    (ht : EnvTyped st.1 u) (hX : XTyped p st.2 u)
    (k : ∀ t1, t1.pc = hi → t1.fault = none → t1.sub = 0 → t1.acc = [] →
      EnvTyped (runOut tab dt lo hi st).1 t1 → XTyped p (runOut tab dt lo hi st).2 t1 →
      LandX p L g qt xt t1) : LandX p L g qt xt u := by
  obtain ⟨st', hst⟩ := Option.isSome_iff_exists.mp h
  have ho : runOut tab dt lo hi st = st' := by simp [runOut, hst]
  rw [ho] at k
  obtain ⟨u', hr, h1, h2, h3, h4, h5, h6⟩ :=
    chkToD_sound (kt_sound (L := L) (g := g) hp hok) _ lo hst u hpc hf hsub hac ht hX
  exact LandX.of_rtg hr (k u' h1 h2 h3 h4 h5 h6)

theorem envTyped_regs' {env : List (Nat × VTag)} {t t' : TState} (hr : t'.regs = t.regs)
    (h : EnvTyped env t) : EnvTyped env t' := by
  intro r tg hl; rw [hr]; exact h r tg hl

theorem xTyped_regs {xs : List (Nat × XC)} {t t' : TState} (hr : t'.regs = t.regs)
    (h : XTyped p xs t) : XTyped p xs t' := by
  intro r c hm; rw [hr]; exact h r c hm

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== SLdata =====
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

section
set_option maxRecDepth 200000

/-- The registered class steps of the softmax code, bucketed by `pc / 64`. -/
@[expose] def ktB : List (Nat × List (Nat × KS)) := [
  (48, [
    (3129, .param 17 7140 none)]),
  (50, [
    (3229, .param 22 7157 none), (3230, .param 19 7150 none)]),
  (54, [
    (3502, .bldUnpack 787 786 3014), (3503, .bldUnpack 789 788 3013),
    (3504, .bldUnpack 791 790 3012), (3505, .bldUnpack 793 792 3011),
    (3507, .bldUnpack 795 794 3018), (3508, .bldUnpack 797 796 3017),
    (3509, .bldUnpack 799 798 3016), (3510, .bldUnpack 801 800 3015),
    (3512, .bldUnpack 803 802 3022), (3513, .bldUnpack 805 804 3021),
    (3514, .bldUnpack 807 806 3020), (3515, .bldUnpack 809 808 3019),
    (3517, .bldUnpack 811 810 3026), (3518, .bldUnpack 813 812 3025),
    (3519, .bldUnpack 815 814 3024)]),
  (55, [
    (3520, .bldUnpack 817 816 3023), (3522, .bldUnpack 819 818 3030),
    (3523, .bldUnpack 821 820 3029), (3524, .bldUnpack 823 822 3028),
    (3525, .bldUnpack 825 824 3027), (3527, .bldUnpack 827 826 3034),
    (3528, .bldUnpack 829 828 3033), (3529, .bldUnpack 831 830 3032),
    (3530, .bldUnpack 833 832 3031), (3532, .bldUnpack 835 834 3038),
    (3533, .bldUnpack 837 836 3037), (3534, .bldUnpack 839 838 3036),
    (3535, .bldUnpack 841 840 3035), (3537, .bldUnpack 843 842 3042),
    (3538, .bldUnpack 845 844 3041), (3539, .bldUnpack 847 846 3040),
    (3540, .bldUnpack 849 848 3039), (3542, .bldUnpack 851 850 3046),
    (3543, .bldUnpack 853 852 3045), (3544, .bldUnpack 855 854 3044),
    (3545, .bldUnpack 857 856 3043), (3547, .bldUnpack 859 858 3050),
    (3548, .bldUnpack 861 860 3049), (3549, .bldUnpack 863 862 3048),
    (3550, .bldUnpack 865 864 3047), (3552, .bldUnpack 867 866 3054),
    (3553, .bldUnpack 869 868 3053), (3554, .bldUnpack 871 870 3052),
    (3555, .bldUnpack 873 872 3051), (3557, .bldUnpack 875 874 3058),
    (3558, .bldUnpack 877 876 3057), (3559, .bldUnpack 879 878 3056),
    (3560, .bldUnpack 881 880 3055), (3562, .bldUnpack 883 882 3062),
    (3563, .bldUnpack 885 884 3061), (3564, .bldUnpack 887 886 3060),
    (3565, .bldUnpack 889 888 3059), (3567, .bldUnpack 891 890 3066),
    (3568, .bldUnpack 893 892 3065), (3569, .bldUnpack 895 894 3064),
    (3570, .bldUnpack 897 896 3063), (3572, .bldUnpack 899 898 3070),
    (3573, .bldUnpack 901 900 3069), (3574, .bldUnpack 903 902 3068),
    (3575, .bldUnpack 905 904 3067), (3577, .bldUnpack 907 906 3074),
    (3578, .bldUnpack 909 908 3073), (3579, .bldUnpack 911 910 3072),
    (3580, .bldUnpack 913 912 3071)]),
  (56, [
    (3591, .param 14 7135 (some 2)), (3592, .param 12 7132 (some 0)), (3593, .widen 3088 793),
    (3594, .widen 3089 792), (3595, .packNI 7895 3088 3089), (3596, .packK 2 7896 7135),
    (3597, .fma2KNI 3 7897 7895 7896 7303), (3598, .widen 3090 791), (3599, .widen 3091 790),
    (3600, .packNI 7898 3090 3091), (3601, .fma2KNI 3 7899 7898 7896 7304),
    (3602, .widen 3092 789), (3603, .widen 3093 788), (3604, .packNI 7900 3092 3093),
    (3605, .fma2KNI 3 7901 7900 7896 7305), (3606, .widen 3094 787), (3607, .widen 3095 786),
    (3608, .packNI 7902 3094 3095), (3609, .fma2KNI 3 7903 7902 7896 7306),
    (3610, .widen 3096 801), (3611, .widen 3097 800), (3612, .packNI 7904 3096 3097),
    (3613, .fma2KNI 3 7905 7904 7896 7307), (3614, .widen 3098 799), (3615, .widen 3099 798),
    (3616, .packNI 7906 3098 3099), (3617, .fma2KNI 3 7907 7906 7896 7308),
    (3618, .widen 3100 797), (3619, .widen 3101 796), (3620, .packNI 7908 3100 3101),
    (3621, .fma2KNI 3 7909 7908 7896 7309), (3622, .widen 3102 795), (3623, .widen 3103 794),
    (3624, .packNI 7910 3102 3103), (3625, .fma2KNI 3 7911 7910 7896 7310),
    (3626, .widen 3104 809), (3627, .widen 3105 808), (3628, .packNI 7912 3104 3105),
    (3629, .fma2KNI 3 7913 7912 7896 7311), (3630, .widen 3106 807), (3631, .widen 3107 806),
    (3632, .packNI 7914 3106 3107), (3633, .fma2KNI 3 7915 7914 7896 7312),
    (3634, .widen 3108 805), (3635, .widen 3109 804), (3636, .packNI 7916 3108 3109),
    (3637, .fma2KNI 3 7917 7916 7896 7313), (3638, .widen 3110 803), (3639, .widen 3111 802),
    (3640, .packNI 7918 3110 3111), (3641, .fma2KNI 3 7919 7918 7896 7314),
    (3642, .widen 3112 817), (3643, .widen 3113 816), (3644, .packNI 7920 3112 3113),
    (3645, .fma2KNI 3 7921 7920 7896 7315), (3646, .widen 3114 815), (3647, .widen 3115 814)]),
  (57, [
    (3648, .packNI 7922 3114 3115), (3649, .fma2KNI 3 7923 7922 7896 7316),
    (3650, .widen 3116 813), (3651, .widen 3117 812), (3652, .packNI 7924 3116 3117),
    (3653, .fma2KNI 3 7925 7924 7896 7317), (3654, .widen 3118 811), (3655, .widen 3119 810),
    (3656, .packNI 7926 3118 3119), (3657, .fma2KNI 3 7927 7926 7896 7318),
    (3658, .widen 3120 825), (3659, .widen 3121 824), (3660, .packNI 7928 3120 3121),
    (3661, .fma2KNI 3 7929 7928 7896 7319), (3662, .widen 3122 823), (3663, .widen 3123 822),
    (3664, .packNI 7930 3122 3123), (3665, .fma2KNI 3 7931 7930 7896 7320),
    (3666, .widen 3124 821), (3667, .widen 3125 820), (3668, .packNI 7932 3124 3125),
    (3669, .fma2KNI 3 7933 7932 7896 7321), (3670, .widen 3126 819), (3671, .widen 3127 818),
    (3672, .packNI 7934 3126 3127), (3673, .fma2KNI 3 7935 7934 7896 7322),
    (3674, .widen 3128 833), (3675, .widen 3129 832), (3676, .packNI 7936 3128 3129),
    (3677, .fma2KNI 3 7937 7936 7896 7323), (3678, .widen 3130 831), (3679, .widen 3131 830),
    (3680, .packNI 7938 3130 3131), (3681, .fma2KNI 3 7939 7938 7896 7324),
    (3682, .widen 3132 829), (3683, .widen 3133 828), (3684, .packNI 7940 3132 3133),
    (3685, .fma2KNI 3 7941 7940 7896 7325), (3686, .widen 3134 827), (3687, .widen 3135 826),
    (3688, .packNI 7942 3134 3135), (3689, .fma2KNI 3 7943 7942 7896 7326),
    (3690, .widen 3136 841), (3691, .widen 3137 840), (3692, .packNI 7944 3136 3137),
    (3693, .fma2KNI 3 7945 7944 7896 7327), (3694, .widen 3138 839), (3695, .widen 3139 838),
    (3696, .packNI 7946 3138 3139), (3697, .fma2KNI 3 7947 7946 7896 7328),
    (3698, .widen 3140 837), (3699, .widen 3141 836), (3700, .packNI 7948 3140 3141),
    (3701, .fma2KNI 3 7949 7948 7896 7329), (3702, .widen 3142 835), (3703, .widen 3143 834),
    (3704, .packNI 7950 3142 3143), (3705, .fma2KNI 3 7951 7950 7896 7330),
    (3706, .widen 3144 849), (3707, .widen 3145 848), (3708, .packNI 7952 3144 3145),
    (3709, .fma2KNI 3 7953 7952 7896 7331), (3710, .widen 3146 847), (3711, .widen 3147 846)]),
  (58, [
    (3712, .packNI 7954 3146 3147), (3713, .fma2KNI 3 7955 7954 7896 7332),
    (3714, .widen 3148 845), (3715, .widen 3149 844), (3716, .packNI 7956 3148 3149),
    (3717, .fma2KNI 3 7957 7956 7896 7333), (3718, .widen 3150 843), (3719, .widen 3151 842),
    (3720, .packNI 7958 3150 3151), (3721, .fma2KNI 3 7959 7958 7896 7334),
    (3722, .widen 3152 857), (3723, .widen 3153 856), (3724, .packNI 7960 3152 3153),
    (3725, .fma2KNI 3 7961 7960 7896 7335), (3726, .widen 3154 855), (3727, .widen 3155 854),
    (3728, .packNI 7962 3154 3155), (3729, .fma2KNI 3 7963 7962 7896 7336),
    (3730, .widen 3156 853), (3731, .widen 3157 852), (3732, .packNI 7964 3156 3157),
    (3733, .fma2KNI 3 7965 7964 7896 7337), (3734, .widen 3158 851), (3735, .widen 3159 850),
    (3736, .packNI 7966 3158 3159), (3737, .fma2KNI 3 7967 7966 7896 7338),
    (3738, .widen 3160 865), (3739, .widen 3161 864), (3740, .packNI 7968 3160 3161),
    (3741, .fma2KNI 3 7969 7968 7896 7339), (3742, .widen 3162 863), (3743, .widen 3163 862),
    (3744, .packNI 7970 3162 3163), (3745, .fma2KNI 3 7971 7970 7896 7340),
    (3746, .widen 3164 861), (3747, .widen 3165 860), (3748, .packNI 7972 3164 3165),
    (3749, .fma2KNI 3 7973 7972 7896 7341), (3750, .widen 3166 859), (3751, .widen 3167 858),
    (3752, .packNI 7974 3166 3167), (3753, .fma2KNI 3 7975 7974 7896 7342),
    (3754, .widen 3168 873), (3755, .widen 3169 872), (3756, .packNI 7976 3168 3169),
    (3757, .fma2KNI 3 7977 7976 7896 7343), (3758, .widen 3170 871), (3759, .widen 3171 870),
    (3760, .packNI 7978 3170 3171), (3761, .fma2KNI 3 7979 7978 7896 7344),
    (3762, .widen 3172 869), (3763, .widen 3173 868), (3764, .packNI 7980 3172 3173),
    (3765, .fma2KNI 3 7981 7980 7896 7345), (3766, .widen 3174 867), (3767, .widen 3175 866),
    (3768, .packNI 7982 3174 3175), (3769, .fma2KNI 3 7983 7982 7896 7346),
    (3770, .widen 3176 881), (3771, .widen 3177 880), (3772, .packNI 7984 3176 3177),
    (3773, .fma2KNI 3 7985 7984 7896 7347), (3774, .widen 3178 879), (3775, .widen 3179 878)]),
  (59, [
    (3776, .packNI 7986 3178 3179), (3777, .fma2KNI 3 7987 7986 7896 7348),
    (3778, .widen 3180 877), (3779, .widen 3181 876), (3780, .packNI 7988 3180 3181),
    (3781, .fma2KNI 3 7989 7988 7896 7349), (3782, .widen 3182 875), (3783, .widen 3183 874),
    (3784, .packNI 7990 3182 3183), (3785, .fma2KNI 3 7991 7990 7896 7350),
    (3786, .widen 3184 889), (3787, .widen 3185 888), (3788, .packNI 7992 3184 3185),
    (3789, .fma2KNI 3 7993 7992 7896 7351), (3790, .widen 3186 887), (3791, .widen 3187 886),
    (3792, .packNI 7994 3186 3187), (3793, .fma2KNI 3 7995 7994 7896 7352),
    (3794, .widen 3188 885), (3795, .widen 3189 884), (3796, .packNI 7996 3188 3189),
    (3797, .fma2KNI 3 7997 7996 7896 7353), (3798, .widen 3190 883), (3799, .widen 3191 882),
    (3800, .packNI 7998 3190 3191), (3801, .fma2KNI 3 7999 7998 7896 7354),
    (3802, .widen 3192 897), (3803, .widen 3193 896), (3804, .packNI 8000 3192 3193),
    (3805, .fma2KNI 3 8001 8000 7896 7355), (3806, .widen 3194 895), (3807, .widen 3195 894),
    (3808, .packNI 8002 3194 3195), (3809, .fma2KNI 3 8003 8002 7896 7356),
    (3810, .widen 3196 893), (3811, .widen 3197 892), (3812, .packNI 8004 3196 3197),
    (3813, .fma2KNI 3 8005 8004 7896 7357), (3814, .widen 3198 891), (3815, .widen 3199 890),
    (3816, .packNI 8006 3198 3199), (3817, .fma2KNI 3 8007 8006 7896 7358),
    (3818, .widen 3200 905), (3819, .widen 3201 904), (3820, .packNI 8008 3200 3201),
    (3821, .fma2KNI 3 8009 8008 7896 7359), (3822, .widen 3202 903), (3823, .widen 3203 902),
    (3824, .packNI 8010 3202 3203), (3825, .fma2KNI 3 8011 8010 7896 7360),
    (3826, .widen 3204 901), (3827, .widen 3205 900), (3828, .packNI 8012 3204 3205),
    (3829, .fma2KNI 3 8013 8012 7896 7361), (3830, .widen 3206 899), (3831, .widen 3207 898),
    (3832, .packNI 8014 3206 3207), (3833, .fma2KNI 3 8015 8014 7896 7362),
    (3834, .widen 3208 913), (3835, .widen 3209 912), (3836, .packNI 8016 3208 3209),
    (3837, .fma2KNI 3 8017 8016 7896 7363), (3838, .widen 3210 911), (3839, .widen 3211 910)]),
  (60, [
    (3840, .packNI 8018 3210 3211), (3841, .fma2KNI 3 8019 8018 7896 7364),
    (3842, .widen 3212 909), (3843, .widen 3213 908), (3844, .packNI 8020 3212 3213),
    (3845, .fma2KNI 3 8021 8020 7896 7365), (3846, .widen 3214 907), (3847, .widen 3215 906),
    (3848, .packNI 8022 3214 3215), (3849, .fma2KNI 3 8023 8022 7896 7366),
    (3878, .unpackNI 3238 3239 7897), (3885, .unpackNI 3244 3245 7899),
    (3892, .unpackNI 3250 3251 7901), (3899, .unpackNI 3256 3257 7903)]),
  (61, [
    (3906, .unpackNI 3262 3263 7905), (3913, .unpackNI 3268 3269 7907),
    (3920, .unpackNI 3274 3275 7909), (3927, .unpackNI 3280 3281 7911),
    (3934, .unpackNI 3286 3287 7913), (3941, .unpackNI 3292 3293 7915),
    (3948, .unpackNI 3298 3299 7917), (3955, .unpackNI 3304 3305 7919),
    (3962, .unpackNI 3310 3311 7921)]),
  (62, [
    (3969, .unpackNI 3316 3317 7923), (3976, .unpackNI 3322 3323 7925),
    (3983, .unpackNI 3328 3329 7927), (3992, .unpackNI 3334 3335 7929),
    (3999, .unpackNI 3340 3341 7931), (4006, .unpackNI 3346 3347 7933),
    (4013, .unpackNI 3352 3353 7935), (4020, .unpackNI 3358 3359 7937),
    (4027, .unpackNI 3364 3365 7939)]),
  (63, [
    (4034, .unpackNI 3370 3371 7941), (4041, .unpackNI 3376 3377 7943),
    (4048, .unpackNI 3382 3383 7945), (4055, .unpackNI 3388 3389 7947),
    (4062, .unpackNI 3394 3395 7949), (4069, .unpackNI 3400 3401 7951),
    (4076, .unpackNI 3406 3407 7953), (4083, .unpackNI 3412 3413 7955),
    (4090, .unpackNI 3418 3419 7957)]),
  (64, [
    (4097, .unpackNI 3424 3425 7959), (4106, .unpackNI 3430 3431 7961),
    (4113, .unpackNI 3436 3437 7963), (4120, .unpackNI 3442 3443 7965),
    (4127, .unpackNI 3448 3449 7967), (4134, .unpackNI 3454 3455 7969),
    (4141, .unpackNI 3460 3461 7971), (4148, .unpackNI 3466 3467 7973),
    (4155, .unpackNI 3472 3473 7975)]),
  (65, [
    (4162, .unpackNI 3478 3479 7977), (4169, .unpackNI 3484 3485 7979),
    (4176, .unpackNI 3490 3491 7981), (4183, .unpackNI 3496 3497 7983),
    (4190, .unpackNI 3502 3503 7985), (4197, .unpackNI 3508 3509 7987),
    (4204, .unpackNI 3514 3515 7989), (4211, .unpackNI 3520 3521 7991),
    (4220, .unpackNI 3526 3527 7993)]),
  (66, [
    (4227, .unpackNI 3532 3533 7995), (4234, .unpackNI 3538 3539 7997),
    (4241, .unpackNI 3544 3545 7999), (4248, .unpackNI 3550 3551 8001),
    (4255, .unpackNI 3556 3557 8003), (4262, .unpackNI 3562 3563 8005),
    (4269, .unpackNI 3568 3569 8007), (4276, .unpackNI 3574 3575 8009),
    (4283, .unpackNI 3580 3581 8011)]),
  (67, [
    (4290, .unpackNI 3586 3587 8013), (4297, .unpackNI 3592 3593 8015),
    (4304, .unpackNI 3598 3599 8017), (4311, .unpackNI 3604 3605 8019),
    (4318, .unpackNI 3610 3611 8021), (4325, .unpackNI 3616 3617 8023)]),
  (68, [
    (4395, .c1), (4398, .negK 1230 7132), (4399, .mulZF 3686 3685 1230),
    (4401, .packNI 8025 3240 3242), (4402, .packK 0 8026 7132),
    (4403, .fma2KNI 1 8027 8025 8026 8024), (4404, .unpackNI 3687 3688 8027),
    (4405, .packNI 8028 3246 3248), (4406, .fma2KNI 1 8029 8028 8026 8024),
    (4407, .unpackNI 3689 3690 8029), (4408, .packNI 8030 3252 3254),
    (4409, .fma2KNI 1 8031 8030 8026 8024), (4410, .unpackNI 3691 3692 8031),
    (4411, .packNI 8032 3258 3260), (4412, .fma2KNI 1 8033 8032 8026 8024),
    (4413, .unpackNI 3693 3694 8033), (4414, .packNI 8034 3264 3266),
    (4415, .fma2KNI 1 8035 8034 8026 8024)]),
  (69, [
    (4416, .unpackNI 3695 3696 8035), (4417, .packNI 8036 3270 3272),
    (4418, .fma2KNI 1 8037 8036 8026 8024), (4419, .unpackNI 3697 3698 8037),
    (4420, .packNI 8038 3276 3278), (4421, .fma2KNI 1 8039 8038 8026 8024),
    (4422, .unpackNI 3699 3700 8039), (4423, .packNI 8040 3282 3284),
    (4424, .fma2KNI 1 8041 8040 8026 8024), (4425, .unpackNI 3701 3702 8041),
    (4426, .packNI 8042 3288 3290), (4427, .fma2KNI 1 8043 8042 8026 8024),
    (4428, .unpackNI 3703 3704 8043), (4429, .packNI 8044 3294 3296),
    (4430, .fma2KNI 1 8045 8044 8026 8024), (4431, .unpackNI 3705 3706 8045),
    (4432, .packNI 8046 3300 3302), (4433, .fma2KNI 1 8047 8046 8026 8024),
    (4434, .unpackNI 3707 3708 8047), (4435, .packNI 8048 3306 3308),
    (4436, .fma2KNI 1 8049 8048 8026 8024), (4437, .unpackNI 3709 3710 8049),
    (4438, .packNI 8050 3312 3314), (4439, .fma2KNI 1 8051 8050 8026 8024),
    (4440, .unpackNI 3711 3712 8051), (4441, .packNI 8052 3318 3320),
    (4442, .fma2KNI 1 8053 8052 8026 8024), (4443, .unpackNI 3713 3714 8053),
    (4444, .packNI 8054 3324 3326), (4445, .fma2KNI 1 8055 8054 8026 8024),
    (4446, .unpackNI 3715 3716 8055), (4447, .packNI 8056 3330 3331),
    (4448, .fma2KNI 1 8057 8056 8026 8024), (4449, .unpackNI 3717 3718 8057),
    (4450, .packNI 8058 3336 3338), (4451, .fma2KNI 1 8059 8058 8026 8024),
    (4452, .unpackNI 3719 3720 8059), (4453, .packNI 8060 3342 3344),
    (4454, .fma2KNI 1 8061 8060 8026 8024), (4455, .unpackNI 3721 3722 8061),
    (4456, .packNI 8062 3348 3350), (4457, .fma2KNI 1 8063 8062 8026 8024),
    (4458, .unpackNI 3723 3724 8063), (4459, .packNI 8064 3354 3356),
    (4460, .fma2KNI 1 8065 8064 8026 8024), (4461, .unpackNI 3725 3726 8065),
    (4462, .packNI 8066 3360 3362), (4463, .fma2KNI 1 8067 8066 8026 8024),
    (4464, .unpackNI 3727 3728 8067), (4465, .packNI 8068 3366 3368),
    (4466, .fma2KNI 1 8069 8068 8026 8024), (4467, .unpackNI 3729 3730 8069),
    (4468, .packNI 8070 3372 3374), (4469, .fma2KNI 1 8071 8070 8026 8024),
    (4470, .unpackNI 3731 3732 8071), (4471, .packNI 8072 3378 3380),
    (4472, .fma2KNI 1 8073 8072 8026 8024), (4473, .unpackNI 3733 3734 8073),
    (4474, .packNI 8074 3384 3386), (4475, .fma2KNI 1 8075 8074 8026 8024),
    (4476, .unpackNI 3735 3736 8075), (4477, .packNI 8076 3390 3392),
    (4478, .fma2KNI 1 8077 8076 8026 8024), (4479, .unpackNI 3737 3738 8077)]),
  (70, [
    (4480, .packNI 8078 3396 3398), (4481, .fma2KNI 1 8079 8078 8026 8024),
    (4482, .unpackNI 3739 3740 8079), (4483, .packNI 8080 3402 3404),
    (4484, .fma2KNI 1 8081 8080 8026 8024), (4485, .unpackNI 3741 3742 8081),
    (4486, .packNI 8082 3408 3410), (4487, .fma2KNI 1 8083 8082 8026 8024),
    (4488, .unpackNI 3743 3744 8083), (4489, .packNI 8084 3414 3416),
    (4490, .fma2KNI 1 8085 8084 8026 8024), (4491, .unpackNI 3745 3746 8085),
    (4492, .packNI 8086 3420 3422), (4493, .fma2KNI 1 8087 8086 8026 8024),
    (4494, .unpackNI 3747 3748 8087), (4495, .packNI 8088 3426 3427),
    (4496, .fma2KNI 1 8089 8088 8026 8024), (4497, .unpackNI 3749 3750 8089),
    (4498, .packNI 8090 3432 3434), (4499, .fma2KNI 1 8091 8090 8026 8024),
    (4500, .unpackNI 3751 3752 8091), (4501, .packNI 8092 3438 3440),
    (4502, .fma2KNI 1 8093 8092 8026 8024), (4503, .unpackNI 3753 3754 8093),
    (4504, .packNI 8094 3444 3446), (4505, .fma2KNI 1 8095 8094 8026 8024),
    (4506, .unpackNI 3755 3756 8095), (4507, .packNI 8096 3450 3452),
    (4508, .fma2KNI 1 8097 8096 8026 8024), (4509, .unpackNI 3757 3758 8097),
    (4510, .packNI 8098 3456 3458), (4511, .fma2KNI 1 8099 8098 8026 8024),
    (4512, .unpackNI 3759 3760 8099), (4513, .packNI 8100 3462 3464),
    (4514, .fma2KNI 1 8101 8100 8026 8024), (4515, .unpackNI 3761 3762 8101),
    (4516, .packNI 8102 3468 3470), (4517, .fma2KNI 1 8103 8102 8026 8024),
    (4518, .unpackNI 3763 3764 8103), (4519, .packNI 8104 3474 3476),
    (4520, .fma2KNI 1 8105 8104 8026 8024), (4521, .unpackNI 3765 3766 8105),
    (4522, .packNI 8106 3480 3482), (4523, .fma2KNI 1 8107 8106 8026 8024),
    (4524, .unpackNI 3767 3768 8107), (4525, .packNI 8108 3486 3488),
    (4526, .fma2KNI 1 8109 8108 8026 8024), (4527, .unpackNI 3769 3770 8109),
    (4528, .packNI 8110 3492 3494), (4529, .fma2KNI 1 8111 8110 8026 8024),
    (4530, .unpackNI 3771 3772 8111), (4531, .packNI 8112 3498 3500),
    (4532, .fma2KNI 1 8113 8112 8026 8024), (4533, .unpackNI 3773 3774 8113),
    (4534, .packNI 8114 3504 3506), (4535, .fma2KNI 1 8115 8114 8026 8024),
    (4536, .unpackNI 3775 3776 8115), (4537, .packNI 8116 3510 3512),
    (4538, .fma2KNI 1 8117 8116 8026 8024), (4539, .unpackNI 3777 3778 8117),
    (4540, .packNI 8118 3516 3518), (4541, .fma2KNI 1 8119 8118 8026 8024),
    (4542, .unpackNI 3779 3780 8119), (4543, .packNI 8120 3522 3523)]),
  (71, [
    (4544, .fma2KNI 1 8121 8120 8026 8024), (4545, .unpackNI 3781 3782 8121),
    (4546, .packNI 8122 3528 3530), (4547, .fma2KNI 1 8123 8122 8026 8024),
    (4548, .unpackNI 3783 3784 8123), (4549, .packNI 8124 3534 3536),
    (4550, .fma2KNI 1 8125 8124 8026 8024), (4551, .unpackNI 3785 3786 8125),
    (4552, .packNI 8126 3540 3542), (4553, .fma2KNI 1 8127 8126 8026 8024),
    (4554, .unpackNI 3787 3788 8127), (4555, .packNI 8128 3546 3548),
    (4556, .fma2KNI 1 8129 8128 8026 8024), (4557, .unpackNI 3789 3790 8129),
    (4558, .packNI 8130 3552 3554), (4559, .fma2KNI 1 8131 8130 8026 8024),
    (4560, .unpackNI 3791 3792 8131), (4561, .packNI 8132 3558 3560),
    (4562, .fma2KNI 1 8133 8132 8026 8024), (4563, .unpackNI 3793 3794 8133),
    (4564, .packNI 8134 3564 3566), (4565, .fma2KNI 1 8135 8134 8026 8024),
    (4566, .unpackNI 3795 3796 8135), (4567, .packNI 8136 3570 3572),
    (4568, .fma2KNI 1 8137 8136 8026 8024), (4569, .unpackNI 3797 3798 8137),
    (4570, .packNI 8138 3576 3578), (4571, .fma2KNI 1 8139 8138 8026 8024),
    (4572, .unpackNI 3799 3800 8139), (4573, .packNI 8140 3582 3584),
    (4574, .fma2KNI 1 8141 8140 8026 8024), (4575, .unpackNI 3801 3802 8141),
    (4576, .packNI 8142 3588 3590), (4577, .fma2KNI 1 8143 8142 8026 8024),
    (4578, .unpackNI 3803 3804 8143), (4579, .packNI 8144 3594 3596),
    (4580, .fma2KNI 1 8145 8144 8026 8024), (4581, .unpackNI 3805 3806 8145),
    (4582, .packNI 8146 3600 3602), (4583, .fma2KNI 1 8147 8146 8026 8024),
    (4584, .unpackNI 3807 3808 8147), (4585, .packNI 8148 3606 3608),
    (4586, .fma2KNI 1 8149 8148 8026 8024), (4587, .unpackNI 3809 3810 8149),
    (4588, .packNI 8150 3612 3614), (4589, .fma2KNI 1 8151 8150 8026 8024),
    (4590, .unpackNI 3811 3812 8151), (4591, .packNI 8152 3618 3619),
    (4592, .fma2KNI 1 8153 8152 8026 8024), (4593, .unpackNI 3813 3814 8153),
    (4594, .ex2NI true 1231 3687), (4595, .ex2NI true 1232 3688), (4596, .ex2NI true 1233 3689),
    (4597, .ex2NI true 1234 3690), (4598, .ex2NI true 1235 3691), (4599, .ex2NI true 1236 3692),
    (4600, .ex2NI true 1237 3693), (4601, .ex2NI true 1238 3694), (4602, .ex2NI true 1239 3695),
    (4603, .ex2NI true 1240 3696), (4604, .ex2NI true 1241 3697), (4605, .ex2NI true 1242 3698),
    (4606, .ex2NI true 1243 3699), (4607, .ex2NI true 1244 3700)]),
  (72, [
    (4608, .ex2NI true 1245 3701), (4609, .ex2NI true 1246 3702), (4610, .ex2NI true 1247 3703),
    (4611, .ex2NI true 1248 3704), (4612, .ex2NI true 1249 3705), (4613, .ex2NI true 1250 3706),
    (4614, .ex2NI true 1251 3707), (4615, .ex2NI true 1252 3708), (4616, .ex2NI true 1253 3709),
    (4617, .ex2NI true 1254 3710), (4618, .ex2NI true 1255 3711), (4619, .ex2NI true 1256 3712),
    (4620, .ex2NI true 1257 3713), (4621, .ex2NI true 1258 3714), (4622, .ex2NI true 1259 3715),
    (4623, .ex2NI true 1260 3716), (4624, .ex2NI true 1261 3717), (4625, .ex2NI true 1262 3718),
    (4626, .cvtP 3815 1234 1233), (4627, .cvtP 3816 1232 1231), (4628, .packBf 8154 3816 3815),
    (4629, .cvtP 3817 1238 1237), (4630, .cvtP 3818 1236 1235), (4631, .packBf 8155 3818 3817),
    (4632, .cvtP 3819 1242 1241), (4633, .cvtP 3820 1240 1239), (4634, .packBf 8156 3820 3819),
    (4635, .cvtP 3821 1246 1245), (4636, .cvtP 3822 1244 1243), (4637, .packBf 8157 3822 3821),
    (4638, .cvtP 3823 1250 1249), (4639, .cvtP 3824 1248 1247), (4640, .packBf 8158 3824 3823),
    (4641, .cvtP 3825 1254 1253), (4642, .cvtP 3826 1252 1251), (4643, .packBf 8159 3826 3825),
    (4644, .cvtP 3827 1258 1257), (4645, .cvtP 3828 1256 1255), (4646, .packBf 8160 3828 3827),
    (4647, .cvtP 3829 1262 1261), (4648, .cvtP 3830 1260 1259), (4649, .packBf 8161 3830 3829),
    (4650, .ex2NI true 1263 3719), (4651, .ex2NI true 1264 3720), (4652, .ex2NI true 1265 3721),
    (4653, .ex2NI true 1266 3722), (4654, .ex2NI true 1267 3723), (4655, .ex2NI true 1268 3724),
    (4656, .ex2NI true 1269 3725), (4657, .ex2NI true 1270 3726), (4658, .ex2NI true 1271 3727),
    (4659, .ex2NI true 1272 3728), (4660, .ex2NI true 1273 3729), (4661, .ex2NI true 1274 3730),
    (4662, .ex2NI true 1275 3731), (4663, .ex2NI true 1276 3732), (4664, .ex2NI true 1277 3733),
    (4665, .ex2NI true 1278 3734), (4666, .ex2NI true 1279 3735), (4667, .ex2NI true 1280 3736),
    (4668, .ex2NI true 1281 3737), (4669, .ex2NI true 1282 3738), (4670, .ex2NI true 1283 3739),
    (4671, .ex2NI true 1284 3740)]),
  (73, [
    (4672, .ex2NI true 1285 3741), (4673, .ex2NI true 1286 3742), (4674, .ex2NI true 1287 3743),
    (4675, .ex2NI true 1288 3744), (4676, .ex2NI true 1289 3745), (4677, .ex2NI true 1290 3746),
    (4678, .ex2NI true 1291 3747), (4679, .ex2NI true 1292 3748), (4680, .ex2NI true 1293 3749),
    (4681, .ex2NI true 1294 3750), (4682, .cvtP 3831 1266 1265), (4683, .cvtP 3832 1264 1263),
    (4684, .packBf 8162 3832 3831), (4685, .cvtP 3833 1270 1269), (4686, .cvtP 3834 1268 1267),
    (4687, .packBf 8163 3834 3833), (4688, .cvtP 3835 1274 1273), (4689, .cvtP 3836 1272 1271),
    (4690, .packBf 8164 3836 3835), (4691, .cvtP 3837 1278 1277), (4692, .cvtP 3838 1276 1275),
    (4693, .packBf 8165 3838 3837), (4694, .cvtP 3839 1282 1281), (4695, .cvtP 3840 1280 1279),
    (4696, .packBf 8166 3840 3839), (4697, .cvtP 3841 1286 1285), (4698, .cvtP 3842 1284 1283),
    (4699, .packBf 8167 3842 3841), (4700, .cvtP 3843 1290 1289), (4701, .cvtP 3844 1288 1287),
    (4702, .packBf 8168 3844 3843), (4703, .cvtP 3845 1294 1293), (4704, .cvtP 3846 1292 1291),
    (4705, .packBf 8169 3846 3845), (4706, .ex2NI true 1295 3751), (4707, .ex2NI true 1296 3752),
    (4708, .ex2NI true 1297 3753), (4709, .ex2NI true 1298 3754), (4710, .ex2NI true 1299 3755),
    (4711, .ex2NI true 1300 3756), (4712, .ex2NI true 1301 3757), (4713, .ex2NI true 1302 3758),
    (4714, .ex2NI true 1303 3759), (4715, .ex2NI true 1304 3760), (4716, .ex2NI true 1305 3761),
    (4717, .ex2NI true 1306 3762), (4718, .ex2NI true 1307 3763), (4719, .ex2NI true 1308 3764),
    (4720, .ex2NI true 1309 3765), (4721, .ex2NI true 1310 3766), (4722, .ex2NI true 1311 3767),
    (4723, .ex2NI true 1312 3768), (4724, .ex2NI true 1313 3769), (4725, .ex2NI true 1314 3770),
    (4726, .ex2NI true 1315 3771), (4727, .ex2NI true 1316 3772), (4728, .ex2NI true 1317 3773),
    (4729, .ex2NI true 1318 3774), (4730, .ex2NI true 1319 3775), (4731, .ex2NI true 1320 3776),
    (4732, .ex2NI true 1321 3777), (4733, .ex2NI true 1322 3778), (4734, .ex2NI true 1323 3779),
    (4735, .ex2NI true 1324 3780)]),
  (74, [
    (4736, .ex2NI true 1325 3781), (4737, .ex2NI true 1326 3782), (4738, .cvtP 3847 1298 1297),
    (4739, .cvtP 3848 1296 1295), (4740, .packBf 8170 3848 3847), (4741, .cvtP 3849 1302 1301),
    (4742, .cvtP 3850 1300 1299), (4743, .packBf 8171 3850 3849), (4744, .cvtP 3851 1306 1305),
    (4745, .cvtP 3852 1304 1303), (4746, .packBf 8172 3852 3851), (4747, .cvtP 3853 1310 1309),
    (4748, .cvtP 3854 1308 1307), (4749, .packBf 8173 3854 3853), (4750, .cvtP 3855 1314 1313),
    (4751, .cvtP 3856 1312 1311), (4752, .packBf 8174 3856 3855), (4753, .cvtP 3857 1318 1317),
    (4754, .cvtP 3858 1316 1315), (4755, .packBf 8175 3858 3857), (4756, .cvtP 3859 1322 1321),
    (4757, .cvtP 3860 1320 1319), (4758, .packBf 8176 3860 3859), (4759, .cvtP 3861 1326 1325),
    (4760, .cvtP 3862 1324 1323), (4761, .packBf 8177 3862 3861), (4762, .ex2NI true 1327 3783),
    (4763, .ex2NI true 1328 3784), (4764, .ex2NI true 1329 3785), (4765, .ex2NI true 1330 3786),
    (4766, .ex2NI true 1331 3787), (4767, .ex2NI true 1332 3788), (4768, .ex2NI true 1333 3789),
    (4769, .ex2NI true 1334 3790), (4770, .ex2NI true 1335 3791), (4771, .ex2NI true 1336 3792),
    (4772, .ex2NI true 1337 3793), (4773, .ex2NI true 1338 3794), (4774, .ex2NI true 1339 3795),
    (4775, .ex2NI true 1340 3796), (4776, .ex2NI true 1341 3797), (4777, .ex2NI true 1342 3798),
    (4778, .ex2NI true 1343 3799), (4779, .ex2NI true 1344 3800), (4780, .ex2NI true 1345 3801),
    (4781, .ex2NI true 1346 3802), (4782, .ex2NI true 1347 3803), (4783, .ex2NI true 1348 3804),
    (4784, .ex2NI true 1349 3805), (4785, .ex2NI true 1350 3806), (4786, .ex2NI true 1351 3807),
    (4787, .ex2NI true 1352 3808), (4788, .ex2NI true 1353 3809), (4789, .ex2NI true 1354 3810),
    (4790, .ex2NI true 1355 3811), (4791, .ex2NI true 1356 3812), (4792, .ex2NI true 1357 3813),
    (4793, .ex2NI true 1358 3814), (4794, .cvtP 3863 1330 1329), (4795, .cvtP 3864 1328 1327),
    (4796, .packBf 8178 3864 3863), (4797, .cvtP 3865 1334 1333), (4798, .cvtP 3866 1332 1331),
    (4799, .packBf 8179 3866 3865)]),
  (75, [
    (4800, .cvtP 3867 1338 1337), (4801, .cvtP 3868 1336 1335), (4802, .packBf 8180 3868 3867),
    (4803, .cvtP 3869 1342 1341), (4804, .cvtP 3870 1340 1339), (4805, .packBf 8181 3870 3869),
    (4806, .cvtP 3871 1346 1345), (4807, .cvtP 3872 1344 1343), (4808, .packBf 8182 3872 3871),
    (4809, .cvtP 3873 1350 1349), (4810, .cvtP 3874 1348 1347), (4811, .packBf 8183 3874 3873),
    (4812, .cvtP 3875 1354 1353), (4813, .cvtP 3876 1352 1351), (4814, .packBf 8184 3876 3875),
    (4815, .cvtP 3877 1358 1357), (4816, .cvtP 3878 1356 1355), (4817, .packBf 8185 3878 3877)]),
  (81, [
    (5190, .bldUnpack 915 914 4174), (5191, .bldUnpack 917 916 4173),
    (5192, .bldUnpack 919 918 4172), (5193, .bldUnpack 921 920 4171),
    (5195, .bldUnpack 923 922 4178), (5196, .bldUnpack 925 924 4177),
    (5197, .bldUnpack 927 926 4176), (5198, .bldUnpack 929 928 4175),
    (5200, .bldUnpack 931 930 4182), (5201, .bldUnpack 933 932 4181),
    (5202, .bldUnpack 935 934 4180), (5203, .bldUnpack 937 936 4179),
    (5205, .bldUnpack 939 938 4186), (5206, .bldUnpack 941 940 4185),
    (5207, .bldUnpack 943 942 4184), (5208, .bldUnpack 945 944 4183),
    (5210, .bldUnpack 947 946 4190), (5211, .bldUnpack 949 948 4189),
    (5212, .bldUnpack 951 950 4188), (5213, .bldUnpack 953 952 4187),
    (5215, .bldUnpack 955 954 4194), (5216, .bldUnpack 957 956 4193),
    (5217, .bldUnpack 959 958 4192), (5218, .bldUnpack 961 960 4191),
    (5220, .bldUnpack 963 962 4198), (5221, .bldUnpack 965 964 4197),
    (5222, .bldUnpack 967 966 4196), (5223, .bldUnpack 969 968 4195),
    (5225, .bldUnpack 971 970 4202), (5226, .bldUnpack 973 972 4201),
    (5227, .bldUnpack 975 974 4200), (5228, .bldUnpack 977 976 4199),
    (5230, .bldUnpack 979 978 4206), (5231, .bldUnpack 981 980 4205),
    (5232, .bldUnpack 983 982 4204), (5233, .bldUnpack 985 984 4203),
    (5235, .bldUnpack 987 986 4210), (5236, .bldUnpack 989 988 4209),
    (5237, .bldUnpack 991 990 4208), (5238, .bldUnpack 993 992 4207),
    (5240, .bldUnpack 995 994 4214), (5241, .bldUnpack 997 996 4213),
    (5242, .bldUnpack 999 998 4212), (5243, .bldUnpack 1001 1000 4211),
    (5245, .bldUnpack 1003 1002 4218), (5246, .bldUnpack 1005 1004 4217),
    (5247, .bldUnpack 1007 1006 4216)]),
  (82, [
    (5248, .bldUnpack 1009 1008 4215), (5250, .bldUnpack 1011 1010 4222),
    (5251, .bldUnpack 1013 1012 4221), (5252, .bldUnpack 1015 1014 4220),
    (5253, .bldUnpack 1017 1016 4219), (5255, .bldUnpack 1019 1018 4226),
    (5256, .bldUnpack 1021 1020 4225), (5257, .bldUnpack 1023 1022 4224),
    (5258, .bldUnpack 1025 1024 4223), (5260, .bldUnpack 1027 1026 4230),
    (5261, .bldUnpack 1029 1028 4229), (5262, .bldUnpack 1031 1030 4228),
    (5263, .bldUnpack 1033 1032 4227), (5265, .bldUnpack 1035 1034 4234),
    (5266, .bldUnpack 1037 1036 4233), (5267, .bldUnpack 1039 1038 4232),
    (5268, .bldUnpack 1041 1040 4231), (5279, .widen 4239 921), (5280, .widen 4240 920),
    (5281, .packNI 8316 4239 4240), (5282, .fma2KNI 3 8317 8316 7896 7367),
    (5283, .widen 4241 919), (5284, .widen 4242 918), (5285, .packNI 8318 4241 4242),
    (5286, .fma2KNI 3 8319 8318 7896 7368), (5287, .widen 4243 917), (5288, .widen 4244 916),
    (5289, .packNI 8320 4243 4244), (5290, .fma2KNI 3 8321 8320 7896 7369),
    (5291, .widen 4245 915), (5292, .widen 4246 914), (5293, .packNI 8322 4245 4246),
    (5294, .fma2KNI 3 8323 8322 7896 7370), (5295, .widen 4247 929), (5296, .widen 4248 928),
    (5297, .packNI 8324 4247 4248), (5298, .fma2KNI 3 8325 8324 7896 7371),
    (5299, .widen 4249 927), (5300, .widen 4250 926), (5301, .packNI 8326 4249 4250),
    (5302, .fma2KNI 3 8327 8326 7896 7372), (5303, .widen 4251 925), (5304, .widen 4252 924),
    (5305, .packNI 8328 4251 4252), (5306, .fma2KNI 3 8329 8328 7896 7373),
    (5307, .widen 4253 923), (5308, .widen 4254 922), (5309, .packNI 8330 4253 4254),
    (5310, .fma2KNI 3 8331 8330 7896 7374), (5311, .widen 4255 937)]),
  (83, [
    (5312, .widen 4256 936), (5313, .packNI 8332 4255 4256),
    (5314, .fma2KNI 3 8333 8332 7896 7375), (5315, .widen 4257 935), (5316, .widen 4258 934),
    (5317, .packNI 8334 4257 4258), (5318, .fma2KNI 3 8335 8334 7896 7376),
    (5319, .widen 4259 933), (5320, .widen 4260 932), (5321, .packNI 8336 4259 4260),
    (5322, .fma2KNI 3 8337 8336 7896 7377), (5323, .widen 4261 931), (5324, .widen 4262 930),
    (5325, .packNI 8338 4261 4262), (5326, .fma2KNI 3 8339 8338 7896 7378),
    (5327, .widen 4263 945), (5328, .widen 4264 944), (5329, .packNI 8340 4263 4264),
    (5330, .fma2KNI 3 8341 8340 7896 7379), (5331, .widen 4265 943), (5332, .widen 4266 942),
    (5333, .packNI 8342 4265 4266), (5334, .fma2KNI 3 8343 8342 7896 7380),
    (5335, .widen 4267 941), (5336, .widen 4268 940), (5337, .packNI 8344 4267 4268),
    (5338, .fma2KNI 3 8345 8344 7896 7381), (5339, .widen 4269 939), (5340, .widen 4270 938),
    (5341, .packNI 8346 4269 4270), (5342, .fma2KNI 3 8347 8346 7896 7382),
    (5343, .widen 4271 953), (5344, .widen 4272 952), (5345, .packNI 8348 4271 4272),
    (5346, .fma2KNI 3 8349 8348 7896 7383), (5347, .widen 4273 951), (5348, .widen 4274 950),
    (5349, .packNI 8350 4273 4274), (5350, .fma2KNI 3 8351 8350 7896 7384),
    (5351, .widen 4275 949), (5352, .widen 4276 948), (5353, .packNI 8352 4275 4276),
    (5354, .fma2KNI 3 8353 8352 7896 7385), (5355, .widen 4277 947), (5356, .widen 4278 946),
    (5357, .packNI 8354 4277 4278), (5358, .fma2KNI 3 8355 8354 7896 7386),
    (5359, .widen 4279 961), (5360, .widen 4280 960), (5361, .packNI 8356 4279 4280),
    (5362, .fma2KNI 3 8357 8356 7896 7387), (5363, .widen 4281 959), (5364, .widen 4282 958),
    (5365, .packNI 8358 4281 4282), (5366, .fma2KNI 3 8359 8358 7896 7388),
    (5367, .widen 4283 957), (5368, .widen 4284 956), (5369, .packNI 8360 4283 4284),
    (5370, .fma2KNI 3 8361 8360 7896 7389), (5371, .widen 4285 955), (5372, .widen 4286 954),
    (5373, .packNI 8362 4285 4286), (5374, .fma2KNI 3 8363 8362 7896 7390), (5375,
      .widen 4287 969)]),
  (84, [
    (5376, .widen 4288 968), (5377, .packNI 8364 4287 4288),
    (5378, .fma2KNI 3 8365 8364 7896 7391), (5379, .widen 4289 967), (5380, .widen 4290 966),
    (5381, .packNI 8366 4289 4290), (5382, .fma2KNI 3 8367 8366 7896 7392),
    (5383, .widen 4291 965), (5384, .widen 4292 964), (5385, .packNI 8368 4291 4292),
    (5386, .fma2KNI 3 8369 8368 7896 7393), (5387, .widen 4293 963), (5388, .widen 4294 962),
    (5389, .packNI 8370 4293 4294), (5390, .fma2KNI 3 8371 8370 7896 7394),
    (5391, .widen 4295 977), (5392, .widen 4296 976), (5393, .packNI 8372 4295 4296),
    (5394, .fma2KNI 3 8373 8372 7896 7395), (5395, .widen 4297 975), (5396, .widen 4298 974),
    (5397, .packNI 8374 4297 4298), (5398, .fma2KNI 3 8375 8374 7896 7396),
    (5399, .widen 4299 973), (5400, .widen 4300 972), (5401, .packNI 8376 4299 4300),
    (5402, .fma2KNI 3 8377 8376 7896 7397), (5403, .widen 4301 971), (5404, .widen 4302 970),
    (5405, .packNI 8378 4301 4302), (5406, .fma2KNI 3 8379 8378 7896 7398),
    (5407, .widen 4303 985), (5408, .widen 4304 984), (5409, .packNI 8380 4303 4304),
    (5410, .fma2KNI 3 8381 8380 7896 7399), (5411, .widen 4305 983), (5412, .widen 4306 982),
    (5413, .packNI 8382 4305 4306), (5414, .fma2KNI 3 8383 8382 7896 7400),
    (5415, .widen 4307 981), (5416, .widen 4308 980), (5417, .packNI 8384 4307 4308),
    (5418, .fma2KNI 3 8385 8384 7896 7401), (5419, .widen 4309 979), (5420, .widen 4310 978),
    (5421, .packNI 8386 4309 4310), (5422, .fma2KNI 3 8387 8386 7896 7402),
    (5423, .widen 4311 993), (5424, .widen 4312 992), (5425, .packNI 8388 4311 4312),
    (5426, .fma2KNI 3 8389 8388 7896 7403), (5427, .widen 4313 991), (5428, .widen 4314 990),
    (5429, .packNI 8390 4313 4314), (5430, .fma2KNI 3 8391 8390 7896 7404),
    (5431, .widen 4315 989), (5432, .widen 4316 988), (5433, .packNI 8392 4315 4316),
    (5434, .fma2KNI 3 8393 8392 7896 7405), (5435, .widen 4317 987), (5436, .widen 4318 986),
    (5437, .packNI 8394 4317 4318), (5438, .fma2KNI 3 8395 8394 7896 7406),
    (5439, .widen 4319 1001)]),
  (85, [
    (5440, .widen 4320 1000), (5441, .packNI 8396 4319 4320),
    (5442, .fma2KNI 3 8397 8396 7896 7407), (5443, .widen 4321 999), (5444, .widen 4322 998),
    (5445, .packNI 8398 4321 4322), (5446, .fma2KNI 3 8399 8398 7896 7408),
    (5447, .widen 4323 997), (5448, .widen 4324 996), (5449, .packNI 8400 4323 4324),
    (5450, .fma2KNI 3 8401 8400 7896 7409), (5451, .widen 4325 995), (5452, .widen 4326 994),
    (5453, .packNI 8402 4325 4326), (5454, .fma2KNI 3 8403 8402 7896 7410),
    (5455, .widen 4327 1009), (5456, .widen 4328 1008), (5457, .packNI 8404 4327 4328),
    (5458, .fma2KNI 3 8405 8404 7896 7411), (5459, .widen 4329 1007), (5460, .widen 4330 1006),
    (5461, .packNI 8406 4329 4330), (5462, .fma2KNI 3 8407 8406 7896 7412),
    (5463, .widen 4331 1005), (5464, .widen 4332 1004), (5465, .packNI 8408 4331 4332),
    (5466, .fma2KNI 3 8409 8408 7896 7413), (5467, .widen 4333 1003), (5468, .widen 4334 1002),
    (5469, .packNI 8410 4333 4334), (5470, .fma2KNI 3 8411 8410 7896 7414),
    (5471, .widen 4335 1017), (5472, .widen 4336 1016), (5473, .packNI 8412 4335 4336),
    (5474, .fma2KNI 3 8413 8412 7896 7415), (5475, .widen 4337 1015), (5476, .widen 4338 1014),
    (5477, .packNI 8414 4337 4338), (5478, .fma2KNI 3 8415 8414 7896 7416),
    (5479, .widen 4339 1013), (5480, .widen 4340 1012), (5481, .packNI 8416 4339 4340),
    (5482, .fma2KNI 3 8417 8416 7896 7417), (5483, .widen 4341 1011), (5484, .widen 4342 1010),
    (5485, .packNI 8418 4341 4342), (5486, .fma2KNI 3 8419 8418 7896 7418),
    (5487, .widen 4343 1025), (5488, .widen 4344 1024), (5489, .packNI 8420 4343 4344),
    (5490, .fma2KNI 3 8421 8420 7896 7419), (5491, .widen 4345 1023), (5492, .widen 4346 1022),
    (5493, .packNI 8422 4345 4346), (5494, .fma2KNI 3 8423 8422 7896 7420),
    (5495, .widen 4347 1021), (5496, .widen 4348 1020), (5497, .packNI 8424 4347 4348),
    (5498, .fma2KNI 3 8425 8424 7896 7421), (5499, .widen 4349 1019), (5500, .widen 4350 1018),
    (5501, .packNI 8426 4349 4350), (5502, .fma2KNI 3 8427 8426 7896 7422),
    (5503, .widen 4351 1033)]),
  (86, [
    (5504, .widen 4352 1032), (5505, .packNI 8428 4351 4352),
    (5506, .fma2KNI 3 8429 8428 7896 7423), (5507, .widen 4353 1031), (5508, .widen 4354 1030),
    (5509, .packNI 8430 4353 4354), (5510, .fma2KNI 3 8431 8430 7896 7424),
    (5511, .widen 4355 1029), (5512, .widen 4356 1028), (5513, .packNI 8432 4355 4356),
    (5514, .fma2KNI 3 8433 8432 7896 7425), (5515, .widen 4357 1027), (5516, .widen 4358 1026),
    (5517, .packNI 8434 4357 4358), (5518, .fma2KNI 3 8435 8434 7896 7426),
    (5519, .widen 4359 1041), (5520, .widen 4360 1040), (5521, .packNI 8436 4359 4360),
    (5522, .fma2KNI 3 8437 8436 7896 7427), (5523, .widen 4361 1039), (5524, .widen 4362 1038),
    (5525, .packNI 8438 4361 4362), (5526, .fma2KNI 3 8439 8438 7896 7428),
    (5527, .widen 4363 1037), (5528, .widen 4364 1036), (5529, .packNI 8440 4363 4364),
    (5530, .fma2KNI 3 8441 8440 7896 7429), (5531, .widen 4365 1035), (5532, .widen 4366 1034),
    (5533, .packNI 8442 4365 4366), (5534, .fma2KNI 3 8443 8442 7896 7430),
    (5536, .unpackNI 4367 4368 8317), (5538, .unpackNI 4370 4371 8319),
    (5540, .unpackNI 4373 4374 8321), (5542, .unpackNI 4376 4377 8323),
    (5544, .unpackNI 4379 4380 8325), (5546, .unpackNI 4382 4383 8327),
    (5548, .unpackNI 4385 4386 8329), (5550, .unpackNI 4388 4389 8331),
    (5552, .unpackNI 4391 4392 8333), (5554, .unpackNI 4394 4395 8335),
    (5556, .unpackNI 4397 4398 8337), (5558, .unpackNI 4400 4401 8339),
    (5560, .unpackNI 4403 4404 8341), (5562, .unpackNI 4406 4407 8343),
    (5564, .unpackNI 4409 4410 8345), (5566, .unpackNI 4412 4413 8347)]),
  (87, [
    (5568, .unpackNI 4415 4416 8349), (5570, .unpackNI 4418 4419 8351),
    (5572, .unpackNI 4421 4422 8353), (5574, .unpackNI 4424 4425 8355),
    (5576, .unpackNI 4427 4428 8357), (5578, .unpackNI 4430 4431 8359),
    (5580, .unpackNI 4433 4434 8361), (5582, .unpackNI 4436 4437 8363),
    (5584, .unpackNI 4439 4440 8365), (5586, .unpackNI 4442 4443 8367),
    (5588, .unpackNI 4445 4446 8369), (5590, .unpackNI 4448 4449 8371),
    (5592, .unpackNI 4451 4452 8373), (5594, .unpackNI 4454 4455 8375),
    (5596, .unpackNI 4457 4458 8377), (5598, .unpackNI 4460 4461 8379),
    (5600, .unpackNI 4463 4464 8381), (5602, .unpackNI 4466 4467 8383),
    (5604, .unpackNI 4469 4470 8385), (5606, .unpackNI 4472 4473 8387),
    (5608, .unpackNI 4475 4476 8389), (5610, .unpackNI 4478 4479 8391),
    (5612, .unpackNI 4481 4482 8393), (5614, .unpackNI 4484 4485 8395),
    (5616, .unpackNI 4487 4488 8397), (5618, .unpackNI 4490 4491 8399),
    (5620, .unpackNI 4493 4494 8401), (5622, .unpackNI 4496 4497 8403),
    (5624, .unpackNI 4499 4500 8405), (5626, .unpackNI 4502 4503 8407),
    (5628, .unpackNI 4505 4506 8409), (5630, .unpackNI 4508 4509 8411)]),
  (88, [
    (5632, .unpackNI 4511 4512 8413), (5634, .unpackNI 4514 4515 8415),
    (5636, .unpackNI 4517 4518 8417), (5638, .unpackNI 4520 4521 8419),
    (5640, .unpackNI 4523 4524 8421), (5642, .unpackNI 4526 4527 8423),
    (5644, .unpackNI 4529 4530 8425), (5646, .unpackNI 4532 4533 8427),
    (5648, .unpackNI 4535 4536 8429), (5650, .unpackNI 4538 4539 8431),
    (5652, .unpackNI 4541 4542 8433), (5654, .unpackNI 4544 4545 8435),
    (5656, .unpackNI 4547 4548 8437), (5658, .unpackNI 4550 4551 8439),
    (5660, .unpackNI 4553 4554 8441), (5662, .unpackNI 4556 4557 8443), (5666, .c2),
    (5684, .mulZF 4572 4565 1230), (5686, .packK 0 8445 7132),
    (5687, .fma2KNI 1 8446 8317 8445 8444), (5688, .unpackNI 1363 1364 8446),
    (5689, .fma2KNI 1 8447 8319 8445 8444), (5690, .unpackNI 1365 1366 8447),
    (5691, .fma2KNI 1 8448 8321 8445 8444), (5692, .unpackNI 1367 1368 8448),
    (5693, .fma2KNI 1 8449 8323 8445 8444), (5694, .unpackNI 1369 1370 8449),
    (5695, .fma2KNI 1 8450 8325 8445 8444)]),
  (89, [
    (5696, .unpackNI 1371 1372 8450), (5697, .fma2KNI 1 8451 8327 8445 8444),
    (5698, .unpackNI 1373 1374 8451), (5699, .fma2KNI 1 8452 8329 8445 8444),
    (5700, .unpackNI 1375 1376 8452), (5701, .fma2KNI 1 8453 8331 8445 8444),
    (5702, .unpackNI 1377 1378 8453), (5703, .fma2KNI 1 8454 8333 8445 8444),
    (5704, .unpackNI 1379 1380 8454), (5705, .fma2KNI 1 8455 8335 8445 8444),
    (5706, .unpackNI 1381 1382 8455), (5707, .fma2KNI 1 8456 8337 8445 8444),
    (5708, .unpackNI 1383 1384 8456), (5709, .fma2KNI 1 8457 8339 8445 8444),
    (5710, .unpackNI 1385 1386 8457), (5711, .fma2KNI 1 8458 8341 8445 8444),
    (5712, .unpackNI 1387 1388 8458), (5713, .fma2KNI 1 8459 8343 8445 8444),
    (5714, .unpackNI 1389 1390 8459), (5715, .fma2KNI 1 8460 8345 8445 8444),
    (5716, .unpackNI 1391 1392 8460), (5717, .fma2KNI 1 8461 8347 8445 8444),
    (5718, .unpackNI 1393 1394 8461), (5719, .fma2KNI 1 8462 8349 8445 8444),
    (5720, .unpackNI 1395 1396 8462), (5721, .fma2KNI 1 8463 8351 8445 8444),
    (5722, .unpackNI 1397 1398 8463), (5723, .fma2KNI 1 8464 8353 8445 8444),
    (5724, .unpackNI 1399 1400 8464), (5725, .fma2KNI 1 8465 8355 8445 8444),
    (5726, .unpackNI 1401 1402 8465), (5727, .fma2KNI 1 8466 8357 8445 8444),
    (5728, .unpackNI 1403 1404 8466), (5729, .fma2KNI 1 8467 8359 8445 8444),
    (5730, .unpackNI 1405 1406 8467), (5731, .fma2KNI 1 8468 8361 8445 8444),
    (5732, .unpackNI 1407 1408 8468), (5733, .fma2KNI 1 8469 8363 8445 8444),
    (5734, .unpackNI 1409 1410 8469), (5735, .fma2KNI 1 8470 8365 8445 8444),
    (5736, .unpackNI 1411 1412 8470), (5737, .fma2KNI 1 8471 8367 8445 8444),
    (5738, .unpackNI 1413 1414 8471), (5739, .fma2KNI 1 8472 8369 8445 8444),
    (5740, .unpackNI 1415 1416 8472), (5741, .fma2KNI 1 8473 8371 8445 8444),
    (5742, .unpackNI 1417 1418 8473), (5743, .fma2KNI 1 8474 8373 8445 8444),
    (5744, .unpackNI 1419 1420 8474), (5745, .fma2KNI 1 8475 8375 8445 8444),
    (5746, .unpackNI 1421 1422 8475), (5747, .fma2KNI 1 8476 8377 8445 8444),
    (5748, .unpackNI 1423 1424 8476), (5749, .fma2KNI 1 8477 8379 8445 8444),
    (5750, .unpackNI 1425 1426 8477), (5751, .fma2KNI 1 8478 8381 8445 8444),
    (5752, .unpackNI 1427 1428 8478), (5753, .fma2KNI 1 8479 8383 8445 8444),
    (5754, .unpackNI 1429 1430 8479), (5755, .fma2KNI 1 8480 8385 8445 8444),
    (5756, .unpackNI 1431 1432 8480), (5757, .fma2KNI 1 8481 8387 8445 8444),
    (5758, .unpackNI 1433 1434 8481), (5759, .fma2KNI 1 8482 8389 8445 8444)]),
  (90, [
    (5760, .unpackNI 1435 1436 8482), (5761, .fma2KNI 1 8483 8391 8445 8444),
    (5762, .unpackNI 1437 1438 8483), (5763, .fma2KNI 1 8484 8393 8445 8444),
    (5764, .unpackNI 1439 1440 8484), (5765, .fma2KNI 1 8485 8395 8445 8444),
    (5766, .unpackNI 1441 1442 8485), (5767, .fma2KNI 1 8486 8397 8445 8444),
    (5768, .unpackNI 1443 1444 8486), (5769, .fma2KNI 1 8487 8399 8445 8444),
    (5770, .unpackNI 1445 1446 8487), (5771, .fma2KNI 1 8488 8401 8445 8444),
    (5772, .unpackNI 1447 1448 8488), (5773, .fma2KNI 1 8489 8403 8445 8444),
    (5774, .unpackNI 1449 1450 8489), (5775, .fma2KNI 1 8490 8405 8445 8444),
    (5776, .unpackNI 1451 1452 8490), (5777, .fma2KNI 1 8491 8407 8445 8444),
    (5778, .unpackNI 1453 1454 8491), (5779, .fma2KNI 1 8492 8409 8445 8444),
    (5780, .unpackNI 1455 1456 8492), (5781, .fma2KNI 1 8493 8411 8445 8444),
    (5782, .unpackNI 1457 1458 8493), (5783, .fma2KNI 1 8494 8413 8445 8444),
    (5784, .unpackNI 1459 1460 8494), (5785, .fma2KNI 1 8495 8415 8445 8444),
    (5786, .unpackNI 1461 1462 8495), (5787, .fma2KNI 1 8496 8417 8445 8444),
    (5788, .unpackNI 1463 1464 8496), (5789, .fma2KNI 1 8497 8419 8445 8444),
    (5790, .unpackNI 1465 1466 8497), (5791, .fma2KNI 1 8498 8421 8445 8444),
    (5792, .unpackNI 1467 1468 8498), (5793, .fma2KNI 1 8499 8423 8445 8444),
    (5794, .unpackNI 1469 1470 8499), (5795, .fma2KNI 1 8500 8425 8445 8444),
    (5796, .unpackNI 1471 1472 8500), (5797, .fma2KNI 1 8501 8427 8445 8444),
    (5798, .unpackNI 1473 1474 8501), (5799, .fma2KNI 1 8502 8429 8445 8444),
    (5800, .unpackNI 1475 1476 8502), (5801, .fma2KNI 1 8503 8431 8445 8444),
    (5802, .unpackNI 1477 1478 8503), (5803, .fma2KNI 1 8504 8433 8445 8444),
    (5804, .unpackNI 1479 1480 8504), (5805, .fma2KNI 1 8505 8435 8445 8444),
    (5806, .unpackNI 1481 1482 8505), (5807, .fma2KNI 1 8506 8437 8445 8444),
    (5808, .unpackNI 1483 1484 8506), (5809, .fma2KNI 1 8507 8439 8445 8444),
    (5810, .unpackNI 1485 1486 8507), (5811, .fma2KNI 1 8508 8441 8445 8444),
    (5812, .unpackNI 1487 1488 8508), (5813, .fma2KNI 1 8509 8443 8445 8444),
    (5814, .unpackNI 1489 1490 8509), (5816, .ex2NI true 4573 1363),
    (5817, .ex2NI true 4574 1364), (5818, .ex2NI true 4575 1365), (5819, .ex2NI true 4576 1366),
    (5820, .ex2NI true 4577 1367), (5821, .ex2NI true 4578 1368), (5822, .ex2NI true 4579 1369),
    (5823, .ex2NI true 4580 1370)]),
  (91, [
    (5824, .ex2NI true 4581 1371), (5825, .ex2NI true 4582 1372), (5826, .ex2NI true 4583 1373),
    (5827, .ex2NI true 4584 1374), (5828, .ex2NI true 4585 1375), (5829, .ex2NI true 4586 1376),
    (5830, .ex2NI true 4587 1377), (5831, .ex2NI true 4588 1378), (5832, .ex2NI true 4589 1379),
    (5833, .ex2NI true 4590 1380), (5834, .ex2NI true 4591 1381), (5835, .ex2NI true 4592 1382),
    (5836, .ex2NI true 4593 1383), (5837, .ex2NI true 4594 1384), (5838, .ex2NI true 4595 1385),
    (5839, .ex2NI true 4596 1386), (5840, .ex2NI true 4597 1387), (5841, .ex2NI true 4598 1388),
    (5842, .ex2NI true 4599 1389), (5843, .ex2NI true 4600 1390), (5844, .ex2NI true 4601 1391),
    (5845, .ex2NI true 4602 1392), (5846, .ex2NI true 4603 1393), (5847, .ex2NI true 4604 1394),
    (5848, .packNI 9572 1489 1490), (5849, .packNI 9571 1487 1488),
    (5850, .packNI 9570 1485 1486), (5851, .packNI 9569 1483 1484),
    (5852, .packNI 9568 1481 1482), (5853, .packNI 9567 1479 1480),
    (5854, .packNI 9566 1477 1478), (5855, .packNI 9565 1475 1476),
    (5856, .packNI 9564 1473 1474), (5857, .packNI 9563 1471 1472),
    (5858, .packNI 9562 1469 1470), (5859, .packNI 9561 1467 1468),
    (5860, .packNI 9560 1465 1466), (5861, .packNI 9559 1463 1464),
    (5862, .packNI 9558 1461 1462), (5863, .packNI 9557 1459 1460), (5880, .ex2NI true 4605 1395),
    (5881, .ex2NI true 4606 1396), (5883, .ex2NI true 4607 1397), (5884, .ex2NI true 4608 1398),
    (5886, .ex2NI true 4609 1399), (5887, .ex2NI true 4610 1400)]),
  (92, [
    (5889, .ex2NI true 4611 1401), (5890, .ex2NI true 4612 1402), (5892, .ex2NI true 4613 1403),
    (5893, .ex2NI true 4614 1404), (5895, .ex2NI true 4615 1405), (5896, .ex2NI true 4616 1406),
    (5898, .ex2NI true 4617 1407), (5899, .ex2NI true 4618 1408), (5901, .ex2NI true 4619 1409),
    (5902, .ex2NI true 4620 1410), (5904, .ex2NI true 4621 1411), (5905, .ex2NI true 4622 1412),
    (5907, .ex2NI true 4623 1413), (5908, .ex2NI true 4624 1414), (5910, .ex2NI true 4625 1415),
    (5911, .ex2NI true 4626 1416), (5913, .ex2NI true 4627 1417), (5914, .ex2NI true 4628 1418),
    (5916, .ex2NI true 4629 1419), (5917, .ex2NI true 4630 1420), (5919, .ex2NI true 4631 1421),
    (5920, .ex2NI true 4632 1422), (5922, .ex2NI true 4633 1423), (5923, .ex2NI true 4634 1424),
    (5925, .ex2NI true 4635 1425), (5926, .ex2NI true 4636 1426), (5928, .ex2NI true 4637 1427),
    (5929, .ex2NI true 4638 1428), (5931, .ex2NI true 4639 1429), (5932, .ex2NI true 4640 1430),
    (5934, .ex2NI true 4641 1431), (5935, .ex2NI true 4642 1432), (5937, .ex2NI true 4643 1433),
    (5938, .ex2NI true 4644 1434), (5940, .ex2NI true 4645 1435), (5941, .ex2NI true 4646 1436),
    (5943, .ex2NI true 4647 1437), (5944, .ex2NI true 4648 1438), (5946, .ex2NI true 4649 1439),
    (5947, .ex2NI true 4650 1440), (5949, .ex2NI true 4651 1441), (5950, .ex2NI true 4652 1442)]),
  (93, [
    (5952, .ex2NI true 4653 1443), (5953, .ex2NI true 4654 1444), (5955, .ex2NI true 4655 1445),
    (5956, .ex2NI true 4656 1446), (5958, .ex2NI true 4657 1447), (5959, .ex2NI true 4658 1448),
    (5961, .ex2NI true 4659 1449), (5962, .ex2NI true 4660 1450), (5964, .ex2NI true 4661 1451),
    (5965, .ex2NI true 4662 1452), (5967, .ex2NI true 4663 1453), (5968, .ex2NI true 4664 1454),
    (5970, .ex2NI true 4665 1455), (5971, .ex2NI true 4666 1456), (5973, .ex2NI true 4667 1457),
    (5974, .ex2NI true 7252 1458), (5975, .packFN 9556 4667 1458), (5977, .ex2NI true 4715 1363),
    (5978, .ex2NI true 4716 1364), (5979, .ex2NI true 4717 1365), (5980, .ex2NI true 4718 1366),
    (5981, .ex2NI true 4719 1367), (5982, .ex2NI true 4720 1368), (5983, .ex2NI true 4721 1369),
    (5984, .ex2NI true 4722 1370), (5985, .ex2NI true 4723 1371), (5986, .ex2NI true 4724 1372),
    (5987, .ex2NI true 4725 1373), (5988, .ex2NI true 4726 1374), (5989, .ex2NI true 4727 1375),
    (5990, .ex2NI true 4728 1376), (5991, .ex2NI true 4729 1377), (5992, .ex2NI true 4730 1378),
    (5993, .ex2NI true 4731 1379), (5994, .ex2NI true 4732 1380), (5995, .ex2NI true 4733 1381),
    (5996, .ex2NI true 4734 1382), (5997, .ex2NI true 4735 1383), (5998, .ex2NI true 4736 1384),
    (5999, .ex2NI true 4737 1385), (6000, .ex2NI true 4738 1386), (6001, .ex2NI true 4739 1387),
    (6002, .ex2NI true 4740 1388), (6003, .ex2NI true 4741 1389), (6004, .ex2NI true 4742 1390),
    (6005, .ex2NI true 4743 1391), (6006, .ex2NI true 4744 1392), (6007, .ex2NI true 4745 1393),
    (6008, .ex2NI true 4746 1394), (6009, .packNI 9572 1489 1490), (6010, .packNI 9571 1487 1488),
    (6011, .packNI 9570 1485 1486), (6012, .packNI 9569 1483 1484),
    (6013, .packNI 9568 1481 1482), (6014, .packNI 9567 1479 1480), (6015,
      .packNI 9566 1477 1478)]),
  (94, [
    (6016, .packNI 9565 1475 1476), (6017, .packNI 9564 1473 1474),
    (6018, .packNI 9563 1471 1472), (6019, .packNI 9562 1469 1470),
    (6020, .packNI 9561 1467 1468), (6021, .packNI 9560 1465 1466),
    (6022, .packNI 9559 1463 1464), (6023, .packNI 9558 1461 1462),
    (6024, .packNI 9557 1459 1460), (6041, .ex2NI true 4747 1395), (6042, .ex2NI true 4748 1396),
    (6044, .ex2NI true 4749 1397), (6045, .ex2NI true 4750 1398), (6047, .ex2NI true 4751 1399),
    (6048, .ex2NI true 4752 1400), (6050, .ex2NI true 4753 1401), (6051, .ex2NI true 4754 1402),
    (6053, .ex2NI true 4755 1403), (6054, .ex2NI true 4756 1404), (6056, .ex2NI true 4757 1405),
    (6057, .ex2NI true 4758 1406), (6059, .seg)]),
  (95, [
    (6091, .seg), (6113, .ex2NI true 4768 1411), (6114, .ex2NI true 4769 1412),
    (6116, .ex2NI true 4770 1413), (6117, .ex2NI true 4771 1414), (6119, .ex2NI true 4772 1415),
    (6120, .ex2NI true 4773 1416), (6122, .ex2NI true 4774 1417), (6123, .ex2NI true 4775 1418),
    (6125, .ex2NI true 4776 1419), (6126, .ex2NI true 4777 1420), (6128, .ex2NI true 4778 1421),
    (6129, .ex2NI true 4779 1422), (6131, .seg)]),
  (96, [
    (6153, .seg), (6175, .ex2NI true 4784 1427), (6176, .ex2NI true 4785 1428),
    (6178, .ex2NI true 4786 1429), (6179, .ex2NI true 4787 1430), (6181, .ex2NI true 4788 1431),
    (6182, .ex2NI true 4789 1432), (6184, .ex2NI true 4790 1433), (6185, .ex2NI true 4791 1434),
    (6187, .ex2NI true 4792 1435), (6188, .ex2NI true 4793 1436), (6190, .ex2NI true 4794 1437),
    (6191, .ex2NI true 4795 1438), (6193, .seg)]),
  (97, [
    (6215, .seg), (6237, .ex2NI true 4800 1443), (6238, .ex2NI true 4801 1444),
    (6240, .ex2NI true 4802 1445), (6241, .ex2NI true 4803 1446), (6243, .ex2NI true 4804 1447),
    (6244, .ex2NI true 4805 1448), (6246, .ex2NI true 4806 1449), (6247, .ex2NI true 4807 1450),
    (6249, .ex2NI true 4808 1451), (6250, .ex2NI true 4809 1452), (6252, .ex2NI true 4810 1453),
    (6253, .ex2NI true 4811 1454), (6255, .seg)]),
  (98, [
    (6277, .seg), (6298, .packFN 9556 4710 1458), (6308, .unpackNI 4825 4826 9557),
    (6309, .ex2NI true 4827 4825), (6310, .ex2NI true 4828 4826),
    (6311, .unpackNI 4829 4830 9558), (6312, .ex2NI true 4831 4829),
    (6313, .ex2NI true 4832 4830), (6314, .unpackNI 4833 4834 9559),
    (6315, .ex2NI true 4835 4833), (6316, .ex2NI true 4836 4834),
    (6317, .unpackNI 4837 4838 9560), (6318, .ex2NI true 4839 4837),
    (6319, .ex2NI true 4840 4838), (6320, .unpackNI 4841 4842 9561),
    (6321, .ex2NI true 4843 4841), (6322, .ex2NI true 4844 4842),
    (6323, .unpackNI 4845 4846 9562), (6324, .ex2NI true 4847 4845),
    (6325, .ex2NI true 4848 4846), (6326, .unpackNI 4849 4850 9563),
    (6327, .ex2NI true 4851 4849), (6328, .ex2NI true 4852 4850),
    (6329, .unpackNI 4853 4854 9564), (6330, .ex2NI true 4855 4853),
    (6331, .ex2NI true 4856 4854), (6332, .unpackNI 4857 4858 9565),
    (6333, .ex2NI true 4859 4857), (6334, .ex2NI true 4860 4858), (6335,
      .unpackNI 4861 4862 9566)]),
  (99, [
    (6336, .ex2NI true 4863 4861), (6337, .ex2NI true 4864 4862),
    (6338, .unpackNI 4865 4866 9567), (6339, .ex2NI true 4867 4865),
    (6340, .ex2NI true 4868 4866), (6341, .unpackNI 4869 4870 9568),
    (6342, .ex2NI true 4871 4869), (6343, .ex2NI true 4872 4870),
    (6344, .unpackNI 4873 4874 9569), (6345, .ex2NI true 4875 4873),
    (6346, .ex2NI true 4876 4874), (6347, .unpackNI 4877 4878 9570),
    (6348, .ex2NI true 4879 4877), (6349, .ex2NI true 4880 4878),
    (6350, .unpackNI 4881 4882 9571), (6351, .ex2NI true 4883 4881),
    (6352, .ex2NI true 4884 4882), (6353, .unpackNI 4885 4886 9572),
    (6354, .ex2NI true 4887 4885), (6355, .ex2NI true 4888 4886), (6356, .cvtP 4889 4884 4883),
    (6357, .cvtP 4890 4888 4887), (6358, .packBf 8571 4889 4890), (6359, .cvtP 4891 4876 4875),
    (6360, .cvtP 4892 4880 4879), (6361, .packBf 8572 4891 4892), (6362, .cvtP 4893 4868 4867),
    (6363, .cvtP 4894 4872 4871), (6364, .packBf 8573 4893 4894), (6365, .cvtP 4895 4860 4859),
    (6366, .cvtP 4896 4864 4863), (6367, .packBf 8574 4895 4896), (6368, .cvtP 4897 4852 4851),
    (6369, .cvtP 4898 4856 4855), (6370, .packBf 8575 4897 4898), (6371, .cvtP 4899 4844 4843),
    (6372, .cvtP 4900 4848 4847), (6373, .packBf 8576 4899 4900), (6374, .cvtP 4901 4836 4835),
    (6375, .cvtP 4902 4840 4839), (6376, .packBf 8577 4901 4902), (6377, .cvtP 4903 4828 4827),
    (6378, .cvtP 4904 4832 4831), (6379, .packBf 8578 4903 4904), (6380, .unpackFN 4905 9556),
    (6381, .cvtP 4906 7252 4905), (6383, .cvtP 4909 4908 4907), (6384, .packBf 8579 4909 4906),
    (6386, .cvtP 4912 4911 4910), (6388, .cvtP 4915 4914 4913), (6389, .packBf 8580 4912 4915),
    (6391, .cvtP 4918 4917 4916), (6393, .cvtP 4921 4920 4919), (6394, .packBf 8581 4918 4921),
    (6396, .cvtP 4924 4923 4922), (6398, .cvtP 4927 4926 4925), (6399, .packBf 8582 4924 4927)]),
  (100, [
    (6401, .cvtP 4930 4929 4928), (6403, .cvtP 4933 4932 4931), (6404, .packBf 8583 4930 4933),
    (6406, .cvtP 4936 4935 4934), (6408, .cvtP 4939 4938 4937), (6409, .packBf 8584 4936 4939),
    (6411, .cvtP 4942 4941 4940), (6413, .cvtP 4945 4944 4943), (6414, .packBf 8585 4942 4945),
    (6416, .cvtP 4948 4947 4946), (6418, .cvtP 4951 4950 4949), (6419, .packBf 8586 4948 4951),
    (6421, .cvtP 4954 4953 4952), (6423, .cvtP 4957 4956 4955), (6424, .packBf 8587 4954 4957),
    (6426, .cvtP 4960 4959 4958), (6428, .cvtP 4963 4962 4961), (6429, .packBf 8588 4960 4963),
    (6431, .cvtP 4966 4965 4964), (6433, .cvtP 4969 4968 4967), (6434, .packBf 8589 4966 4969),
    (6436, .cvtP 4972 4971 4970), (6438, .cvtP 4975 4974 4973), (6439, .packBf 8590 4972 4975),
    (6441, .cvtP 4978 4977 4976), (6443, .cvtP 4981 4980 4979), (6444, .packBf 8591 4978 4981),
    (6446, .cvtP 4984 4983 4982), (6448, .cvtP 4987 4986 4985), (6449, .packBf 8592 4984 4987),
    (6451, .cvtP 4990 4989 4988), (6453, .cvtP 4993 4992 4991), (6454, .packBf 8593 4990 4993),
    (6456, .cvtP 4996 4995 4994), (6458, .cvtP 4999 4998 4997), (6459, .packBf 8594 4996 4999),
    (6461, .cvtP 5002 5001 5000), (6463, .cvtP 5005 5004 5003)]),
  (101, [
    (6464, .packBf 8595 5002 5005), (6466, .cvtP 5008 5007 5006), (6468, .cvtP 5011 5010 5009),
    (6469, .packBf 8596 5008 5011), (6471, .cvtP 5014 5013 5012), (6473, .cvtP 5017 5016 5015),
    (6474, .packBf 8597 5014 5017), (6476, .cvtP 5020 5019 5018), (6478, .cvtP 5023 5022 5021),
    (6479, .packBf 8598 5020 5023), (6481, .cvtP 5026 5025 5024), (6483, .cvtP 5029 5028 5027),
    (6484, .packBf 8599 5026 5029), (6486, .cvtP 5032 5031 5030), (6488, .cvtP 5035 5034 5033),
    (6489, .packBf 8600 5032 5035), (6491, .cvtP 5038 5037 5036), (6493, .cvtP 5041 5040 5039),
    (6494, .packBf 8601 5038 5041), (6496, .cvtP 5044 5043 5042), (6498, .cvtP 5047 5046 5045),
    (6499, .packBf 8602 5044 5047)]),
  (102, [
    (6561, .mulF1 5122 7257 1362), (6562, .movZ 5123), (6563, .packFZ 8605 5122 5123 true false),
    (6564, .add2FZ 8606 8605 9573)]),
  (104, [
    (6658, .param 12 7133 (some 0)), (6659, .packK 0 8692 7133)]),
  (107, [
    (6877, .c3), (6892, .mulZF 5519 5514 1230), (6894, .fma2K 1 8693 8690 8692 8691),
    (6896, .fma2K 1 8694 8689 8692 8691), (6898, .fma2K 1 8695 8688 8692 8691),
    (6900, .fma2K 1 8696 8687 8692 8691), (6902, .fma2K 1 8697 7431 8692 8691),
    (6904, .fma2K 1 8698 7432 8692 8691), (6906, .fma2K 1 8699 7433 8692 8691),
    (6908, .fma2K 1 8700 7434 8692 8691), (6910, .fma2K 1 8701 7435 8692 8691)]),
  (108, [
    (6912, .fma2K 1 8702 7436 8692 8691), (6914, .fma2K 1 8703 7437 8692 8691),
    (6916, .fma2K 1 8704 7438 8692 8691), (6918, .fma2K 1 8705 7439 8692 8691),
    (6920, .fma2K 1 8706 7440 8692 8691), (6922, .fma2K 1 8707 7441 8692 8691),
    (6924, .fma2K 1 8708 7442 8692 8691), (6926, .fma2K 1 8709 7443 8692 8691),
    (6928, .fma2K 1 8710 7444 8692 8691), (6930, .fma2K 1 8711 7445 8692 8691),
    (6932, .fma2K 1 8712 7446 8692 8691), (6934, .fma2K 1 8713 7447 8692 8691),
    (6936, .fma2K 1 8714 7448 8692 8691), (6938, .fma2K 1 8715 7449 8692 8691),
    (6940, .fma2K 1 8716 7450 8692 8691), (6942, .fma2K 1 8717 7451 8692 8691),
    (6944, .fma2K 1 8718 7452 8692 8691), (6946, .fma2K 1 8719 7453 8692 8691),
    (6948, .fma2K 1 8720 7454 8692 8691), (6950, .fma2K 1 8721 7455 8692 8691),
    (6952, .fma2K 1 8722 7456 8692 8691), (6954, .fma2K 1 8723 7457 8692 8691),
    (6956, .fma2K 1 8724 7458 8692 8691), (6958, .fma2K 1 8725 7459 8692 8691),
    (6960, .fma2K 1 8726 7460 8692 8691), (6962, .fma2K 1 8727 7461 8692 8691),
    (6964, .fma2K 1 8728 7462 8692 8691), (6966, .fma2K 1 8729 7463 8692 8691),
    (6968, .fma2K 1 8730 7464 8692 8691), (6970, .fma2K 1 8731 7465 8692 8691),
    (6972, .fma2K 1 8732 7466 8692 8691), (6974, .fma2K 1 8733 7467 8692 8691)]),
  (109, [
    (6976, .fma2K 1 8734 7468 8692 8691), (6978, .fma2K 1 8735 7469 8692 8691),
    (6980, .fma2K 1 8736 7470 8692 8691), (6982, .fma2K 1 8737 7471 8692 8691),
    (6984, .fma2K 1 8738 7472 8692 8691), (6986, .fma2K 1 8739 7473 8692 8691),
    (6988, .fma2K 1 8740 7474 8692 8691), (6990, .fma2K 1 8741 7475 8692 8691),
    (6992, .fma2K 1 8742 7476 8692 8691), (6994, .fma2K 1 8743 7477 8692 8691),
    (6996, .fma2K 1 8744 7478 8692 8691), (6998, .fma2K 1 8745 7479 8692 8691),
    (7000, .fma2K 1 8746 7480 8692 8691), (7002, .fma2K 1 8747 7481 8692 8691),
    (7004, .fma2K 1 8748 7482 8692 8691), (7006, .fma2K 1 8749 7483 8692 8691),
    (7008, .fma2K 1 8750 7484 8692 8691), (7010, .fma2K 1 8751 7485 8692 8691),
    (7012, .fma2K 1 8752 7486 8692 8691), (7014, .fma2K 1 8753 7487 8692 8691),
    (7016, .fma2K 1 8754 7488 8692 8691), (7018, .fma2K 1 8755 7489 8692 8691),
    (7020, .fma2K 1 8756 7490 8692 8691)]),
  (110, [
    (7054, .cvtP 5648 1496 1495), (7055, .cvtP 5649 1494 1493), (7056, .packBf 8757 5649 5648),
    (7057, .cvtP 5650 1500 1499), (7058, .cvtP 5651 1498 1497), (7059, .packBf 8758 5651 5650),
    (7060, .cvtP 5652 1504 1503), (7061, .cvtP 5653 1502 1501), (7062, .packBf 8759 5653 5652),
    (7063, .cvtP 5654 1508 1507), (7064, .cvtP 5655 1506 1505), (7065, .packBf 8760 5655 5654),
    (7066, .cvtP 5656 1512 1511), (7067, .cvtP 5657 1510 1509), (7068, .packBf 8761 5657 5656),
    (7069, .cvtP 5658 1516 1515), (7070, .cvtP 5659 1514 1513), (7071, .packBf 8762 5659 5658),
    (7072, .cvtP 5660 1520 1519), (7073, .cvtP 5661 1518 1517), (7074, .packBf 8763 5661 5660),
    (7075, .cvtP 5662 1524 1523), (7076, .cvtP 5663 1522 1521), (7077, .packBf 8764 5663 5662),
    (7090, .seg)]),
  (111, [
    (7121, .seg), (7154, .seg)]),
  (112, [
    (7175, .seg), (7196, .cvtP 5677 5137 5134), (7197, .cvtP 5678 5131 5128),
    (7198, .packBf 8798 5678 5677), (7199, .cvtP 5679 5149 5146), (7200, .cvtP 5680 5143 5140),
    (7201, .packBf 8799 5680 5679), (7202, .cvtP 5681 1528 1527), (7203, .cvtP 5682 1526 1525),
    (7204, .packBf 8800 5682 5681), (7205, .cvtP 5683 1532 1531), (7206, .cvtP 5684 1530 1529),
    (7207, .packBf 8801 5684 5683), (7208, .cvtP 5685 1536 1535), (7209, .cvtP 5686 1534 1533),
    (7210, .packBf 8802 5686 5685), (7211, .cvtP 5687 1540 1539), (7212, .cvtP 5688 1538 1537),
    (7213, .packBf 8803 5688 5687), (7214, .cvtP 5689 1544 1543), (7215, .cvtP 5690 1542 1541),
    (7216, .packBf 8804 5690 5689), (7217, .cvtP 5691 1548 1547), (7218, .cvtP 5692 1546 1545),
    (7219, .packBf 8805 5692 5691)]),
  (113, [
    (7232, .seg), (7253, .seg), (7286, .seg)]),
  (114, [
    (7307, .seg), (7328, .cvtP 5701 5161 5158), (7329, .cvtP 5702 5155 5152),
    (7330, .packBf 8834 5702 5701), (7331, .cvtP 5703 5173 5170), (7332, .cvtP 5704 5167 5164),
    (7333, .packBf 8835 5704 5703), (7334, .cvtP 5705 1552 1551), (7335, .cvtP 5706 1550 1549),
    (7336, .packBf 8836 5706 5705), (7337, .cvtP 5707 1556 1555), (7338, .cvtP 5708 1554 1553),
    (7339, .packBf 8837 5708 5707), (7340, .cvtP 5709 1560 1559), (7341, .cvtP 5710 1558 1557),
    (7342, .packBf 8838 5710 5709), (7343, .cvtP 5711 1564 1563), (7344, .cvtP 5712 1562 1561),
    (7345, .packBf 8839 5712 5711), (7346, .cvtP 5713 1568 1567), (7347, .cvtP 5714 1566 1565),
    (7348, .packBf 8840 5714 5713), (7349, .cvtP 5715 1572 1571), (7350, .cvtP 5716 1570 1569),
    (7351, .packBf 8841 5716 5715)]),
  (115, [
    (7384, .cvtP 5717 1576 1575), (7385, .cvtP 5718 1574 1573), (7386, .packBf 8842 5718 5717),
    (7387, .cvtP 5719 1580 1579), (7388, .cvtP 5720 1578 1577), (7389, .packBf 8843 5720 5719),
    (7390, .cvtP 5721 1584 1583), (7391, .cvtP 5722 1582 1581), (7392, .packBf 8844 5722 5721),
    (7393, .cvtP 5723 1588 1587), (7394, .cvtP 5724 1586 1585), (7395, .packBf 8845 5724 5723),
    (7396, .cvtP 5725 1592 1591), (7397, .cvtP 5726 1590 1589), (7398, .packBf 8846 5726 5725),
    (7399, .cvtP 5727 1596 1595), (7400, .cvtP 5728 1594 1593), (7401, .packBf 8847 5728 5727),
    (7402, .cvtP 5729 1600 1599), (7403, .cvtP 5730 1598 1597), (7404, .packBf 8848 5730 5729),
    (7405, .cvtP 5731 1604 1603), (7406, .cvtP 5732 1602 1601), (7407, .packBf 8849 5732 5731)]),
  (116, [
    (7466, .mulF1 5805 7257 1492), (7467, .movZ 5806), (7468, .packFZ 8852 5805 5806 true false),
    (7470, .add2FZ 8854 8852 8853)]),
  (118, [
    (7605, .param 19 7151 none)]),
  (119, [
    (7636, .param 17 7141 none)]),
  (121, [
    (7745, .param 19 7277 none)])]

/-- The registers forgotten at the checkpoints. -/
@[expose] def dtS : List (Nat × List Nat) := [
  (3104, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503]),
  (3112, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3120, [
    16, 439, 440, 2683, 7237, 7240]),
  (3128, [
    442, 443, 444, 1216, 2684, 2685, 2686, 2688]),
  (3136, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3144, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3152, [
    1069, 2390, 6495, 6497, 7500, 7501, 7503]),
  (3160, [
    450, 464, 7243, 7244]),
  (3168, [
    451, 452, 1062, 1072, 1218, 2535, 7239, 7241, 7242, 7244, 7502]),
  (3184, [
    453, 454, 455, 1062, 1069, 1072, 1219, 1220, 2390, 2535, 2704, 2705, 2706, 2707, 2709, 6495,
    6497, 7239, 7240, 7500, 7501, 7502, 7503, 7506]),
  (3200, [
    461, 1062, 1069, 1072, 2390, 2535, 2717, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3208, [
    1069, 2390, 6495, 6497, 7500, 7501, 7503]),
  (3216, [
    450, 451, 464, 465, 783, 1062, 1217, 1218, 2535, 7238, 7246, 7247, 7502, 7506]),
  (3224, [
    1062, 1069, 1072, 2390, 2535, 2727, 6495, 6497, 7243, 7500, 7501, 7502, 7503, 7506]),
  (3280, [
    450, 451, 464, 465, 479, 1072, 1217, 1218, 2761, 2762, 2763, 7140, 7238, 7241, 7242, 7243,
    7244, 7506]),
  (3288, [
    480, 783, 1062, 2760, 2764, 2765, 2766, 5127, 7258]),
  (3296, [
    1045, 2769, 2771, 2773, 2776]),
  (3304, [
    2535, 2777, 2779, 2780, 2781, 2782, 2784]),
  (3312, [
    2778, 2783, 2785, 2786, 2787, 2789, 2792]),
  (3320, [
    2791, 2793, 2794, 2795, 2796, 2797, 2798, 2800]),
  (3328, [
    2799, 2801, 2802, 2803, 2804, 2805, 2806, 2808]),
  (3336, [
    2807, 2809, 2810, 2811, 2812, 2813, 2814, 2816]),
  (3344, [
    2815, 2817, 2818, 2819, 2820, 2821, 2822, 2824]),
  (3352, [
    2823, 2825, 2826, 2827, 2828, 2829, 2830, 2832]),
  (3360, [
    2831, 2833, 2834, 2835, 2836, 2837, 2838, 2840]),
  (3368, [
    2775, 2790, 2839, 2841, 2842, 2843, 2844, 2845, 2846, 2847, 7247]),
  (3376, [
    1062, 1069, 1072, 2390, 2535, 2850, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3384, [
    483, 484, 485, 2851, 2852, 2853, 2854, 2855]),
  (3392, [
    2857, 2858, 2859, 2860, 2861]),
  (3400, [
    486, 487, 488, 2862, 2863, 2864, 2865, 2866, 7246]),
  (3408, [
    1227, 2772, 2867, 2869, 2870, 2872, 2873]),
  (3416, [
    489, 490, 491, 2856, 2871, 2874, 2875, 2876, 2877, 2878]),
  (3424, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 9750]),
  (3432, [
    1062, 1069, 1072, 2390, 2535, 2907, 2908, 2909, 2910, 2911, 2912, 6495, 6497, 7500, 7501,
    7502, 7503, 7506]),
  (3440, [
    2891, 2892, 2893, 2894, 2895, 2896, 2897, 2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905,
      2906]),
  (3448, [
    1062, 1069, 1072, 2390, 2535, 2944, 2945, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3456, [
    2928, 2929, 2930, 2931, 2932, 2933, 2934, 2935, 2936, 2937, 2938, 2939, 2940, 2941, 2942,
      2943]),
  (3464, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3472, [
    2962, 2963, 2964, 2965, 2966, 2967, 2968, 2969, 2970, 2971, 2972, 2973, 2974, 2975, 2976,
      2977]),
  (3480, [
    2946, 2947, 2948, 2949, 2950, 2951, 2952, 2953, 2954, 2955, 2956, 2957, 2958, 2959, 2960,
      2961]),
  (3488, [
    1062, 1069, 1072, 2390, 2535, 2999, 3000, 3001, 3002, 3003, 3004, 3005, 3006, 3007, 3008,
    3009, 3010, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3496, [
    2983, 2984, 2985, 2986, 2987, 2988, 2989, 2990, 2991, 2992, 2993, 2994, 2995, 2996, 2997,
      2998]),
  (3504, [
    786, 787, 788, 789, 1062, 1069, 1072, 2390, 2535, 3013, 3014, 6495, 6497, 7500, 7501, 7502,
    7503, 7506]),
  (3512, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3520, [
    810, 811, 812, 813, 814, 815, 1062, 1069, 1072, 2390, 2535, 3024, 3025, 3026, 6495, 6497,
    7500, 7501, 7502, 7503, 7506]),
  (3528, [
    826, 827, 1062, 1069, 1072, 2390, 2535, 3034, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3544, [
    850, 851, 852, 853, 1062, 1069, 1072, 2390, 2535, 3045, 3046, 6495, 6497, 7500, 7501, 7502,
    7503, 7506]),
  (3552, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3560, [
    874, 875, 876, 877, 878, 879, 1062, 1069, 1072, 2390, 2535, 3056, 3057, 3058, 6495, 6497,
    7500, 7501, 7502, 7503, 7506]),
  (3568, [
    890, 891, 1062, 1069, 1072, 2390, 2535, 3066, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3592, [
    482, 1069, 1072, 2390, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3600, [
    790, 791, 792, 793, 3088, 3089, 7135, 7303, 7895]),
  (3608, [
    786, 787, 788, 789, 3090, 3091, 3092, 3093, 7304, 7305, 7898, 7900]),
  (3616, [
    798, 799, 800, 801, 3094, 3095, 3096, 3097, 7306, 7307, 7902, 7904]),
  (3624, [
    794, 795, 796, 797, 3098, 3099, 3100, 3101, 7308, 7309, 7906, 7908]),
  (3632, [
    806, 807, 808, 809, 3102, 3103, 3104, 3105, 7310, 7311, 7910, 7912]),
  (3640, [
    802, 803, 804, 805, 3106, 3107, 3108, 3109, 7312, 7313, 7914, 7916]),
  (3648, [
    814, 815, 816, 817, 3110, 3111, 3112, 3113, 7314, 7315, 7918, 7920]),
  (3656, [
    810, 811, 812, 813, 3114, 3115, 3116, 3117, 7316, 7317, 7922, 7924]),
  (3664, [
    822, 823, 824, 825, 3118, 3119, 3120, 3121, 7318, 7319, 7926, 7928]),
  (3672, [
    818, 819, 820, 821, 3122, 3123, 3124, 3125, 7320, 7321, 7930, 7932]),
  (3680, [
    830, 831, 832, 833, 3126, 3127, 3128, 3129, 7322, 7323, 7934, 7936]),
  (3688, [
    826, 827, 828, 829, 3130, 3131, 3132, 3133, 7324, 7325, 7938, 7940]),
  (3696, [
    838, 839, 840, 841, 3134, 3135, 3136, 3137, 7326, 7327, 7942, 7944]),
  (3704, [
    834, 835, 836, 837, 3138, 3139, 3140, 3141, 7328, 7329, 7946, 7948]),
  (3712, [
    846, 847, 848, 849, 3142, 3143, 3144, 3145, 7330, 7331, 7950, 7952]),
  (3720, [
    842, 843, 844, 845, 3146, 3147, 3148, 3149, 7332, 7333, 7954, 7956]),
  (3728, [
    854, 855, 856, 857, 3150, 3151, 3152, 3153, 7334, 7335, 7958, 7960]),
  (3736, [
    850, 851, 852, 853, 3154, 3155, 3156, 3157, 7336, 7337, 7962, 7964]),
  (3744, [
    862, 863, 864, 865, 3158, 3159, 3160, 3161, 7338, 7339, 7966, 7968]),
  (3752, [
    858, 859, 860, 861, 3162, 3163, 3164, 3165, 7340, 7341, 7970, 7972]),
  (3760, [
    870, 871, 872, 873, 3166, 3167, 3168, 3169, 7342, 7343, 7974, 7976]),
  (3768, [
    866, 867, 868, 869, 3170, 3171, 3172, 3173, 7344, 7345, 7978, 7980]),
  (3776, [
    878, 879, 880, 881, 3174, 3175, 3176, 3177, 7346, 7347, 7982, 7984]),
  (3784, [
    874, 875, 876, 877, 3178, 3179, 3180, 3181, 7348, 7349, 7986, 7988]),
  (3792, [
    886, 887, 888, 889, 3182, 3183, 3184, 3185, 7350, 7351, 7990, 7992]),
  (3800, [
    882, 883, 884, 885, 3186, 3187, 3188, 3189, 7352, 7353, 7994, 7996]),
  (3808, [
    894, 895, 896, 897, 3190, 3191, 3192, 3193, 7354, 7355, 7998, 8000]),
  (3816, [
    890, 891, 892, 893, 3194, 3195, 3196, 3197, 7356, 7357, 8002, 8004]),
  (3824, [
    902, 903, 904, 905, 3198, 3199, 3200, 3201, 7358, 7359, 8006, 8008]),
  (3832, [
    898, 899, 900, 901, 3202, 3203, 3204, 3205, 7360, 7361, 8010, 8012]),
  (3840, [
    910, 911, 912, 913, 3206, 3207, 3208, 3209, 7362, 7363, 8014, 8016]),
  (3848, [
    906, 907, 908, 909, 3210, 3211, 3212, 3213, 7364, 7365, 8018, 8020]),
  (3856, [
    493, 1047, 1062, 2535, 3214, 3215, 3216, 3217, 7366, 8022]),
  (3864, [
    3218, 3220, 3221, 3222, 3223, 3224, 3225, 3226]),
  (3872, [
    1223, 1224, 2868, 3219, 3227, 3228, 3229, 3230, 3231, 3232, 3233, 3234]),
  (3880, [
    494, 3081, 3236, 3237, 3238, 7897]),
  (3888, [
    495, 496, 3239, 3241, 3243, 3244, 7899]),
  (3896, [
    497, 498, 3245, 3247, 3249, 3250, 3253, 7901]),
  (3904, [
    499, 500, 501, 3251, 3255, 3256, 3257, 3259, 7903]),
  (3912, [
    502, 503, 3261, 3262, 3263, 3265, 7905]),
  (3920, [
    504, 505, 3267, 3268, 3269, 3271, 3273, 7907]),
  (3928, [
    506, 507, 3274, 3275, 3277, 3279, 7909, 7911]),
  (3936, [
    508, 509, 510, 3280, 3281, 3283, 3285, 3286, 7913]),
  (3944, [
    511, 512, 3287, 3289, 3291, 3292, 7915]),
  (3952, [
    513, 514, 3293, 3295, 3297, 3298, 3301, 7917]),
  (3960, [
    515, 516, 517, 3299, 3303, 3304, 3305, 3307, 7919]),
  (3968, [
    518, 519, 3309, 3310, 3311, 3313, 7921]),
  (3976, [
    520, 521, 3315, 3316, 3317, 3319, 3321, 7923]),
  (3984, [
    522, 523, 3322, 3323, 3325, 3327, 7925, 7927]),
  (3992, [
    524, 525, 3079, 3083, 3328, 3329, 3332, 3333]),
  (4000, [
    526, 527, 3334, 3335, 3337, 3339, 7929, 7931]),
  (4008, [
    528, 529, 530, 3340, 3341, 3343, 3345, 3346, 7933]),
  (4016, [
    531, 532, 3347, 3349, 3351, 3352, 7935]),
  (4024, [
    533, 534, 3353, 3355, 3357, 3358, 3361, 7937]),
  (4032, [
    535, 536, 537, 3359, 3363, 3364, 3365, 3367, 7939]),
  (4040, [
    538, 539, 3369, 3370, 3371, 3373, 7941]),
  (4048, [
    540, 541, 3375, 3376, 3377, 3379, 3381, 7943]),
  (4056, [
    542, 543, 3382, 3383, 3385, 3387, 7945, 7947]),
  (4064, [
    544, 545, 546, 3388, 3389, 3391, 3393, 3394, 7949]),
  (4072, [
    547, 548, 3395, 3397, 3399, 3400, 7951]),
  (4080, [
    549, 550, 3401, 3403, 3405, 3406, 3409, 7953]),
  (4088, [
    551, 552, 553, 3407, 3411, 3412, 3413, 3415, 7955]),
  (4096, [
    554, 555, 3417, 3418, 3419, 3421, 7957]),
  (4104, [
    556, 557, 3082, 3085, 3423, 3424, 3425, 3428, 7959]),
  (4112, [
    558, 559, 3429, 3430, 3431, 3433, 7961]),
  (4120, [
    560, 561, 3435, 3436, 3437, 3439, 3441, 7963]),
  (4128, [
    562, 563, 3442, 3443, 3445, 3447, 7965, 7967]),
  (4136, [
    564, 565, 566, 3448, 3449, 3451, 3453, 3454, 7969]),
  (4144, [
    567, 568, 3455, 3457, 3459, 3460, 7971]),
  (4152, [
    569, 570, 3461, 3463, 3465, 3466, 3469, 7973]),
  (4160, [
    571, 572, 573, 3467, 3471, 3472, 3473, 3475, 7975]),
  (4168, [
    574, 575, 3477, 3478, 3479, 3481, 7977]),
  (4176, [
    576, 577, 3483, 3484, 3485, 3487, 3489, 7979]),
  (4184, [
    578, 579, 3490, 3491, 3493, 3495, 7981, 7983]),
  (4192, [
    580, 581, 582, 3496, 3497, 3499, 3501, 3502, 7985]),
  (4200, [
    583, 584, 3503, 3505, 3507, 3508, 7987]),
  (4208, [
    585, 586, 3509, 3511, 3513, 3514, 3517, 7989]),
  (4216, [
    587, 588, 589, 3084, 3235, 3515, 3519, 3520, 3521, 7991]),
  (4224, [
    590, 3080, 3087, 3524, 3525, 3526, 3529, 7993]),
  (4232, [
    591, 592, 593, 3527, 3531, 3532, 3533, 3535, 7995]),
  (4240, [
    594, 595, 3537, 3538, 3539, 3541, 7997]),
  (4248, [
    596, 597, 3543, 3544, 3545, 3547, 3549, 7999]),
  (4256, [
    598, 599, 3550, 3551, 3553, 3555, 8001, 8003]),
  (4264, [
    600, 601, 602, 3556, 3557, 3559, 3561, 3562, 8005]),
  (4272, [
    603, 604, 3563, 3565, 3567, 3568, 8007]),
  (4280, [
    605, 606, 3569, 3571, 3573, 3574, 3577, 8009]),
  (4288, [
    607, 608, 609, 3575, 3579, 3580, 3581, 3583, 8011]),
  (4296, [
    610, 611, 3585, 3586, 3587, 3589, 8013]),
  (4304, [
    612, 613, 3591, 3592, 3593, 3595, 3597, 8015]),
  (4312, [
    614, 615, 3598, 3599, 3601, 3603, 8017, 8019]),
  (4320, [
    616, 617, 618, 3604, 3605, 3607, 3609, 3610, 8021]),
  (4328, [
    619, 620, 3086, 3611, 3613, 3615, 3616, 8023]),
  (4336, [
    621, 3617, 3620, 3621, 3622]),
  (4344, [
    3623, 3624, 3625, 3626, 3627, 3628, 3629, 3630]),
  (4352, [
    3631, 3632, 3633, 3634, 3635, 3636, 3637, 3638]),
  (4360, [
    3639, 3640, 3641, 3642, 3643, 3644, 3645, 3646]),
  (4368, [
    3647, 3648, 3649, 3650, 3651, 3652, 3653, 3654]),
  (4376, [
    3655, 3656, 3657, 3658, 3659, 3660, 3661, 3662]),
  (4384, [
    3663, 3664, 3665, 3666, 3667, 3668, 3669, 3670]),
  (4392, [
    3671, 3672, 3673, 3674, 3675, 3676, 3677, 3678]),
  (4400, [
    1062, 1069, 1072, 2390, 2535, 3685, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4408, [
    3240, 3242, 3246, 3248, 3686, 8025, 8027, 8028, 8029]),
  (4416, [
    3252, 3254, 3258, 3260, 3264, 3266, 8030, 8031, 8032, 8033, 8034]),
  (4424, [
    3270, 3272, 3276, 3278, 3282, 3284, 8035, 8036, 8037, 8038, 8039]),
  (4432, [
    3288, 3290, 3294, 3296, 8040, 8041, 8042, 8043, 8044, 8045]),
  (4440, [
    3300, 3302, 3306, 3308, 3312, 3314, 8046, 8047, 8048, 8049, 8050]),
  (4448, [
    3318, 3320, 3324, 3326, 3330, 3331, 8051, 8052, 8053, 8054, 8055]),
  (4456, [
    3336, 3338, 3342, 3344, 8056, 8057, 8058, 8059, 8060, 8061]),
  (4464, [
    3348, 3350, 3354, 3356, 3360, 3362, 8062, 8063, 8064, 8065, 8066]),
  (4472, [
    3366, 3368, 3372, 3374, 3378, 3380, 8067, 8068, 8069, 8070, 8071]),
  (4480, [
    3384, 3386, 3390, 3392, 8072, 8073, 8074, 8075, 8076, 8077]),
  (4488, [
    3396, 3398, 3402, 3404, 3408, 3410, 8078, 8079, 8080, 8081, 8082]),
  (4496, [
    3414, 3416, 3420, 3422, 3426, 3427, 8083, 8084, 8085, 8086, 8087]),
  (4504, [
    3432, 3434, 3438, 3440, 8088, 8089, 8090, 8091, 8092, 8093]),
  (4512, [
    3444, 3446, 3450, 3452, 3456, 3458, 8094, 8095, 8096, 8097, 8098]),
  (4520, [
    3462, 3464, 3468, 3470, 3474, 3476, 8099, 8100, 8101, 8102, 8103]),
  (4528, [
    3480, 3482, 3486, 3488, 8104, 8105, 8106, 8107, 8108, 8109]),
  (4536, [
    3492, 3494, 3498, 3500, 3504, 3506, 8110, 8111, 8112, 8113, 8114]),
  (4544, [
    3510, 3512, 3516, 3518, 3522, 3523, 8115, 8116, 8117, 8118, 8119]),
  (4552, [
    3528, 3530, 3534, 3536, 8120, 8121, 8122, 8123, 8124, 8125]),
  (4560, [
    3540, 3542, 3546, 3548, 3552, 3554, 8126, 8127, 8128, 8129, 8130]),
  (4568, [
    3558, 3560, 3564, 3566, 3570, 3572, 8131, 8132, 8133, 8134, 8135]),
  (4576, [
    3576, 3578, 3582, 3584, 8136, 8137, 8138, 8139, 8140, 8141]),
  (4584, [
    3588, 3590, 3594, 3596, 3600, 3602, 8142, 8143, 8144, 8145, 8146]),
  (4592, [
    3606, 3608, 3612, 3614, 3618, 3619, 8147, 8148, 8149, 8150, 8151]),
  (4600, [
    3687, 3688, 3689, 3690, 3691, 3692, 8024, 8026, 8152, 8153]),
  (4608, [
    3693, 3694, 3695, 3696, 3697, 3698, 3699, 3700]),
  (4616, [
    3701, 3702, 3703, 3704, 3705, 3706, 3707, 3708]),
  (4624, [
    3709, 3710, 3711, 3712, 3713, 3714, 3715, 3716]),
  (4632, [
    3717, 3718, 3815, 3816, 3817, 3818]),
  (4640, [
    3819, 3820, 3821, 3822]),
  (4648, [
    3823, 3824, 3825, 3826, 3827, 3828]),
  (4656, [
    3719, 3720, 3721, 3722, 3723, 3724, 3829, 3830]),
  (4664, [
    3725, 3726, 3727, 3728, 3729, 3730, 3731, 3732]),
  (4672, [
    3733, 3734, 3735, 3736, 3737, 3738, 3739, 3740]),
  (4680, [
    3741, 3742, 3743, 3744, 3745, 3746, 3747, 3748]),
  (4688, [
    3749, 3750, 3831, 3832, 3833, 3834]),
  (4696, [
    3835, 3836, 3837, 3838]),
  (4704, [
    3839, 3840, 3841, 3842, 3843, 3844]),
  (4712, [
    3751, 3752, 3753, 3754, 3755, 3756, 3845, 3846]),
  (4720, [
    3757, 3758, 3759, 3760, 3761, 3762, 3763, 3764]),
  (4728, [
    3765, 3766, 3767, 3768, 3769, 3770, 3771, 3772]),
  (4736, [
    3773, 3774, 3775, 3776, 3777, 3778, 3779, 3780]),
  (4744, [
    3781, 3782, 3847, 3848, 3849, 3850]),
  (4752, [
    3851, 3852, 3853, 3854]),
  (4760, [
    3855, 3856, 3857, 3858, 3859, 3860]),
  (4768, [
    3783, 3784, 3785, 3786, 3787, 3788, 3861, 3862]),
  (4776, [
    3789, 3790, 3791, 3792, 3793, 3794, 3795, 3796]),
  (4784, [
    3797, 3798, 3799, 3800, 3801, 3802, 3803, 3804]),
  (4792, [
    3805, 3806, 3807, 3808, 3809, 3810, 3811, 3812]),
  (4800, [
    3813, 3814, 3863, 3864, 3865, 3866]),
  (4808, [
    3867, 3868, 3869, 3870]),
  (4816, [
    3871, 3872, 3873, 3874, 3875, 3876]),
  (4824, [
    3877, 3878, 8156, 8157, 8158, 8159, 8160, 8161]),
  (4832, [
    1062, 1069, 1072, 2390, 2535, 3879, 3880, 3881, 3882, 3883, 3884, 3885, 3886, 3887, 3888,
    3889, 3890, 3891, 3892, 3893, 3894, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 8165, 8166,
    8167, 8168, 8169]),
  (4840, [
    1062, 1069, 1072, 2390, 2535, 3895, 3896, 3897, 3898, 3899, 3900, 3901, 3902, 3903, 3904,
    3905, 3906, 3907, 3908, 3909, 3910, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 8174, 8175,
    8176, 8177]),
  (4848, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4864, [
    623, 624, 625, 1062, 1069, 1072, 2390, 3944, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4872, [
    623, 624, 626, 1049, 1062, 1069, 1072, 2390, 2535, 3944, 3950, 6495, 6497, 7500, 7501, 7502,
    7503, 7506]),
  (4880, [
    1069, 1072, 1231, 1232, 1233, 1234, 1235, 1236, 2390, 6495, 6497, 7500, 7501, 7502, 7503,
    7506, 9753]),
  (4888, [
    1237, 1238, 1239, 1240, 1241, 1242, 1243, 1244, 1245, 1246, 8188, 8189, 8190, 8192, 8194,
      8196]),
  (4896, [
    1247, 1248, 1249, 1250, 1251, 1252, 1253, 1254, 8191, 8193, 8195, 8197, 8198, 8200, 8202,
      8204]),
  (4904, [
    1255, 1256, 1257, 1258, 1259, 1260, 1261, 1262, 8199, 8201, 8203, 8205, 8206, 8208, 8210,
      8212]),
  (4912, [
    1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 8207, 8209, 8211, 8213, 8214, 8216, 8218,
      8220]),
  (4920, [
    1271, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 8215, 8217, 8219, 8221, 8222, 8224, 8226,
      8228]),
  (4928, [
    1279, 1280, 1281, 1282, 1283, 1284, 1285, 1286, 8223, 8225, 8227, 8229, 8230, 8232, 8234,
      8236]),
  (4936, [
    1287, 1288, 1289, 1290, 1291, 1292, 1293, 1294, 8231, 8233, 8235, 8237, 8238, 8240, 8242,
      8244]),
  (4944, [
    1295, 1296, 1297, 1298, 1299, 1300, 1301, 1302, 8239, 8241, 8243, 8245, 8246, 8248, 8250,
      8252]),
  (4952, [
    1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 8247, 8249, 8251, 8253, 8254, 8256, 8258,
      8260]),
  (4960, [
    1311, 1312, 1313, 1314, 1315, 1316, 1317, 1318, 8255, 8257, 8259, 8261, 8262, 8264, 8266,
      8268]),
  (4968, [
    1319, 1320, 1321, 1322, 1323, 1324, 1325, 1326, 8263, 8265, 8267, 8269, 8270, 8272, 8274,
      8276]),
  (4976, [
    1327, 1328, 1329, 1330, 1331, 1332, 1333, 1334, 8271, 8273, 8275, 8277, 8278, 8280, 8282,
      8284]),
  (4984, [
    1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342, 8279, 8281, 8283, 8285, 8286, 8288, 8290,
      8292]),
  (4992, [
    1343, 1344, 1345, 1346, 1347, 1348, 1349, 1350, 8287, 8289, 8291, 8293, 8294, 8296, 8298,
      8300]),
  (5000, [
    1351, 1352, 1353, 1354, 1355, 1356, 1357, 1358, 8295, 8297, 8299, 8301, 8302, 8304, 8306,
      8308]),
  (5008, [
    1228, 3952, 3953, 3954, 8303, 8305, 8307, 8309, 8310, 8311, 8312, 8313, 8314]),
  (5016, [
    1225, 3955, 3957, 3958, 3959, 3961]),
  (5032, [
    627, 628, 629, 630, 642, 1226, 1360, 3956, 3960, 3962, 3963, 7256]),
  (5040, [
    1062, 3966, 3968, 3969, 3971, 3972]),
  (5048, [
    3970, 3973, 3974, 3975]),
  (5056, [
    3979, 3980, 3981, 3982, 3983, 3984, 3985, 3986]),
  (5064, [
    3987, 3988, 3989, 3990, 3991, 3992, 3993, 3994]),
  (5072, [
    3995, 3996, 3997, 3998, 3999, 4000, 4001, 4002]),
  (5080, [
    4003, 4004, 4005, 4006, 4007, 4008, 4009, 4010]),
  (5088, [
    4011, 4012, 4013, 4014, 4015, 4016, 4017, 4018]),
  (5096, [
    4019, 4020, 4021, 4022, 4023, 4024, 4025, 4026]),
  (5104, [
    3967, 3978, 4027, 4028, 4029, 4030, 4031, 4032, 4033, 4034, 4035]),
  (5120, [
    1062, 1069, 1072, 2390, 2535, 4056, 4057, 4058, 4059, 4060, 4061, 4062, 4063, 4064, 4065,
    4066, 4067, 4068, 4069, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5128, [
    4040, 4041, 4042, 4043, 4044, 4045, 4046, 4047, 4048, 4049, 4050, 4051, 4052, 4053, 4054,
      4055]),
  (5136, [
    1062, 1069, 1072, 2390, 2535, 4090, 4091, 4092, 4093, 4094, 4095, 4096, 4097, 4098, 4099,
    4100, 4101, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5144, [
    4074, 4075, 4076, 4077, 4078, 4079, 4080, 4081, 4082, 4083, 4084, 4085, 4086, 4087, 4088,
      4089]),
  (5152, [
    1062, 1069, 1072, 2390, 2535, 4124, 4125, 4126, 4127, 4128, 4129, 4130, 4131, 4132, 4133,
    6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5160, [
    4108, 4109, 4110, 4111, 4112, 4113, 4114, 4115, 4116, 4117, 4118, 4119, 4120, 4121, 4122,
      4123]),
  (5168, [
    1062, 1069, 1072, 2390, 2535, 4158, 4159, 4160, 4161, 4162, 4163, 4164, 4165, 6495, 6497,
    7500, 7501, 7502, 7503, 7506]),
  (5176, [
    4142, 4143, 4144, 4145, 4146, 4147, 4148, 4149, 4150, 4151, 4152, 4153, 4154, 4155, 4156,
      4157]),
  (5184, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 9755]),
  (5192, [
    914, 915, 916, 917, 1062, 1069, 1072, 2390, 2535, 4173, 4174, 6495, 6497, 7500, 7501, 7502,
    7503, 7506]),
  (5200, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5208, [
    938, 939, 940, 941, 942, 943, 1062, 1069, 1072, 2390, 2535, 4184, 4185, 4186, 6495, 6497,
    7500, 7501, 7502, 7503, 7506]),
  (5216, [
    954, 955, 1062, 1069, 1072, 2390, 2535, 4194, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5232, [
    978, 979, 980, 981, 1062, 1069, 1072, 2390, 2535, 4205, 4206, 6495, 6497, 7500, 7501, 7502,
    7503, 7506]),
  (5240, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5248, [
    1002, 1003, 1004, 1005, 1006, 1007, 1062, 1069, 1072, 2390, 2535, 4216, 4217, 4218, 6495,
    6497, 7500, 7501, 7502, 7503, 7506]),
  (5256, [
    1018, 1019, 1062, 1069, 1072, 2390, 2535, 4226, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5280, [
    632, 921, 1069, 1072, 2390, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5288, [
    917, 918, 919, 920, 4239, 4240, 4241, 4242, 7367, 7368, 8316, 8318]),
  (5296, [
    914, 915, 916, 929, 4243, 4244, 4245, 4246, 7369, 7370, 8320, 8322]),
  (5304, [
    925, 926, 927, 928, 4247, 4248, 4249, 4250, 7371, 7372, 8324, 8326]),
  (5312, [
    922, 923, 924, 937, 4251, 4252, 4253, 4254, 7373, 7374, 8328, 8330]),
  (5320, [
    933, 934, 935, 936, 4255, 4256, 4257, 4258, 7375, 7376, 8332, 8334]),
  (5328, [
    930, 931, 932, 945, 4259, 4260, 4261, 4262, 7377, 7378, 8336, 8338]),
  (5336, [
    941, 942, 943, 944, 4263, 4264, 4265, 4266, 7379, 7380, 8340, 8342]),
  (5344, [
    938, 939, 940, 953, 4267, 4268, 4269, 4270, 7381, 7382, 8344, 8346]),
  (5352, [
    949, 950, 951, 952, 4271, 4272, 4273, 4274, 7383, 7384, 8348, 8350]),
  (5360, [
    946, 947, 948, 961, 4275, 4276, 4277, 4278, 7385, 7386, 8352, 8354]),
  (5368, [
    957, 958, 959, 960, 4279, 4280, 4281, 4282, 7387, 7388, 8356, 8358]),
  (5376, [
    954, 955, 956, 969, 4283, 4284, 4285, 4286, 7389, 7390, 8360, 8362]),
  (5384, [
    965, 966, 967, 968, 4287, 4288, 4289, 4290, 7391, 7392, 8364, 8366]),
  (5392, [
    962, 963, 964, 977, 4291, 4292, 4293, 4294, 7393, 7394, 8368, 8370]),
  (5400, [
    973, 974, 975, 976, 4295, 4296, 4297, 4298, 7395, 7396, 8372, 8374]),
  (5408, [
    970, 971, 972, 985, 4299, 4300, 4301, 4302, 7397, 7398, 8376, 8378]),
  (5416, [
    981, 982, 983, 984, 4303, 4304, 4305, 4306, 7399, 7400, 8380, 8382]),
  (5424, [
    978, 979, 980, 993, 4307, 4308, 4309, 4310, 7401, 7402, 8384, 8386]),
  (5432, [
    989, 990, 991, 992, 4311, 4312, 4313, 4314, 7403, 7404, 8388, 8390]),
  (5440, [
    986, 987, 988, 1001, 4315, 4316, 4317, 4318, 7405, 7406, 8392, 8394]),
  (5448, [
    997, 998, 999, 1000, 4319, 4320, 4321, 4322, 7407, 7408, 8396, 8398]),
  (5456, [
    994, 995, 996, 1009, 4323, 4324, 4325, 4326, 7409, 7410, 8400, 8402]),
  (5464, [
    1005, 1006, 1007, 1008, 4327, 4328, 4329, 4330, 7411, 7412, 8404, 8406]),
  (5472, [
    1002, 1003, 1004, 1017, 4331, 4332, 4333, 4334, 7413, 7414, 8408, 8410]),
  (5480, [
    1013, 1014, 1015, 1016, 4335, 4336, 4337, 4338, 7415, 7416, 8412, 8414]),
  (5488, [
    1010, 1011, 1012, 1025, 4339, 4340, 4341, 4342, 7417, 7418, 8416, 8418]),
  (5496, [
    1021, 1022, 1023, 1024, 4343, 4344, 4345, 4346, 7419, 7420, 8420, 8422]),
  (5504, [
    1018, 1019, 1020, 1033, 4347, 4348, 4349, 4350, 7421, 7422, 8424, 8426]),
  (5512, [
    1029, 1030, 1031, 1032, 4351, 4352, 4353, 4354, 7423, 7424, 8428, 8430]),
  (5520, [
    1026, 1027, 1028, 1041, 4355, 4356, 4357, 4358, 7425, 7426, 8432, 8434]),
  (5528, [
    1037, 1038, 1039, 1040, 4359, 4360, 4361, 4362, 7427, 7428, 8436, 8438]),
  (5536, [
    1034, 1035, 1036, 4363, 4364, 4365, 4366, 7429, 7430, 8440, 8442]),
  (5544, [
    4367, 4368, 4370, 4371, 4373, 4374, 4376, 4377]),
  (5552, [
    4369, 4372, 4375, 4378, 4379, 4380, 4382, 4383, 4385, 4386, 4388, 4389]),
  (5560, [
    4381, 4384, 4387, 4390, 4391, 4392, 4394, 4395, 4397, 4398, 4400, 4401]),
  (5568, [
    4393, 4396, 4399, 4402, 4403, 4404, 4406, 4407, 4409, 4410, 4412, 4413]),
  (5576, [
    4405, 4408, 4411, 4414, 4415, 4416, 4418, 4419, 4421, 4422, 4424, 4425]),
  (5584, [
    4417, 4420, 4423, 4426, 4427, 4428, 4430, 4431, 4433, 4434, 4436, 4437]),
  (5592, [
    4429, 4432, 4435, 4438, 4439, 4440, 4442, 4443, 4445, 4446, 4448, 4449]),
  (5600, [
    4441, 4444, 4447, 4450, 4451, 4452, 4454, 4455, 4457, 4458, 4460, 4461]),
  (5608, [
    4453, 4456, 4459, 4462, 4463, 4464, 4466, 4467, 4469, 4470, 4472, 4473]),
  (5616, [
    4465, 4468, 4471, 4474, 4475, 4476, 4478, 4479, 4481, 4482, 4484, 4485]),
  (5624, [
    4477, 4480, 4483, 4486, 4487, 4488, 4490, 4491, 4493, 4494, 4496, 4497]),
  (5632, [
    4489, 4492, 4495, 4498, 4499, 4500, 4502, 4503, 4505, 4506, 4508, 4509]),
  (5640, [
    4501, 4504, 4507, 4510, 4511, 4512, 4514, 4515, 4517, 4518, 4520, 4521]),
  (5648, [
    4513, 4516, 4519, 4522, 4523, 4524, 4526, 4527, 4529, 4530, 4532, 4533]),
  (5656, [
    4525, 4528, 4531, 4534, 4535, 4536, 4538, 4539, 4541, 4542, 4544, 4545]),
  (5664, [
    4537, 4540, 4543, 4546, 4547, 4548, 4550, 4551, 4553, 4554, 4556, 4557]),
  (5680, [
    635, 636, 1062, 4549, 4552, 4555, 4558, 4559, 4560, 4561, 4562, 4563, 4564, 4566, 4567, 4568,
    7251]),
  (5688, [
    1062, 1069, 1072, 2390, 2535, 4565, 4572, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 8317]),
  (5696, [
    8319, 8321, 8323, 8325, 8446, 8447, 8448, 8449]),
  (5704, [
    8327, 8329, 8331, 8333, 8450, 8451, 8452, 8453]),
  (5712, [
    8335, 8337, 8339, 8341, 8454, 8455, 8456, 8457]),
  (5720, [
    8343, 8345, 8347, 8349, 8458, 8459, 8460, 8461]),
  (5728, [
    8351, 8353, 8355, 8357, 8462, 8463, 8464, 8465]),
  (5736, [
    8359, 8361, 8363, 8365, 8466, 8467, 8468, 8469]),
  (5744, [
    8367, 8369, 8371, 8373, 8470, 8471, 8472, 8473]),
  (5752, [
    8375, 8377, 8379, 8381, 8474, 8475, 8476, 8477]),
  (5760, [
    8383, 8385, 8387, 8389, 8478, 8479, 8480, 8481]),
  (5768, [
    8391, 8393, 8395, 8397, 8482, 8483, 8484, 8485]),
  (5776, [
    8399, 8401, 8403, 8405, 8486, 8487, 8488, 8489]),
  (5784, [
    8407, 8409, 8411, 8413, 8490, 8491, 8492, 8493]),
  (5792, [
    8415, 8417, 8419, 8421, 8494, 8495, 8496, 8497]),
  (5800, [
    8423, 8425, 8427, 8429, 8498, 8499, 8500, 8501]),
  (5808, [
    8431, 8433, 8435, 8437, 8502, 8503, 8504, 8505]),
  (5816, [
    634, 8439, 8441, 8443, 8444, 8445, 8506, 8507, 8508, 8509]),
  (5824, [
    1363, 1364, 1365, 1366, 1367, 1368, 1369, 1370]),
  (5832, [
    1371, 1372, 1373, 1374, 1375, 1376, 1377, 1378]),
  (5840, [
    1379, 1380, 1381, 1382, 1383, 1384, 1385, 1386]),
  (5848, [
    1387, 1388, 1389, 1390, 1391, 1392, 1393, 1394]),
  (5856, [
    1475, 1476, 1477, 1478, 1479, 1480, 1481, 1482, 1483, 1484, 1485, 1486, 1487, 1488, 1489,
      1490]),
  (5864, [
    1459, 1460, 1461, 1462, 1463, 1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473,
      1474]),
  (5872, [
    4589, 4590, 4591, 4592, 4593, 4594, 4595, 4596, 4597, 4598, 4599, 4600, 4601, 4602, 4603,
      4604]),
  (5880, [
    4573, 4574, 4575, 4576, 4577, 4578, 4579, 4580, 4581, 4582, 4583, 4584, 4585, 4586, 4587,
      4588]),
  (5888, [
    1395, 1396, 1397, 1398, 1399, 1400, 4605, 4606, 4607, 4608]),
  (5896, [
    1401, 1402, 1403, 1404, 1405, 4609, 4610, 4611, 4612, 4613, 4614]),
  (5904, [
    1406, 1407, 1408, 1409, 1410, 4615, 4616, 4617, 4618, 4619, 4620]),
  (5912, [
    1411, 1412, 1413, 1414, 1415, 1416, 4621, 4622, 4623, 4624]),
  (5920, [
    1417, 1418, 1419, 1420, 1421, 4625, 4626, 4627, 4628, 4629, 4630]),
  (5928, [
    1422, 1423, 1424, 1425, 1426, 4631, 4632, 4633, 4634, 4635, 4636]),
  (5936, [
    1427, 1428, 1429, 1430, 1431, 1432, 4637, 4638, 4639, 4640]),
  (5944, [
    1433, 1434, 1435, 1436, 1437, 4641, 4642, 4643, 4644, 4645, 4646]),
  (5952, [
    1438, 1439, 1440, 1441, 1442, 4647, 4648, 4649, 4650, 4651, 4652]),
  (5960, [
    1443, 1444, 1445, 1446, 1447, 1448, 4653, 4654, 4655, 4656]),
  (5968, [
    1449, 1450, 1451, 1452, 1453, 4657, 4658, 4659, 4660, 4661, 4662]),
  (5984, [
    634, 1363, 1364, 1365, 1366, 1367, 1368, 1369, 8439, 8441, 8443, 8444, 8445, 8506, 8507, 8508,
    8509]),
  (5992, [
    1370, 1371, 1372, 1373, 1374, 1375, 1376, 1377]),
  (6000, [
    1378, 1379, 1380, 1381, 1382, 1383, 1384, 1385]),
  (6008, [
    1386, 1387, 1388, 1389, 1390, 1391, 1392, 1393]),
  (6016, [
    1394, 1477, 1478, 1479, 1480, 1481, 1482, 1483, 1484, 1485, 1486, 1487, 1488, 1489, 1490]),
  (6024, [
    1461, 1462, 1463, 1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474, 1475,
      1476]),
  (6032, [
    1459, 1460, 4733, 4734, 4735, 4736, 4737, 4738, 4739, 4740, 4741, 4742, 4743, 4744, 4745,
      4746]),
  (6040, [
    4717, 4718, 4719, 4720, 4721, 4722, 4723, 4724, 4725, 4726, 4727, 4728, 4729, 4730, 4731,
      4732]),
  (6048, [
    1395, 1396, 1397, 1398, 1399, 4715, 4716, 4747, 4748, 4749, 4750]),
  (6056, [
    1400, 1401, 1402, 1403, 1404, 4751, 4752, 4753, 4754, 4755, 4756]),
  (6112, [
    1405, 1406, 1407, 1408, 1409, 1410, 4668, 4671, 4757, 4758, 4761, 4762, 4763, 4764, 4765]),
  (6120, [
    1411, 1412, 1413, 1414, 1415, 4674, 4677, 4768, 4769, 4770, 4771]),
  (6128, [
    1416, 1417, 1418, 1419, 1420, 4772, 4773, 4774, 4775, 4776, 4777]),
  (6152, [
    1421, 1422, 1423, 1424, 4778, 4779]),
  (6176, [
    1425, 1426, 1427, 4680, 4683, 4686, 4689]),
  (6184, [
    1428, 1429, 1430, 1431, 1432, 4784, 4785, 4786, 4787, 4788, 4789]),
  (6192, [
    1433, 1434, 1435, 1436, 1437, 1438, 4790, 4791, 4792, 4793]),
  (6240, [
    1439, 1440, 1441, 1442, 1443, 1444, 4692, 4695, 4698, 4701, 4794, 4795, 4800, 4801]),
  (6248, [
    1445, 1446, 1447, 1448, 1449, 1450, 4802, 4803, 4804, 4805]),
  (6304, [
    1451, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 4663, 4664, 4665, 4666, 4667, 4704, 4707,
    4710, 4806, 4807, 4808, 4809, 4810, 4811, 4816, 4817, 4818, 4819, 8511, 8515, 8516, 8518,
      8520]),
  (6312, [
    4820, 4821, 4822, 4823, 4824, 4825, 4826, 9557, 9558]),
  (6320, [
    4829, 4830, 4833, 4834, 4837, 4838, 9559, 9560]),
  (6328, [
    4841, 4842, 4845, 4846, 4849, 9561, 9562, 9563]),
  (6336, [
    4850, 4853, 4854, 4857, 4858, 9564, 9565, 9566]),
  (6344, [
    4861, 4862, 4865, 4866, 4869, 4870, 9567, 9568]),
  (6352, [
    4873, 4874, 4877, 4878, 4881, 9569, 9570, 9571]),
  (6360, [
    4882, 4885, 4886, 4889, 4890, 9572]),
  (6368, [
    4891, 4892, 4893, 4894, 4895, 4896]),
  (6376, [
    4897, 4898, 4899, 4900]),
  (6384, [
    4901, 4902, 4903, 4904, 4907, 4908, 9556]),
  (6392, [
    4906, 4909, 4910, 4911, 4912, 4913, 4914, 4915, 4916, 4917]),
  (6400, [
    4918, 4919, 4920, 4921, 4922, 4923, 4924, 4925, 4926, 4927]),
  (6408, [
    4928, 4929, 4930, 4931, 4932, 4933, 4934, 4935]),
  (6416, [
    4936, 4937, 4938, 4939, 4940, 4941, 4942, 4943, 4944, 4945]),
  (6424, [
    4946, 4947, 4948, 4949, 4950, 4951, 4952, 4953, 4955, 4956]),
  (6432, [
    4954, 4957, 4958, 4959, 4960, 4961, 4962, 4963, 4964, 4965]),
  (6440, [
    4966, 4967, 4968, 4969, 4970, 4971, 4972, 4973, 4974, 4975]),
  (6448, [
    4976, 4977, 4978, 4979, 4980, 4981, 4982, 4983]),
  (6456, [
    4984, 4985, 4986, 4987, 4988, 4989, 4990, 4991, 4992, 4993]),
  (6464, [
    4994, 4995, 4996, 4997, 4998, 4999, 5000, 5001, 5003, 5004]),
  (6472, [
    5002, 5005, 5006, 5007, 5008, 5009, 5010, 5011, 5012, 5013]),
  (6480, [
    5014, 5015, 5016, 5017, 5018, 5019, 5020, 5021, 5022, 5023]),
  (6488, [
    5024, 5025, 5026, 5027, 5028, 5029, 5030, 5031]),
  (6496, [
    5032, 5033, 5034, 5035, 5036, 5037, 5038, 5039, 5040, 5041]),
  (6504, [
    5042, 5043, 5044, 5045, 5046, 5047, 8599, 8600, 8601, 8602]),
  (6512, [
    1062, 1069, 1072, 2390, 2535, 5048, 5049, 5050, 5051, 5052, 5053, 5054, 5055, 5056, 5057,
    5058, 5059, 5060, 5061, 5062, 5063, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 8592, 8593,
      8594]),
  (6520, [
    1062, 1069, 1072, 2390, 2535, 5064, 5065, 5066, 5067, 5068, 5069, 5070, 5071, 5072, 5073,
    5074, 5075, 5076, 5077, 5078, 5079, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 8585, 8586]),
  (6528, [
    1062, 1069, 1072, 2390, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6536, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 8576, 8577, 8578]),
  (6568, [
    1069, 1072, 1362, 2390, 5122, 5123, 6495, 6497, 7257, 7500, 7501, 7502, 7503, 7506, 8605,
    8606, 9573, 9574, 9575, 9577, 9578, 9579, 9820]),
  (6576, [
    8607, 8608, 8609, 8610, 8611, 8612, 8613, 9576, 9580, 9581, 9582, 9583, 9584, 9585, 9586,
      9587]),
  (6584, [
    8614, 8615, 8616, 8617, 8618, 8619, 8620, 8621, 9588, 9589, 9590, 9591, 9592, 9593, 9594,
      9595]),
  (6592, [
    8622, 8623, 8624, 8625, 8626, 8627, 8628, 8629, 9596, 9597, 9598, 9599, 9600, 9601, 9602,
      9603]),
  (6600, [
    8630, 8631, 8632, 8633, 8634, 8635, 8636, 8637, 9541, 9542, 9543, 9544, 9545, 9546, 9547,
      9604]),
  (6608, [
    8638, 8639, 8640, 8641, 8642, 8643, 8644, 8645, 9548, 9549, 9550, 9551, 9552, 9553, 9554,
      9555]),
  (6616, [
    4827, 4828, 4831, 4832, 4835, 4836, 4905, 7252, 8646, 8647, 8648, 8649, 8650, 8652, 8654,
      8656]),
  (6624, [
    4839, 4840, 4843, 4844, 4847, 4848, 4851, 4852, 8651, 8653, 8655, 8657, 8658, 8660, 8662,
      8664]),
  (6632, [
    4855, 4856, 4859, 4860, 4863, 4864, 4867, 4868, 8659, 8661, 8663, 8665, 8666, 8668, 8670,
      8672]),
  (6640, [
    4871, 4872, 4875, 4876, 4879, 4880, 4883, 4884, 8667, 8669, 8671, 8673, 8674, 8676, 8678,
      8680]),
  (6648, [
    4887, 4888, 5124, 5125, 8675, 8677, 8679, 8681, 8682, 8683, 8684, 8685, 8686]),
  (6664, [
    627, 628, 629, 630, 642, 643, 651, 1062, 1226, 1229, 1359, 1360, 1361, 1491, 3956, 3960, 3962,
    3963, 7132, 7248, 7249, 7250, 7251, 7256, 7896]),
  (6672, [
    5178, 5179, 5180, 5181, 5182, 5183, 5184, 5185]),
  (6680, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6688, [
    5204, 5205, 5206, 5207, 5208, 5209, 5210, 5211, 5212, 5213, 5214, 5215, 5216, 5217, 5218,
      5219]),
  (6704, [
    1062, 1069, 1072, 2390, 2535, 5238, 5239, 5240, 5241, 5242, 5243, 5244, 5245, 5246, 5247,
    5248, 5249, 5250, 5251, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6712, [
    5222, 5223, 5224, 5225, 5226, 5227, 5228, 5229, 5230, 5231, 5232, 5233, 5234, 5235, 5236,
      5237]),
  (6720, [
    1062, 1069, 1072, 2390, 2535, 5272, 5273, 5274, 5275, 5276, 5277, 5278, 5279, 5280, 5281,
    5282, 5283, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6728, [
    5256, 5257, 5258, 5259, 5260, 5261, 5262, 5263, 5264, 5265, 5266, 5267, 5268, 5269, 5270,
      5271]),
  (6736, [
    1062, 1069, 1072, 2390, 5306, 5307, 5308, 5309, 5310, 5311, 5312, 5313, 5314, 5315, 6495,
    6497, 7500, 7501, 7502, 7503, 7506]),
  (6744, [
    5290, 5291, 5292, 5293, 5294, 5295, 5296, 5297, 5298, 5299, 5300, 5301, 5302, 5303, 5304,
      5305]),
  (6752, [
    5284, 5285, 5286, 5287, 5288, 5289, 5316, 5317, 5319, 5320]),
  (6760, [
    5318, 5321, 5322, 5323, 5325, 5326, 5328, 5329, 5331, 5332]),
  (6768, [
    5324, 5327, 5330, 5333, 5334, 5335, 5337, 5338, 5340, 5341, 5343, 5344]),
  (6776, [
    5336, 5339, 5342, 5345, 5346, 5347, 5349, 5350, 5352, 5353, 5355, 5356]),
  (6784, [
    5348, 5351, 5354, 5357, 5358, 5359, 5361, 5362, 5364, 5365, 5367, 5368]),
  (6792, [
    5360, 5363, 5366, 5369, 5370, 5371, 5373, 5374, 5376, 5377, 5379, 5380]),
  (6800, [
    5372, 5375, 5378, 5381, 5382, 5383, 5385, 5386, 5388, 5389, 5391, 5392]),
  (6808, [
    5384, 5387, 5390, 5393, 5394, 5395, 5397, 5398, 5400, 5401, 5403, 5404]),
  (6816, [
    5396, 5399, 5402, 5405, 5406, 5407, 5409, 5410, 5412, 5413, 5415, 5416]),
  (6824, [
    5408, 5411, 5414, 5417, 5418, 5419, 5421, 5422, 5424, 5425, 5427, 5428]),
  (6832, [
    5420, 5423, 5426, 5429, 5430, 5431, 5433, 5434, 5436, 5437, 5439, 5440]),
  (6840, [
    5432, 5435, 5438, 5441, 5442, 5443, 5445, 5446, 5448, 5449, 5451, 5452]),
  (6848, [
    5444, 5447, 5450, 5453, 5454, 5455, 5457, 5458, 5460, 5461, 5463, 5464]),
  (6856, [
    5456, 5459, 5462, 5465, 5466, 5467, 5469, 5470, 5472, 5473, 5475, 5476]),
  (6864, [
    5468, 5471, 5474, 5477, 5478, 5479, 5481, 5482, 5484, 5485, 5487, 5488]),
  (6872, [
    5480, 5483, 5486, 5489, 5490, 5491, 5493, 5494, 5496, 5497, 5499, 5500]),
  (6888, [
    645, 646, 5176, 5177, 5492, 5495, 5498, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509,
    5510, 5511, 5512, 5513, 5515, 7255]),
  (6896, [
    1062, 1069, 1072, 2390, 2535, 5514, 5519, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 8690,
      8693]),
  (6904, [
    7431, 8687, 8688, 8689, 8694, 8695, 8696, 8697]),
  (6912, [
    7432, 7433, 7434, 7435, 8698, 8699, 8700, 8701]),
  (6920, [
    7436, 7437, 7438, 7439, 8702, 8703, 8704, 8705]),
  (6928, [
    7440, 7441, 7442, 7443, 8706, 8707, 8708, 8709]),
  (6936, [
    7444, 7445, 7446, 7447, 8710, 8711, 8712, 8713]),
  (6944, [
    7448, 7449, 7450, 7451, 8714, 8715, 8716, 8717]),
  (6952, [
    7452, 7453, 7454, 7455, 8718, 8719, 8720, 8721]),
  (6960, [
    7456, 7457, 7458, 7459, 8722, 8723, 8724, 8725]),
  (6968, [
    7460, 7461, 7462, 7463, 8726, 8727, 8728, 8729]),
  (6976, [
    7464, 7465, 7466, 7467, 8730, 8731, 8732, 8733]),
  (6984, [
    7468, 7469, 7470, 7471, 8734, 8735, 8736, 8737]),
  (6992, [
    7472, 7473, 7474, 7475, 8738, 8739, 8740, 8741]),
  (7000, [
    7476, 7477, 7478, 7479, 8742, 8743, 8744, 8745]),
  (7008, [
    7480, 7481, 7482, 7483, 8746, 8747, 8748, 8749]),
  (7016, [
    7484, 7485, 7486, 7487, 8750, 8751, 8752, 8753]),
  (7024, [
    5520, 5521, 7488, 7489, 7490, 8691, 8754, 8755, 8756]),
  (7032, [
    5522, 5523, 5524, 5525, 5526, 5527, 5528, 5529]),
  (7040, [
    5530, 5531, 5532, 5533, 5534, 5535, 5536, 5537]),
  (7048, [
    5538, 5539, 5540, 5541, 5542, 5543, 5544, 5545]),
  (7056, [
    5546, 5547, 5548, 5549, 5550, 5551]),
  (7064, [
    5648, 5649, 5650, 5651, 5652, 5653]),
  (7072, [
    5654, 5655, 5656, 5657, 5658, 5659]),
  (7080, [
    5552, 5553, 5660, 5661, 5662, 5663]),
  (7088, [
    5554, 5555, 5556, 5557, 5558, 5559, 5560, 5561]),
  (7144, [
    5562, 5563, 5564, 5565, 5566, 5567, 5568, 5569, 5666, 5667, 5668, 5669, 5670]),
  (7152, [
    5570, 5571, 5572, 5573, 5574, 5575, 5576, 5577]),
  (7200, [
    5578, 5579, 5580, 5581, 5582, 5583, 5677, 5678]),
  (7208, [
    5679, 5680, 5681, 5682, 5683, 5684]),
  (7216, [
    5685, 5686, 5687, 5688]),
  (7224, [
    5584, 5585, 5586, 5587, 5689, 5690, 5691, 5692]),
  (7232, [
    5588, 5589, 5590, 5591, 5592, 5593, 5594, 5595]),
  (7280, [
    5596, 5597, 5598, 5599, 5600, 5601, 5602, 5603, 5604, 5605]),
  (7328, [
    5606, 5607, 5608, 5609, 5610, 5611, 5612, 5613, 5614, 5615, 8766, 8770, 8771, 8773, 8775]),
  (7336, [
    5701, 5702, 5703, 5704]),
  (7344, [
    5705, 5706, 5707, 5708, 5709, 5710]),
  (7352, [
    5711, 5712, 5713, 5714, 5715, 5716]),
  (7360, [
    5616, 5617, 5618, 5619, 5620, 5621, 5622, 5623]),
  (7368, [
    5624, 5625, 5626, 5627, 5628, 5629, 5630, 5631]),
  (7376, [
    5632, 5633, 5634, 5635, 5636, 5637, 5638, 5639]),
  (7384, [
    5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647]),
  (7392, [
    5717, 5718, 5719, 5720]),
  (7400, [
    5721, 5722, 5723, 5724, 5725, 5726]),
  (7408, [
    5727, 5728, 5729, 5730, 5731, 5732]),
  (7424, [
    1062, 1069, 1072, 2390, 2535, 5733, 5734, 5735, 5736, 5737, 5738, 5739, 5740, 5741, 5742,
    5743, 5744, 5745, 5746, 5747, 5748, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 8798, 8799,
    8801, 8802, 8803, 8804, 8805]),
  (7432, [
    1062, 1069, 1072, 2390, 2535, 5749, 5750, 5751, 5752, 5753, 5754, 5755, 5756, 5757, 5758,
    5759, 5760, 5761, 5762, 5763, 5764, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 8834, 8835,
    8838, 8839, 8840, 8841]),
  (7440, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 8848, 8849]),
  (7456, [
    647, 648, 649, 1056, 1062, 1069, 1072, 2390, 2535, 5798, 5799, 5800, 6495, 6497, 7500, 7501,
    7502, 7503, 7506]),
  (7472, [
    1069, 1072, 1492, 1493, 1494, 1495, 1496, 2390, 5805, 5806, 6495, 6497, 7257, 7500, 7501,
    7502, 7503, 7506, 8852, 8853, 9886]),
  (7480, [
    1497, 1498, 1499, 1500, 1501, 1502, 1503, 1504, 1505, 1506, 8854, 8855, 8856, 8858, 8860,
      8862]),
  (7488, [
    1507, 1508, 1509, 1510, 1511, 1512, 1513, 1514, 8857, 8859, 8861, 8863, 8864, 8866, 8868,
      8870]),
  (7496, [
    1515, 1516, 1517, 1518, 1519, 1520, 1521, 1522, 8865, 8867, 8869, 8871, 8872, 8874, 8876,
      8878]),
  (7504, [
    1523, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 8873, 8875, 8877, 8879, 8880, 8882, 8884,
      8886]),
  (7512, [
    1531, 1532, 1533, 1534, 1535, 1536, 5128, 5131, 8881, 8883, 8885, 8887, 8888, 8890, 8892,
      8894]),
  (7520, [
    1537, 1538, 1539, 1540, 1541, 1542, 5134, 5137, 8889, 8891, 8893, 8895, 8896, 8898, 8900,
      8902]),
  (7528, [
    1543, 1544, 1545, 1546, 1547, 1548, 5140, 5143, 8897, 8899, 8901, 8903, 8904, 8906, 8908,
      8910]),
  (7536, [
    1549, 1550, 1551, 1552, 1553, 1554, 5146, 5149, 8905, 8907, 8909, 8911, 8912, 8914, 8916,
      8918]),
  (7544, [
    1555, 1556, 1557, 1558, 1559, 1560, 5152, 5155, 8913, 8915, 8917, 8919, 8920, 8922, 8924,
      8926]),
  (7552, [
    1561, 1562, 1563, 1564, 1565, 1566, 5158, 5161, 8921, 8923, 8925, 8927, 8928, 8930, 8932,
      8934]),
  (7560, [
    1567, 1568, 1569, 1570, 1571, 1572, 5164, 5167, 8929, 8931, 8933, 8935, 8936, 8938, 8940,
      8942]),
  (7568, [
    1573, 1574, 1575, 1576, 1577, 1578, 5170, 5173, 8937, 8939, 8941, 8943, 8944, 8946, 8948,
      8950]),
  (7576, [
    1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 8945, 8947, 8949, 8951, 8952, 8954, 8956,
      8958]),
  (7584, [
    1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 8953, 8955, 8957, 8959, 8960, 8962, 8964,
      8966]),
  (7592, [
    1595, 1596, 1597, 1598, 1599, 1600, 1601, 1602, 8961, 8963, 8965, 8967, 8968, 8970, 8972,
      8974]),
  (7600, [
    1603, 1604, 5807, 5808, 8969, 8971, 8973, 8975, 8976, 8977, 8978, 8979, 8980]),
  (7608, [
    627, 628, 629, 630, 642, 643, 651, 1062, 1226, 1229, 1230, 1359, 1360, 1361, 1491, 3956, 3960,
    3962, 3963, 7132, 7133, 7248, 7249, 7250, 7251, 7253, 7254, 7255, 7258, 7896, 8692]),
  (7624, [
    1062, 1069, 1072, 2390, 2535, 5815, 6495, 6497, 7259, 7500, 7501, 7502, 7503, 7506]),
  (7632, [
    441, 5816, 5817, 5818, 5820, 7262]),
  (7640, [
    441, 654, 655, 656, 1605, 5819, 5821]),
  (7656, [
    657, 1062, 1069, 1072, 2390, 2535, 5834, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7664, [
    662, 1069, 1072, 2390, 6495, 6497, 7265, 7500, 7501, 7502, 7503]),
  (7672, [
    663, 676, 1062, 1069, 1072, 1608, 2390, 2535, 6495, 6497, 7263, 7264, 7266, 7500, 7501, 7502,
    7503]),
  (7680, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7688, [
    665, 666, 667, 1609, 5836, 5837, 5838, 7261, 7262]),
  (7696, [
    665, 666, 667, 668, 669, 670, 1609, 1610, 5836, 5839, 5840, 5841, 5842, 7261]),
  (7704, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7720, [
    662, 663, 676, 1069, 1072, 1215, 1607, 1608, 2390, 6495, 6497, 7260, 7500, 7501, 7502, 7503,
    7506]),
  (7728, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7736, [
    441, 480, 677, 680, 783, 1058, 1062, 1069, 1072, 1215, 1606, 2390, 2760, 2764, 2765, 2766,
    5127, 5863, 6495, 6497, 7141, 7151, 7246, 7247, 7258, 7263, 7264, 7265, 7266, 7500, 7501,
    7502, 7503, 7506])]

/-- The carried tags. -/
@[expose] def qL : List (Nat × List (Nat × VTag)) := [
  (3102, []),
  (3103, []),
  (3110, [
    (1215, .bits 32), (7247, .bits 32)]),
  (3111, [
    (7237, .bits 32), (1215, .bits 32), (7247, .bits 32)]),
  (3130, [
    (7140, .bits 32), prdS 441, (7240, .bits 32), (1215, .bits 32), (7247, .bits 32)]),
  (3134, [
    (2692, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)]),
  (3138, [
    (2695, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)]),
  (3142, [
    (2698, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)]),
  (3146, [
    (2701, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)]),
  (3150, [
    (7241, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)]),
  (3169, [
    (1219, .bits 32), (7243, .bits 32), (7238, .bits 32), (7238, .bits 32), (1217, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)]),
  (3171, [
    prdS 453, (7239, .bits 32), (1219, .bits 32), (7243, .bits 32), (7238, .bits 32),
    (7238, .bits 32), (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32),
    (7247, .bits 32)]),
  (3192, [
    prdS 463, prdS 462, prdS 461, prdS 460, prdS 459, (7240, .bits 32), (7243, .bits 32),
    (7238, .bits 32), (7238, .bits 32), (1217, .bits 32), (7140, .bits 32), prdS 441,
    (1215, .bits 32), (7247, .bits 32)]),
  (3195, [
    (2713, .bits 32), prdS 462, prdS 461, prdS 460, prdS 459, (7243, .bits 32), (7238, .bits 32),
    (7238, .bits 32), (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32),
    (7247, .bits 32)]),
  (3198, [
    (2716, .bits 32), prdS 461, prdS 460, prdS 459, (7243, .bits 32), (7238, .bits 32),
    (7238, .bits 32), (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32),
    (7247, .bits 32)]),
  (3201, [
    (2719, .bits 32), prdS 460, prdS 459, (7243, .bits 32), (7238, .bits 32), (7238, .bits 32),
    (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)]),
  (3204, [
    (2722, .bits 32), prdS 459, (7243, .bits 32), (7238, .bits 32), (7238, .bits 32),
    (1217, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)]),
  (3207, [
    (7241, .bits 32), (7243, .bits 32), (7238, .bits 32), (7238, .bits 32), (1217, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32), (7247, .bits 32)]),
  (3220, [
    (1221, .bits 32), (7243, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32)]),
  (3227, [
    (7247, .bits 32), (1221, .bits 32), (7140, .bits 32), prdS 441, (1215, .bits 32)]),
  (3231, [
    (7150, .bits 32), (7157, .bits 32), (7245, .bits 32), (7247, .bits 32), (1221, .bits 32),
    (7140, .bits 32), prdS 441, (1215, .bits 32)]),
  (3369, [
    (7891, .bits 64), prdS 482, (2788, .bits 32), (2774, .bits 32), (2772, .bits 32), prdS 481,
    (7246, .bits 32), prdS 441, (1215, .bits 32)]),
  (3370, [
    (2848, .bits 32), (7891, .bits 64), prdS 482, (2788, .bits 32), (2774, .bits 32),
    (2772, .bits 32), prdS 481, (7246, .bits 32), prdS 441, (1215, .bits 32)]),
  (3373, [
    (1223, .bits 32), prdS 482, (2788, .bits 32), (2774, .bits 32), (2772, .bits 32), prdS 481,
    (7246, .bits 32), prdS 441, (1215, .bits 32)]),
  (3420, [
    (1228, .bits 32), (2868, .bits 32), (1226, .bits 32), (1225, .bits 32), (1224, .bits 32),
    (1223, .bits 32), prdS 482, (2788, .bits 32), prdS 481, prdS 441, (1215, .bits 32)]),
  (3425, [
    (1229, .bits 32), (1228, .bits 32), (2868, .bits 32), (1226, .bits 32), (1225, .bits 32),
    (1224, .bits 32), (1223, .bits 32), prdS 482, (2788, .bits 32), prdS 481, prdS 441,
    (1215, .bits 32)]),
  (3428, [
    (1229, .bits 32), (1228, .bits 32), (2868, .bits 32), (1226, .bits 32), (1225, .bits 32),
    (1224, .bits 32), (1223, .bits 32), prdS 482, (2788, .bits 32), prdS 481, prdS 441,
    (1215, .bits 32)]),
  (3446, [
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482,
    (2788, .bits 32), prdS 481, prdS 441, (1215, .bits 32)]),
  (3463, [
    (7319, .floatPair .f32), (7320, .floatPair .f32), (7321, .floatPair .f32),
    (7322, .floatPair .f32), (7323, .floatPair .f32), (7324, .floatPair .f32),
    (7325, .floatPair .f32), (7326, .floatPair .f32), (7327, .floatPair .f32),
    (7328, .floatPair .f32), (7329, .floatPair .f32), (7330, .floatPair .f32),
    (7331, .floatPair .f32), (7332, .floatPair .f32), (7333, .floatPair .f32),
    (7334, .floatPair .f32), (7303, .floatPair .f32), (7304, .floatPair .f32),
    (7305, .floatPair .f32), (7306, .floatPair .f32), (7307, .floatPair .f32),
    (7308, .floatPair .f32), (7309, .floatPair .f32), (7310, .floatPair .f32),
    (7311, .floatPair .f32), (7312, .floatPair .f32), (7313, .floatPair .f32),
    (7314, .floatPair .f32), (7315, .floatPair .f32), (7316, .floatPair .f32),
    (7317, .floatPair .f32), (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32),
    (2868, .bits 32), (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32),
    prdS 482, (2788, .bits 32), prdS 481, prdS 441, (1215, .bits 32)]),
  (3481, [
    (7335, .floatPair .f32), (7336, .floatPair .f32), (7337, .floatPair .f32),
    (7338, .floatPair .f32), (7339, .floatPair .f32), (7340, .floatPair .f32),
    (7341, .floatPair .f32), (7342, .floatPair .f32), (7343, .floatPair .f32),
    (7344, .floatPair .f32), (7345, .floatPair .f32), (7346, .floatPair .f32),
    (7347, .floatPair .f32), (7348, .floatPair .f32), (7349, .floatPair .f32),
    (7350, .floatPair .f32), (7319, .floatPair .f32), (7320, .floatPair .f32),
    (7321, .floatPair .f32), (7322, .floatPair .f32), (7323, .floatPair .f32),
    (7324, .floatPair .f32), (7325, .floatPair .f32), (7326, .floatPair .f32),
    (7327, .floatPair .f32), (7328, .floatPair .f32), (7329, .floatPair .f32),
    (7330, .floatPair .f32), (7331, .floatPair .f32), (7332, .floatPair .f32),
    (7333, .floatPair .f32), (7334, .floatPair .f32), (7303, .floatPair .f32),
    (7304, .floatPair .f32), (7305, .floatPair .f32), (7306, .floatPair .f32),
    (7307, .floatPair .f32), (7308, .floatPair .f32), (7309, .floatPair .f32),
    (7310, .floatPair .f32), (7311, .floatPair .f32), (7312, .floatPair .f32),
    (7313, .floatPair .f32), (7314, .floatPair .f32), (7315, .floatPair .f32),
    (7316, .floatPair .f32), (7317, .floatPair .f32), (7318, .floatPair .f32), (1229, .bits 32),
    (1228, .bits 32), (2868, .bits 32), (1226, .bits 32), (1225, .bits 32), (1224, .bits 32),
    (1223, .bits 32), prdS 482, prdS 481, prdS 441, (1215, .bits 32)]),
  (3498, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3501, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3506, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3511, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3516, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3521, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3526, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3531, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3536, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3541, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3546, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3551, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3556, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3561, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3566, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3571, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3576, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3581, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 481,
    prdS 441, (1215, .bits 32)]),
  (3583, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 482, prdS 441,
    (1215, .bits 32)]),
  (3590, [
    (7351, .floatPair .f32), (7352, .floatPair .f32), (7353, .floatPair .f32),
    (7354, .floatPair .f32), (7355, .floatPair .f32), (7356, .floatPair .f32),
    (7357, .floatPair .f32), (7358, .floatPair .f32), (7359, .floatPair .f32),
    (7360, .floatPair .f32), (7361, .floatPair .f32), (7362, .floatPair .f32),
    (7363, .floatPair .f32), (7364, .floatPair .f32), (7365, .floatPair .f32),
    (7366, .floatPair .f32), (7335, .floatPair .f32), (7336, .floatPair .f32),
    (7337, .floatPair .f32), (7338, .floatPair .f32), (7339, .floatPair .f32),
    (7340, .floatPair .f32), (7341, .floatPair .f32), (7342, .floatPair .f32),
    (7343, .floatPair .f32), (7344, .floatPair .f32), (7345, .floatPair .f32),
    (7346, .floatPair .f32), (7347, .floatPair .f32), (7348, .floatPair .f32),
    (7349, .floatPair .f32), (7350, .floatPair .f32), (7319, .floatPair .f32),
    (7320, .floatPair .f32), (7321, .floatPair .f32), (7322, .floatPair .f32),
    (7323, .floatPair .f32), (7324, .floatPair .f32), (7325, .floatPair .f32),
    (7326, .floatPair .f32), (7327, .floatPair .f32), (7328, .floatPair .f32),
    (7329, .floatPair .f32), (7330, .floatPair .f32), (7331, .floatPair .f32),
    (7332, .floatPair .f32), (7333, .floatPair .f32), (7334, .floatPair .f32),
    (7303, .floatPair .f32), (7304, .floatPair .f32), (7305, .floatPair .f32),
    (7306, .floatPair .f32), (7307, .floatPair .f32), (7308, .floatPair .f32),
    (7309, .floatPair .f32), (7310, .floatPair .f32), (7311, .floatPair .f32),
    (7312, .floatPair .f32), (7313, .floatPair .f32), (7314, .floatPair .f32),
    (7315, .floatPair .f32), (7316, .floatPair .f32), (7317, .floatPair .f32),
    (7318, .floatPair .f32), (1229, .bits 32), (1228, .bits 32), (2868, .bits 32),
    (1226, .bits 32), (1225, .bits 32), (1224, .bits 32), (1223, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (4397, [
    (7256, .floatOrNegInf), (3619, .floatOrNegInf), (3618, .floatOrNegInf),
    (3614, .floatOrNegInf), (3612, .floatOrNegInf), (3608, .floatOrNegInf),
    (3606, .floatOrNegInf), (3602, .floatOrNegInf), (3600, .floatOrNegInf),
    (3596, .floatOrNegInf), (3594, .floatOrNegInf), (3590, .floatOrNegInf),
    (3588, .floatOrNegInf), (3584, .floatOrNegInf), (3582, .floatOrNegInf),
    (3578, .floatOrNegInf), (3576, .floatOrNegInf), (3572, .floatOrNegInf),
    (3570, .floatOrNegInf), (3566, .floatOrNegInf), (3564, .floatOrNegInf),
    (3560, .floatOrNegInf), (3558, .floatOrNegInf), (3554, .floatOrNegInf),
    (3552, .floatOrNegInf), (3548, .floatOrNegInf), (3546, .floatOrNegInf),
    (3542, .floatOrNegInf), (3540, .floatOrNegInf), (3536, .floatOrNegInf),
    (3534, .floatOrNegInf), (3530, .floatOrNegInf), (3528, .floatOrNegInf),
    (3523, .floatOrNegInf), (3522, .floatOrNegInf), (3518, .floatOrNegInf),
    (3516, .floatOrNegInf), (3512, .floatOrNegInf), (3510, .floatOrNegInf),
    (3506, .floatOrNegInf), (3504, .floatOrNegInf), (3500, .floatOrNegInf),
    (3498, .floatOrNegInf), (3494, .floatOrNegInf), (3492, .floatOrNegInf),
    (3488, .floatOrNegInf), (3486, .floatOrNegInf), (3482, .floatOrNegInf),
    (3480, .floatOrNegInf), (3476, .floatOrNegInf), (3474, .floatOrNegInf),
    (3470, .floatOrNegInf), (3468, .floatOrNegInf), (3464, .floatOrNegInf),
    (3462, .floatOrNegInf), (3458, .floatOrNegInf), (3456, .floatOrNegInf),
    (3452, .floatOrNegInf), (3450, .floatOrNegInf), (3446, .floatOrNegInf),
    (3444, .floatOrNegInf), (3440, .floatOrNegInf), (3438, .floatOrNegInf),
    (3434, .floatOrNegInf), (3432, .floatOrNegInf), (3427, .floatOrNegInf),
    (3426, .floatOrNegInf), (3422, .floatOrNegInf), (3420, .floatOrNegInf),
    (3416, .floatOrNegInf), (3414, .floatOrNegInf), (3410, .floatOrNegInf),
    (3408, .floatOrNegInf), (3404, .floatOrNegInf), (3402, .floatOrNegInf),
    (3398, .floatOrNegInf), (3396, .floatOrNegInf), (3392, .floatOrNegInf),
    (3390, .floatOrNegInf), (3386, .floatOrNegInf), (3384, .floatOrNegInf),
    (3380, .floatOrNegInf), (3378, .floatOrNegInf), (3374, .floatOrNegInf),
    (3372, .floatOrNegInf), (3368, .floatOrNegInf), (3366, .floatOrNegInf),
    (3362, .floatOrNegInf), (3360, .floatOrNegInf), (3356, .floatOrNegInf),
    (3354, .floatOrNegInf), (3350, .floatOrNegInf), (3348, .floatOrNegInf),
    (3344, .floatOrNegInf), (3342, .floatOrNegInf), (3338, .floatOrNegInf),
    (3336, .floatOrNegInf), (3331, .floatOrNegInf), (3330, .floatOrNegInf),
    (3326, .floatOrNegInf), (3324, .floatOrNegInf), (3320, .floatOrNegInf),
    (3318, .floatOrNegInf), (3314, .floatOrNegInf), (3312, .floatOrNegInf),
    (3308, .floatOrNegInf), (3306, .floatOrNegInf), (3302, .floatOrNegInf),
    (3300, .floatOrNegInf), (3296, .floatOrNegInf), (3294, .floatOrNegInf),
    (3290, .floatOrNegInf), (3288, .floatOrNegInf), (3284, .floatOrNegInf),
    (3282, .floatOrNegInf), (3278, .floatOrNegInf), (3276, .floatOrNegInf),
    (3272, .floatOrNegInf), (3270, .floatOrNegInf), (3266, .floatOrNegInf),
    (3264, .floatOrNegInf), (3260, .floatOrNegInf), (3258, .floatOrNegInf),
    (3254, .floatOrNegInf), (3252, .floatOrNegInf), (3248, .floatOrNegInf),
    (3246, .floatOrNegInf), (3242, .floatOrNegInf), (3240, .floatOrNegInf), (7132, .bits 32),
    (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (4826, [
    (3894, .floatData .f32), (3893, .floatData .f32), (3892, .floatData .f32),
    (3891, .floatData .f32), (3890, .floatData .f32), (3889, .floatData .f32),
    (3888, .floatData .f32), (3887, .floatData .f32), (3886, .floatData .f32),
    (3885, .floatData .f32), (3884, .floatData .f32), (3883, .floatData .f32),
    (3882, .floatData .f32), (3881, .floatData .f32), (3880, .floatData .f32),
    (3879, .floatData .f32), (8185, .floatDataPair), (8184, .floatDataPair),
    (8183, .floatDataPair), (8182, .floatDataPair), (8181, .floatDataPair),
    (8180, .floatDataPair), (8179, .floatDataPair), (8178, .floatDataPair), (1358, .float .f32),
    (1357, .float .f32), (1356, .float .f32), (1355, .float .f32), (1354, .float .f32),
    (1353, .float .f32), (1352, .float .f32), (1351, .float .f32), (1350, .float .f32),
    (1349, .float .f32), (1348, .float .f32), (1347, .float .f32), (1346, .float .f32),
    (1345, .float .f32), (1344, .float .f32), (1343, .float .f32), (1342, .float .f32),
    (1341, .float .f32), (1340, .float .f32), (1339, .float .f32), (1338, .float .f32),
    (1337, .float .f32), (1336, .float .f32), (1335, .float .f32), (1334, .float .f32),
    (1333, .float .f32), (1332, .float .f32), (1331, .float .f32), (1330, .float .f32),
    (1329, .float .f32), (1328, .float .f32), (1327, .float .f32), (8177, .floatDataPair),
    (8176, .floatDataPair), (8175, .floatDataPair), (8174, .floatDataPair),
    (8173, .floatDataPair), (8172, .floatDataPair), (8171, .floatDataPair),
    (8170, .floatDataPair), (1326, .float .f32), (1325, .float .f32), (1324, .float .f32),
    (1323, .float .f32), (1322, .float .f32), (1321, .float .f32), (1320, .float .f32),
    (1319, .float .f32), (1318, .float .f32), (1317, .float .f32), (1316, .float .f32),
    (1315, .float .f32), (1314, .float .f32), (1313, .float .f32), (1312, .float .f32),
    (1311, .float .f32), (1310, .float .f32), (1309, .float .f32), (1308, .float .f32),
    (1307, .float .f32), (1306, .float .f32), (1305, .float .f32), (1304, .float .f32),
    (1303, .float .f32), (1302, .float .f32), (1301, .float .f32), (1300, .float .f32),
    (1299, .float .f32), (1298, .float .f32), (1297, .float .f32), (1296, .float .f32),
    (1295, .float .f32), (8169, .floatDataPair), (8168, .floatDataPair), (8167, .floatDataPair),
    (8166, .floatDataPair), (8165, .floatDataPair), (8164, .floatDataPair),
    (8163, .floatDataPair), (8162, .floatDataPair), (1294, .float .f32), (1293, .float .f32),
    (1292, .float .f32), (1291, .float .f32), (1290, .float .f32), (1289, .float .f32),
    (1288, .float .f32), (1287, .float .f32), (1286, .float .f32), (1285, .float .f32),
    (1284, .float .f32), (1283, .float .f32), (1282, .float .f32), (1281, .float .f32),
    (1280, .float .f32), (1279, .float .f32), (1278, .float .f32), (1277, .float .f32),
    (1276, .float .f32), (1275, .float .f32), (1274, .float .f32), (1273, .float .f32),
    (1272, .float .f32), (1271, .float .f32), (1270, .float .f32), (1269, .float .f32),
    (1268, .float .f32), (1267, .float .f32), (1266, .float .f32), (1265, .float .f32),
    (1264, .float .f32), (1263, .float .f32), (1262, .float .f32), (1261, .float .f32),
    (1260, .float .f32), (1259, .float .f32), (1258, .float .f32), (1257, .float .f32),
    (1256, .float .f32), (1255, .float .f32), (1254, .float .f32), (1253, .float .f32),
    (1252, .float .f32), (1251, .float .f32), (1250, .float .f32), (1249, .float .f32),
    (1248, .float .f32), (1247, .float .f32), (1246, .float .f32), (1245, .float .f32),
    (1244, .float .f32), (1243, .float .f32), (1242, .float .f32), (1241, .float .f32),
    (1240, .float .f32), (1239, .float .f32), (1238, .float .f32), (1237, .float .f32),
    (1236, .float .f32), (1235, .float .f32), (1234, .float .f32), (1233, .float .f32),
    (1232, .float .f32), (1231, .float .f32), (1230, .float .f32), (7256, .floatOrNegInf),
    (7132, .bits 32), (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32),
    prdS 441, (1215, .bits 32)]),
  (4835, [
    (3910, .floatData .f32), (3909, .floatData .f32), (3908, .floatData .f32),
    (3907, .floatData .f32), (3906, .floatData .f32), (3905, .floatData .f32),
    (3904, .floatData .f32), (3903, .floatData .f32), (3902, .floatData .f32),
    (3901, .floatData .f32), (3900, .floatData .f32), (3899, .floatData .f32),
    (3898, .floatData .f32), (3897, .floatData .f32), (3896, .floatData .f32),
    (3895, .floatData .f32), (8185, .floatDataPair), (8184, .floatDataPair),
    (8183, .floatDataPair), (8182, .floatDataPair), (8181, .floatDataPair),
    (8180, .floatDataPair), (8179, .floatDataPair), (8178, .floatDataPair), (1358, .float .f32),
    (1357, .float .f32), (1356, .float .f32), (1355, .float .f32), (1354, .float .f32),
    (1353, .float .f32), (1352, .float .f32), (1351, .float .f32), (1350, .float .f32),
    (1349, .float .f32), (1348, .float .f32), (1347, .float .f32), (1346, .float .f32),
    (1345, .float .f32), (1344, .float .f32), (1343, .float .f32), (1342, .float .f32),
    (1341, .float .f32), (1340, .float .f32), (1339, .float .f32), (1338, .float .f32),
    (1337, .float .f32), (1336, .float .f32), (1335, .float .f32), (1334, .float .f32),
    (1333, .float .f32), (1332, .float .f32), (1331, .float .f32), (1330, .float .f32),
    (1329, .float .f32), (1328, .float .f32), (1327, .float .f32), (8177, .floatDataPair),
    (8176, .floatDataPair), (8175, .floatDataPair), (8174, .floatDataPair),
    (8173, .floatDataPair), (8172, .floatDataPair), (8171, .floatDataPair),
    (8170, .floatDataPair), (1326, .float .f32), (1325, .float .f32), (1324, .float .f32),
    (1323, .float .f32), (1322, .float .f32), (1321, .float .f32), (1320, .float .f32),
    (1319, .float .f32), (1318, .float .f32), (1317, .float .f32), (1316, .float .f32),
    (1315, .float .f32), (1314, .float .f32), (1313, .float .f32), (1312, .float .f32),
    (1311, .float .f32), (1310, .float .f32), (1309, .float .f32), (1308, .float .f32),
    (1307, .float .f32), (1306, .float .f32), (1305, .float .f32), (1304, .float .f32),
    (1303, .float .f32), (1302, .float .f32), (1301, .float .f32), (1300, .float .f32),
    (1299, .float .f32), (1298, .float .f32), (1297, .float .f32), (1296, .float .f32),
    (1295, .float .f32), (1294, .float .f32), (1293, .float .f32), (1292, .float .f32),
    (1291, .float .f32), (1290, .float .f32), (1289, .float .f32), (1288, .float .f32),
    (1287, .float .f32), (1286, .float .f32), (1285, .float .f32), (1284, .float .f32),
    (1283, .float .f32), (1282, .float .f32), (1281, .float .f32), (1280, .float .f32),
    (1279, .float .f32), (1278, .float .f32), (1277, .float .f32), (1276, .float .f32),
    (1275, .float .f32), (1274, .float .f32), (1273, .float .f32), (1272, .float .f32),
    (1271, .float .f32), (1270, .float .f32), (1269, .float .f32), (1268, .float .f32),
    (1267, .float .f32), (1266, .float .f32), (1265, .float .f32), (1264, .float .f32),
    (1263, .float .f32), (1262, .float .f32), (1261, .float .f32), (1260, .float .f32),
    (1259, .float .f32), (1258, .float .f32), (1257, .float .f32), (1256, .float .f32),
    (1255, .float .f32), (1254, .float .f32), (1253, .float .f32), (1252, .float .f32),
    (1251, .float .f32), (1250, .float .f32), (1249, .float .f32), (1248, .float .f32),
    (1247, .float .f32), (1246, .float .f32), (1245, .float .f32), (1244, .float .f32),
    (1243, .float .f32), (1242, .float .f32), (1241, .float .f32), (1240, .float .f32),
    (1239, .float .f32), (1238, .float .f32), (1237, .float .f32), (1236, .float .f32),
    (1235, .float .f32), (1234, .float .f32), (1233, .float .f32), (1232, .float .f32),
    (1231, .float .f32), (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32),
    (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (4844, [
    (3926, .floatData .f32), (3925, .floatData .f32), (3924, .floatData .f32),
    (3923, .floatData .f32), (3922, .floatData .f32), (3921, .floatData .f32),
    (3920, .floatData .f32), (3919, .floatData .f32), (3918, .floatData .f32),
    (3917, .floatData .f32), (3916, .floatData .f32), (3915, .floatData .f32),
    (3914, .floatData .f32), (3913, .floatData .f32), (3912, .floatData .f32),
    (3911, .floatData .f32), (8185, .floatDataPair), (8184, .floatDataPair),
    (8183, .floatDataPair), (8182, .floatDataPair), (8181, .floatDataPair),
    (8180, .floatDataPair), (8179, .floatDataPair), (8178, .floatDataPair), (1358, .float .f32),
    (1357, .float .f32), (1356, .float .f32), (1355, .float .f32), (1354, .float .f32),
    (1353, .float .f32), (1352, .float .f32), (1351, .float .f32), (1350, .float .f32),
    (1349, .float .f32), (1348, .float .f32), (1347, .float .f32), (1346, .float .f32),
    (1345, .float .f32), (1344, .float .f32), (1343, .float .f32), (1342, .float .f32),
    (1341, .float .f32), (1340, .float .f32), (1339, .float .f32), (1338, .float .f32),
    (1337, .float .f32), (1336, .float .f32), (1335, .float .f32), (1334, .float .f32),
    (1333, .float .f32), (1332, .float .f32), (1331, .float .f32), (1330, .float .f32),
    (1329, .float .f32), (1328, .float .f32), (1327, .float .f32), (1326, .float .f32),
    (1325, .float .f32), (1324, .float .f32), (1323, .float .f32), (1322, .float .f32),
    (1321, .float .f32), (1320, .float .f32), (1319, .float .f32), (1318, .float .f32),
    (1317, .float .f32), (1316, .float .f32), (1315, .float .f32), (1314, .float .f32),
    (1313, .float .f32), (1312, .float .f32), (1311, .float .f32), (1310, .float .f32),
    (1309, .float .f32), (1308, .float .f32), (1307, .float .f32), (1306, .float .f32),
    (1305, .float .f32), (1304, .float .f32), (1303, .float .f32), (1302, .float .f32),
    (1301, .float .f32), (1300, .float .f32), (1299, .float .f32), (1298, .float .f32),
    (1297, .float .f32), (1296, .float .f32), (1295, .float .f32), (1294, .float .f32),
    (1293, .float .f32), (1292, .float .f32), (1291, .float .f32), (1290, .float .f32),
    (1289, .float .f32), (1288, .float .f32), (1287, .float .f32), (1286, .float .f32),
    (1285, .float .f32), (1284, .float .f32), (1283, .float .f32), (1282, .float .f32),
    (1281, .float .f32), (1280, .float .f32), (1279, .float .f32), (1278, .float .f32),
    (1277, .float .f32), (1276, .float .f32), (1275, .float .f32), (1274, .float .f32),
    (1273, .float .f32), (1272, .float .f32), (1271, .float .f32), (1270, .float .f32),
    (1269, .float .f32), (1268, .float .f32), (1267, .float .f32), (1266, .float .f32),
    (1265, .float .f32), (1264, .float .f32), (1263, .float .f32), (1262, .float .f32),
    (1261, .float .f32), (1260, .float .f32), (1259, .float .f32), (1258, .float .f32),
    (1257, .float .f32), (1256, .float .f32), (1255, .float .f32), (1254, .float .f32),
    (1253, .float .f32), (1252, .float .f32), (1251, .float .f32), (1250, .float .f32),
    (1249, .float .f32), (1248, .float .f32), (1247, .float .f32), (1246, .float .f32),
    (1245, .float .f32), (1244, .float .f32), (1243, .float .f32), (1242, .float .f32),
    (1241, .float .f32), (1240, .float .f32), (1239, .float .f32), (1238, .float .f32),
    (1237, .float .f32), (1236, .float .f32), (1235, .float .f32), (1234, .float .f32),
    (1233, .float .f32), (1232, .float .f32), (1231, .float .f32), (1230, .float .f32),
    (7256, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32), (1228, .bits 32),
    (1226, .bits 32), (1225, .bits 32), prdS 441, (1215, .bits 32)]),
  (4845, [
    (8185, .floatDataPair), (8184, .floatDataPair), (8183, .floatDataPair),
    (8182, .floatDataPair), (8181, .floatDataPair), (8180, .floatDataPair),
    (8179, .floatDataPair), (8178, .floatDataPair), (1358, .float .f32), (1357, .float .f32),
    (1356, .float .f32), (1355, .float .f32), (1354, .float .f32), (1353, .float .f32),
    (1352, .float .f32), (1351, .float .f32), (1350, .float .f32), (1349, .float .f32),
    (1348, .float .f32), (1347, .float .f32), (1346, .float .f32), (1345, .float .f32),
    (1344, .float .f32), (1343, .float .f32), (1342, .float .f32), (1341, .float .f32),
    (1340, .float .f32), (1339, .float .f32), (1338, .float .f32), (1337, .float .f32),
    (1336, .float .f32), (1335, .float .f32), (1334, .float .f32), (1333, .float .f32),
    (1332, .float .f32), (1331, .float .f32), (1330, .float .f32), (1329, .float .f32),
    (1328, .float .f32), (1327, .float .f32), (1326, .float .f32), (1325, .float .f32),
    (1324, .float .f32), (1323, .float .f32), (1322, .float .f32), (1321, .float .f32),
    (1320, .float .f32), (1319, .float .f32), (1318, .float .f32), (1317, .float .f32),
    (1316, .float .f32), (1315, .float .f32), (1314, .float .f32), (1313, .float .f32),
    (1312, .float .f32), (1311, .float .f32), (1310, .float .f32), (1309, .float .f32),
    (1308, .float .f32), (1307, .float .f32), (1306, .float .f32), (1305, .float .f32),
    (1304, .float .f32), (1303, .float .f32), (1302, .float .f32), (1301, .float .f32),
    (1300, .float .f32), (1299, .float .f32), (1298, .float .f32), (1297, .float .f32),
    (1296, .float .f32), (1295, .float .f32), (1294, .float .f32), (1293, .float .f32),
    (1292, .float .f32), (1291, .float .f32), (1290, .float .f32), (1289, .float .f32),
    (1288, .float .f32), (1287, .float .f32), (1286, .float .f32), (1285, .float .f32),
    (1284, .float .f32), (1283, .float .f32), (1282, .float .f32), (1281, .float .f32),
    (1280, .float .f32), (1279, .float .f32), (1278, .float .f32), (1277, .float .f32),
    (1276, .float .f32), (1275, .float .f32), (1274, .float .f32), (1273, .float .f32),
    (1272, .float .f32), (1271, .float .f32), (1270, .float .f32), (1269, .float .f32),
    (1268, .float .f32), (1267, .float .f32), (1266, .float .f32), (1265, .float .f32),
    (1264, .float .f32), (1263, .float .f32), (1262, .float .f32), (1261, .float .f32),
    (1260, .float .f32), (1259, .float .f32), (1258, .float .f32), (1257, .float .f32),
    (1256, .float .f32), (1255, .float .f32), (1254, .float .f32), (1253, .float .f32),
    (1252, .float .f32), (1251, .float .f32), (1250, .float .f32), (1249, .float .f32),
    (1248, .float .f32), (1247, .float .f32), (1246, .float .f32), (1245, .float .f32),
    (1244, .float .f32), (1243, .float .f32), (1242, .float .f32), (1241, .float .f32),
    (1240, .float .f32), (1239, .float .f32), (1238, .float .f32), (1237, .float .f32),
    (1236, .float .f32), (1235, .float .f32), (1234, .float .f32), (1233, .float .f32),
    (1232, .float .f32), (1231, .float .f32), (1230, .float .f32), (7256, .floatOrNegInf),
    (7132, .bits 32), (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32),
    prdS 441, (1215, .bits 32)]),
  (4847, [
    (8185, .floatDataPair), (8184, .floatDataPair), (8183, .floatDataPair),
    (8182, .floatDataPair), (8181, .floatDataPair), (8180, .floatDataPair),
    (8179, .floatDataPair), (8178, .floatDataPair), (1358, .float .f32), (1357, .float .f32),
    (1356, .float .f32), (1355, .float .f32), (1354, .float .f32), (1353, .float .f32),
    (1352, .float .f32), (1351, .float .f32), (1350, .float .f32), (1349, .float .f32),
    (1348, .float .f32), (1347, .float .f32), (1346, .float .f32), (1345, .float .f32),
    (1344, .float .f32), (1343, .float .f32), (1342, .float .f32), (1341, .float .f32),
    (1340, .float .f32), (1339, .float .f32), (1338, .float .f32), (1337, .float .f32),
    (1336, .float .f32), (1335, .float .f32), (1334, .float .f32), (1333, .float .f32),
    (1332, .float .f32), (1331, .float .f32), (1330, .float .f32), (1329, .float .f32),
    (1328, .float .f32), (1327, .float .f32), (1326, .float .f32), (1325, .float .f32),
    (1324, .float .f32), (1323, .float .f32), (1322, .float .f32), (1321, .float .f32),
    (1320, .float .f32), (1319, .float .f32), (1318, .float .f32), (1317, .float .f32),
    (1316, .float .f32), (1315, .float .f32), (1314, .float .f32), (1313, .float .f32),
    (1312, .float .f32), (1311, .float .f32), (1310, .float .f32), (1309, .float .f32),
    (1308, .float .f32), (1307, .float .f32), (1306, .float .f32), (1305, .float .f32),
    (1304, .float .f32), (1303, .float .f32), (1302, .float .f32), (1301, .float .f32),
    (1300, .float .f32), (1299, .float .f32), (1298, .float .f32), (1297, .float .f32),
    (1296, .float .f32), (1295, .float .f32), (1294, .float .f32), (1293, .float .f32),
    (1292, .float .f32), (1291, .float .f32), (1290, .float .f32), (1289, .float .f32),
    (1288, .float .f32), (1287, .float .f32), (1286, .float .f32), (1285, .float .f32),
    (1284, .float .f32), (1283, .float .f32), (1282, .float .f32), (1281, .float .f32),
    (1280, .float .f32), (1279, .float .f32), (1278, .float .f32), (1277, .float .f32),
    (1276, .float .f32), (1275, .float .f32), (1274, .float .f32), (1273, .float .f32),
    (1272, .float .f32), (1271, .float .f32), (1270, .float .f32), (1269, .float .f32),
    (1268, .float .f32), (1267, .float .f32), (1266, .float .f32), (1265, .float .f32),
    (1264, .float .f32), (1263, .float .f32), (1262, .float .f32), (1261, .float .f32),
    (1260, .float .f32), (1259, .float .f32), (1258, .float .f32), (1257, .float .f32),
    (1256, .float .f32), (1255, .float .f32), (1254, .float .f32), (1253, .float .f32),
    (1252, .float .f32), (1251, .float .f32), (1250, .float .f32), (1249, .float .f32),
    (1248, .float .f32), (1247, .float .f32), (1246, .float .f32), (1245, .float .f32),
    (1244, .float .f32), (1243, .float .f32), (1242, .float .f32), (1241, .float .f32),
    (1240, .float .f32), (1239, .float .f32), (1238, .float .f32), (1237, .float .f32),
    (1236, .float .f32), (1235, .float .f32), (1234, .float .f32), (1233, .float .f32),
    (1232, .float .f32), (1231, .float .f32), (1230, .float .f32), (7256, .floatOrNegInf),
    (7132, .bits 32), (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32),
    prdS 441, (1215, .bits 32)]),
  (4856, [
    (3943, .floatData .f32), (3942, .floatData .f32), (3941, .floatData .f32),
    (3940, .floatData .f32), (3939, .floatData .f32), (3938, .floatData .f32),
    (3937, .floatData .f32), (3936, .floatData .f32), (3935, .floatData .f32),
    (3934, .floatData .f32), (3933, .floatData .f32), (3932, .floatData .f32),
    (3931, .floatData .f32), (3930, .floatData .f32), (3929, .floatData .f32),
    (3928, .floatData .f32), (1358, .float .f32), (1357, .float .f32), (1356, .float .f32),
    (1355, .float .f32), (1354, .float .f32), (1353, .float .f32), (1352, .float .f32),
    (1351, .float .f32), (1350, .float .f32), (1349, .float .f32), (1348, .float .f32),
    (1347, .float .f32), (1346, .float .f32), (1345, .float .f32), (1344, .float .f32),
    (1343, .float .f32), (1342, .float .f32), (1341, .float .f32), (1340, .float .f32),
    (1339, .float .f32), (1338, .float .f32), (1337, .float .f32), (1336, .float .f32),
    (1335, .float .f32), (1334, .float .f32), (1333, .float .f32), (1332, .float .f32),
    (1331, .float .f32), (1330, .float .f32), (1329, .float .f32), (1328, .float .f32),
    (1327, .float .f32), (1326, .float .f32), (1325, .float .f32), (1324, .float .f32),
    (1323, .float .f32), (1322, .float .f32), (1321, .float .f32), (1320, .float .f32),
    (1319, .float .f32), (1318, .float .f32), (1317, .float .f32), (1316, .float .f32),
    (1315, .float .f32), (1314, .float .f32), (1313, .float .f32), (1312, .float .f32),
    (1311, .float .f32), (1310, .float .f32), (1309, .float .f32), (1308, .float .f32),
    (1307, .float .f32), (1306, .float .f32), (1305, .float .f32), (1304, .float .f32),
    (1303, .float .f32), (1302, .float .f32), (1301, .float .f32), (1300, .float .f32),
    (1299, .float .f32), (1298, .float .f32), (1297, .float .f32), (1296, .float .f32),
    (1295, .float .f32), (1294, .float .f32), (1293, .float .f32), (1292, .float .f32),
    (1291, .float .f32), (1290, .float .f32), (1289, .float .f32), (1288, .float .f32),
    (1287, .float .f32), (1286, .float .f32), (1285, .float .f32), (1284, .float .f32),
    (1283, .float .f32), (1282, .float .f32), (1281, .float .f32), (1280, .float .f32),
    (1279, .float .f32), (1278, .float .f32), (1277, .float .f32), (1276, .float .f32),
    (1275, .float .f32), (1274, .float .f32), (1273, .float .f32), (1272, .float .f32),
    (1271, .float .f32), (1270, .float .f32), (1269, .float .f32), (1268, .float .f32),
    (1267, .float .f32), (1266, .float .f32), (1265, .float .f32), (1264, .float .f32),
    (1263, .float .f32), (1262, .float .f32), (1261, .float .f32), (1260, .float .f32),
    (1259, .float .f32), (1258, .float .f32), (1257, .float .f32), (1256, .float .f32),
    (1255, .float .f32), (1254, .float .f32), (1253, .float .f32), (1252, .float .f32),
    (1251, .float .f32), (1250, .float .f32), (1249, .float .f32), (1248, .float .f32),
    (1247, .float .f32), (1246, .float .f32), (1245, .float .f32), (1244, .float .f32),
    (1243, .float .f32), (1242, .float .f32), (1241, .float .f32), (1240, .float .f32),
    (1239, .float .f32), (1238, .float .f32), (1237, .float .f32), (1236, .float .f32),
    (1235, .float .f32), (1234, .float .f32), (1233, .float .f32), (1232, .float .f32),
    (1231, .float .f32), (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32),
    (1229, .bits 32), (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (4857, [
    (1358, .float .f32), (1357, .float .f32), (1356, .float .f32), (1355, .float .f32),
    (1354, .float .f32), (1353, .float .f32), (1352, .float .f32), (1351, .float .f32),
    (1350, .float .f32), (1349, .float .f32), (1348, .float .f32), (1347, .float .f32),
    (1346, .float .f32), (1345, .float .f32), (1344, .float .f32), (1343, .float .f32),
    (1342, .float .f32), (1341, .float .f32), (1340, .float .f32), (1339, .float .f32),
    (1338, .float .f32), (1337, .float .f32), (1336, .float .f32), (1335, .float .f32),
    (1334, .float .f32), (1333, .float .f32), (1332, .float .f32), (1331, .float .f32),
    (1330, .float .f32), (1329, .float .f32), (1328, .float .f32), (1327, .float .f32),
    (1326, .float .f32), (1325, .float .f32), (1324, .float .f32), (1323, .float .f32),
    (1322, .float .f32), (1321, .float .f32), (1320, .float .f32), (1319, .float .f32),
    (1318, .float .f32), (1317, .float .f32), (1316, .float .f32), (1315, .float .f32),
    (1314, .float .f32), (1313, .float .f32), (1312, .float .f32), (1311, .float .f32),
    (1310, .float .f32), (1309, .float .f32), (1308, .float .f32), (1307, .float .f32),
    (1306, .float .f32), (1305, .float .f32), (1304, .float .f32), (1303, .float .f32),
    (1302, .float .f32), (1301, .float .f32), (1300, .float .f32), (1299, .float .f32),
    (1298, .float .f32), (1297, .float .f32), (1296, .float .f32), (1295, .float .f32),
    (1294, .float .f32), (1293, .float .f32), (1292, .float .f32), (1291, .float .f32),
    (1290, .float .f32), (1289, .float .f32), (1288, .float .f32), (1287, .float .f32),
    (1286, .float .f32), (1285, .float .f32), (1284, .float .f32), (1283, .float .f32),
    (1282, .float .f32), (1281, .float .f32), (1280, .float .f32), (1279, .float .f32),
    (1278, .float .f32), (1277, .float .f32), (1276, .float .f32), (1275, .float .f32),
    (1274, .float .f32), (1273, .float .f32), (1272, .float .f32), (1271, .float .f32),
    (1270, .float .f32), (1269, .float .f32), (1268, .float .f32), (1267, .float .f32),
    (1266, .float .f32), (1265, .float .f32), (1264, .float .f32), (1263, .float .f32),
    (1262, .float .f32), (1261, .float .f32), (1260, .float .f32), (1259, .float .f32),
    (1258, .float .f32), (1257, .float .f32), (1256, .float .f32), (1255, .float .f32),
    (1254, .float .f32), (1253, .float .f32), (1252, .float .f32), (1251, .float .f32),
    (1250, .float .f32), (1249, .float .f32), (1248, .float .f32), (1247, .float .f32),
    (1246, .float .f32), (1245, .float .f32), (1244, .float .f32), (1243, .float .f32),
    (1242, .float .f32), (1241, .float .f32), (1240, .float .f32), (1239, .float .f32),
    (1238, .float .f32), (1237, .float .f32), (1236, .float .f32), (1235, .float .f32),
    (1234, .float .f32), (1233, .float .f32), (1232, .float .f32), (1231, .float .f32),
    (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32),
    (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441, (1215, .bits 32)]),
  (4858, [
    (1358, .float .f32), (1357, .float .f32), (1356, .float .f32), (1355, .float .f32),
    (1354, .float .f32), (1353, .float .f32), (1352, .float .f32), (1351, .float .f32),
    (1350, .float .f32), (1349, .float .f32), (1348, .float .f32), (1347, .float .f32),
    (1346, .float .f32), (1345, .float .f32), (1344, .float .f32), (1343, .float .f32),
    (1342, .float .f32), (1341, .float .f32), (1340, .float .f32), (1339, .float .f32),
    (1338, .float .f32), (1337, .float .f32), (1336, .float .f32), (1335, .float .f32),
    (1334, .float .f32), (1333, .float .f32), (1332, .float .f32), (1331, .float .f32),
    (1330, .float .f32), (1329, .float .f32), (1328, .float .f32), (1327, .float .f32),
    (1326, .float .f32), (1325, .float .f32), (1324, .float .f32), (1323, .float .f32),
    (1322, .float .f32), (1321, .float .f32), (1320, .float .f32), (1319, .float .f32),
    (1318, .float .f32), (1317, .float .f32), (1316, .float .f32), (1315, .float .f32),
    (1314, .float .f32), (1313, .float .f32), (1312, .float .f32), (1311, .float .f32),
    (1310, .float .f32), (1309, .float .f32), (1308, .float .f32), (1307, .float .f32),
    (1306, .float .f32), (1305, .float .f32), (1304, .float .f32), (1303, .float .f32),
    (1302, .float .f32), (1301, .float .f32), (1300, .float .f32), (1299, .float .f32),
    (1298, .float .f32), (1297, .float .f32), (1296, .float .f32), (1295, .float .f32),
    (1294, .float .f32), (1293, .float .f32), (1292, .float .f32), (1291, .float .f32),
    (1290, .float .f32), (1289, .float .f32), (1288, .float .f32), (1287, .float .f32),
    (1286, .float .f32), (1285, .float .f32), (1284, .float .f32), (1283, .float .f32),
    (1282, .float .f32), (1281, .float .f32), (1280, .float .f32), (1279, .float .f32),
    (1278, .float .f32), (1277, .float .f32), (1276, .float .f32), (1275, .float .f32),
    (1274, .float .f32), (1273, .float .f32), (1272, .float .f32), (1271, .float .f32),
    (1270, .float .f32), (1269, .float .f32), (1268, .float .f32), (1267, .float .f32),
    (1266, .float .f32), (1265, .float .f32), (1264, .float .f32), (1263, .float .f32),
    (1262, .float .f32), (1261, .float .f32), (1260, .float .f32), (1259, .float .f32),
    (1258, .float .f32), (1257, .float .f32), (1256, .float .f32), (1255, .float .f32),
    (1254, .float .f32), (1253, .float .f32), (1252, .float .f32), (1251, .float .f32),
    (1250, .float .f32), (1249, .float .f32), (1248, .float .f32), (1247, .float .f32),
    (1246, .float .f32), (1245, .float .f32), (1244, .float .f32), (1243, .float .f32),
    (1242, .float .f32), (1241, .float .f32), (1240, .float .f32), (1239, .float .f32),
    (1238, .float .f32), (1237, .float .f32), (1236, .float .f32), (1235, .float .f32),
    (1234, .float .f32), (1233, .float .f32), (1232, .float .f32), (1231, .float .f32),
    (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32),
    (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441, (1215, .bits 32)]),
  (4859, [
    (1358, .float .f32), (1357, .float .f32), (1356, .float .f32), (1355, .float .f32),
    (1354, .float .f32), (1353, .float .f32), (1352, .float .f32), (1351, .float .f32),
    (1350, .float .f32), (1349, .float .f32), (1348, .float .f32), (1347, .float .f32),
    (1346, .float .f32), (1345, .float .f32), (1344, .float .f32), (1343, .float .f32),
    (1342, .float .f32), (1341, .float .f32), (1340, .float .f32), (1339, .float .f32),
    (1338, .float .f32), (1337, .float .f32), (1336, .float .f32), (1335, .float .f32),
    (1334, .float .f32), (1333, .float .f32), (1332, .float .f32), (1331, .float .f32),
    (1330, .float .f32), (1329, .float .f32), (1328, .float .f32), (1327, .float .f32),
    (1326, .float .f32), (1325, .float .f32), (1324, .float .f32), (1323, .float .f32),
    (1322, .float .f32), (1321, .float .f32), (1320, .float .f32), (1319, .float .f32),
    (1318, .float .f32), (1317, .float .f32), (1316, .float .f32), (1315, .float .f32),
    (1314, .float .f32), (1313, .float .f32), (1312, .float .f32), (1311, .float .f32),
    (1310, .float .f32), (1309, .float .f32), (1308, .float .f32), (1307, .float .f32),
    (1306, .float .f32), (1305, .float .f32), (1304, .float .f32), (1303, .float .f32),
    (1302, .float .f32), (1301, .float .f32), (1300, .float .f32), (1299, .float .f32),
    (1298, .float .f32), (1297, .float .f32), (1296, .float .f32), (1295, .float .f32),
    (1294, .float .f32), (1293, .float .f32), (1292, .float .f32), (1291, .float .f32),
    (1290, .float .f32), (1289, .float .f32), (1288, .float .f32), (1287, .float .f32),
    (1286, .float .f32), (1285, .float .f32), (1284, .float .f32), (1283, .float .f32),
    (1282, .float .f32), (1281, .float .f32), (1280, .float .f32), (1279, .float .f32),
    (1278, .float .f32), (1277, .float .f32), (1276, .float .f32), (1275, .float .f32),
    (1274, .float .f32), (1273, .float .f32), (1272, .float .f32), (1271, .float .f32),
    (1270, .float .f32), (1269, .float .f32), (1268, .float .f32), (1267, .float .f32),
    (1266, .float .f32), (1265, .float .f32), (1264, .float .f32), (1263, .float .f32),
    (1262, .float .f32), (1261, .float .f32), (1260, .float .f32), (1259, .float .f32),
    (1258, .float .f32), (1257, .float .f32), (1256, .float .f32), (1255, .float .f32),
    (1254, .float .f32), (1253, .float .f32), (1252, .float .f32), (1251, .float .f32),
    (1250, .float .f32), (1249, .float .f32), (1248, .float .f32), (1247, .float .f32),
    (1246, .float .f32), (1245, .float .f32), (1244, .float .f32), (1243, .float .f32),
    (1242, .float .f32), (1241, .float .f32), (1240, .float .f32), (1239, .float .f32),
    (1238, .float .f32), (1237, .float .f32), (1236, .float .f32), (1235, .float .f32),
    (1234, .float .f32), (1233, .float .f32), (1232, .float .f32), (1231, .float .f32),
    (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32),
    (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441, (1215, .bits 32)]),
  (4867, [
    (1358, .float .f32), (1357, .float .f32), (1356, .float .f32), (1355, .float .f32),
    (1354, .float .f32), (1353, .float .f32), (1352, .float .f32), (1351, .float .f32),
    (1350, .float .f32), (1349, .float .f32), (1348, .float .f32), (1347, .float .f32),
    (1346, .float .f32), (1345, .float .f32), (1344, .float .f32), (1343, .float .f32),
    (1342, .float .f32), (1341, .float .f32), (1340, .float .f32), (1339, .float .f32),
    (1338, .float .f32), (1337, .float .f32), (1336, .float .f32), (1335, .float .f32),
    (1334, .float .f32), (1333, .float .f32), (1332, .float .f32), (1331, .float .f32),
    (1330, .float .f32), (1329, .float .f32), (1328, .float .f32), (1327, .float .f32),
    (1326, .float .f32), (1325, .float .f32), (1324, .float .f32), (1323, .float .f32),
    (1322, .float .f32), (1321, .float .f32), (1320, .float .f32), (1319, .float .f32),
    (1318, .float .f32), (1317, .float .f32), (1316, .float .f32), (1315, .float .f32),
    (1314, .float .f32), (1313, .float .f32), (1312, .float .f32), (1311, .float .f32),
    (1310, .float .f32), (1309, .float .f32), (1308, .float .f32), (1307, .float .f32),
    (1306, .float .f32), (1305, .float .f32), (1304, .float .f32), (1303, .float .f32),
    (1302, .float .f32), (1301, .float .f32), (1300, .float .f32), (1299, .float .f32),
    (1298, .float .f32), (1297, .float .f32), (1296, .float .f32), (1295, .float .f32),
    (1294, .float .f32), (1293, .float .f32), (1292, .float .f32), (1291, .float .f32),
    (1290, .float .f32), (1289, .float .f32), (1288, .float .f32), (1287, .float .f32),
    (1286, .float .f32), (1285, .float .f32), (1284, .float .f32), (1283, .float .f32),
    (1282, .float .f32), (1281, .float .f32), (1280, .float .f32), (1279, .float .f32),
    (1278, .float .f32), (1277, .float .f32), (1276, .float .f32), (1275, .float .f32),
    (1274, .float .f32), (1273, .float .f32), (1272, .float .f32), (1271, .float .f32),
    (1270, .float .f32), (1269, .float .f32), (1268, .float .f32), (1267, .float .f32),
    (1266, .float .f32), (1265, .float .f32), (1264, .float .f32), (1263, .float .f32),
    (1262, .float .f32), (1261, .float .f32), (1260, .float .f32), (1259, .float .f32),
    (1258, .float .f32), (1257, .float .f32), (1256, .float .f32), (1255, .float .f32),
    (1254, .float .f32), (1253, .float .f32), (1252, .float .f32), (1251, .float .f32),
    (1250, .float .f32), (1249, .float .f32), (1248, .float .f32), (1247, .float .f32),
    (1246, .float .f32), (1245, .float .f32), (1244, .float .f32), (1243, .float .f32),
    (1242, .float .f32), (1241, .float .f32), (1240, .float .f32), (1239, .float .f32),
    (1238, .float .f32), (1237, .float .f32), (1236, .float .f32), (1235, .float .f32),
    (1234, .float .f32), (1233, .float .f32), (1232, .float .f32), (1231, .float .f32),
    (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32),
    (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441, (1215, .bits 32)]),
  (4874, [
    (1358, .float .f32), (1357, .float .f32), (1356, .float .f32), (1355, .float .f32),
    (1354, .float .f32), (1353, .float .f32), (1352, .float .f32), (1351, .float .f32),
    (1350, .float .f32), (1349, .float .f32), (1348, .float .f32), (1347, .float .f32),
    (1346, .float .f32), (1345, .float .f32), (1344, .float .f32), (1343, .float .f32),
    (1342, .float .f32), (1341, .float .f32), (1340, .float .f32), (1339, .float .f32),
    (1338, .float .f32), (1337, .float .f32), (1336, .float .f32), (1335, .float .f32),
    (1334, .float .f32), (1333, .float .f32), (1332, .float .f32), (1331, .float .f32),
    (1330, .float .f32), (1329, .float .f32), (1328, .float .f32), (1327, .float .f32),
    (1326, .float .f32), (1325, .float .f32), (1324, .float .f32), (1323, .float .f32),
    (1322, .float .f32), (1321, .float .f32), (1320, .float .f32), (1319, .float .f32),
    (1318, .float .f32), (1317, .float .f32), (1316, .float .f32), (1315, .float .f32),
    (1314, .float .f32), (1313, .float .f32), (1312, .float .f32), (1311, .float .f32),
    (1310, .float .f32), (1309, .float .f32), (1308, .float .f32), (1307, .float .f32),
    (1306, .float .f32), (1305, .float .f32), (1304, .float .f32), (1303, .float .f32),
    (1302, .float .f32), (1301, .float .f32), (1300, .float .f32), (1299, .float .f32),
    (1298, .float .f32), (1297, .float .f32), (1296, .float .f32), (1295, .float .f32),
    (1294, .float .f32), (1293, .float .f32), (1292, .float .f32), (1291, .float .f32),
    (1290, .float .f32), (1289, .float .f32), (1288, .float .f32), (1287, .float .f32),
    (1286, .float .f32), (1285, .float .f32), (1284, .float .f32), (1283, .float .f32),
    (1282, .float .f32), (1281, .float .f32), (1280, .float .f32), (1279, .float .f32),
    (1278, .float .f32), (1277, .float .f32), (1276, .float .f32), (1275, .float .f32),
    (1274, .float .f32), (1273, .float .f32), (1272, .float .f32), (1271, .float .f32),
    (1270, .float .f32), (1269, .float .f32), (1268, .float .f32), (1267, .float .f32),
    (1266, .float .f32), (1265, .float .f32), (1264, .float .f32), (1263, .float .f32),
    (1262, .float .f32), (1261, .float .f32), (1260, .float .f32), (1259, .float .f32),
    (1258, .float .f32), (1257, .float .f32), (1256, .float .f32), (1255, .float .f32),
    (1254, .float .f32), (1253, .float .f32), (1252, .float .f32), (1251, .float .f32),
    (1250, .float .f32), (1249, .float .f32), (1248, .float .f32), (1247, .float .f32),
    (1246, .float .f32), (1245, .float .f32), (1244, .float .f32), (1243, .float .f32),
    (1242, .float .f32), (1241, .float .f32), (1240, .float .f32), (1239, .float .f32),
    (1238, .float .f32), (1237, .float .f32), (1236, .float .f32), (1235, .float .f32),
    (1234, .float .f32), (1233, .float .f32), (1232, .float .f32), (1231, .float .f32),
    (1230, .float .f32), (7256, .floatOrNegInf), (7132, .bits 32), (1229, .bits 32),
    (1228, .bits 32), (1226, .bits 32), (1225, .bits 32), prdS 441, (1215, .bits 32)]),
  (5109, [
    (4037, .bits 32), (7249, .bits 32), (7249, .bits 32), prdS 632, (3977, .bits 32),
    (3976, .bits 32), prdS 631, (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32),
    (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32),
    (1359, .bits 32), (7257, .float .f32), (1230, .float .f32), (7132, .bits 32),
    (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (5112, [
    (4037, .bits 32), (7249, .bits 32), (7249, .bits 32), prdS 632, (3977, .bits 32),
    (3976, .bits 32), prdS 631, (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32),
    (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32),
    (1359, .bits 32), (7257, .float .f32), (1230, .float .f32), (7132, .bits 32),
    (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (5129, [
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (4037, .bits 32), (7249, .bits 32), (7249, .bits 32), prdS 632,
    (3977, .bits 32), (3976, .bits 32), prdS 631, (7251, .floatOrNegInf), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (5146, [
    (7383, .floatPair .f32), (7384, .floatPair .f32), (7385, .floatPair .f32),
    (7386, .floatPair .f32), (7387, .floatPair .f32), (7388, .floatPair .f32),
    (7389, .floatPair .f32), (7390, .floatPair .f32), (7391, .floatPair .f32),
    (7392, .floatPair .f32), (7393, .floatPair .f32), (7394, .floatPair .f32),
    (7395, .floatPair .f32), (7396, .floatPair .f32), (7397, .floatPair .f32),
    (7398, .floatPair .f32), (7367, .floatPair .f32), (7368, .floatPair .f32),
    (7369, .floatPair .f32), (7370, .floatPair .f32), (7371, .floatPair .f32),
    (7372, .floatPair .f32), (7373, .floatPair .f32), (7374, .floatPair .f32),
    (7375, .floatPair .f32), (7376, .floatPair .f32), (7377, .floatPair .f32),
    (7378, .floatPair .f32), (7379, .floatPair .f32), (7380, .floatPair .f32),
    (7381, .floatPair .f32), (7382, .floatPair .f32), (4037, .bits 32), (7249, .bits 32),
    (7249, .bits 32), prdS 632, (3977, .bits 32), (3976, .bits 32), prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5163, [
    (7399, .floatPair .f32), (7400, .floatPair .f32), (7401, .floatPair .f32),
    (7402, .floatPair .f32), (7403, .floatPair .f32), (7404, .floatPair .f32),
    (7405, .floatPair .f32), (7406, .floatPair .f32), (7407, .floatPair .f32),
    (7408, .floatPair .f32), (7409, .floatPair .f32), (7410, .floatPair .f32),
    (7411, .floatPair .f32), (7412, .floatPair .f32), (7413, .floatPair .f32),
    (7414, .floatPair .f32), (7383, .floatPair .f32), (7384, .floatPair .f32),
    (7385, .floatPair .f32), (7386, .floatPair .f32), (7387, .floatPair .f32),
    (7388, .floatPair .f32), (7389, .floatPair .f32), (7390, .floatPair .f32),
    (7391, .floatPair .f32), (7392, .floatPair .f32), (7393, .floatPair .f32),
    (7394, .floatPair .f32), (7395, .floatPair .f32), (7396, .floatPair .f32),
    (7397, .floatPair .f32), (7398, .floatPair .f32), (7367, .floatPair .f32),
    (7368, .floatPair .f32), (7369, .floatPair .f32), (7370, .floatPair .f32),
    (7371, .floatPair .f32), (7372, .floatPair .f32), (7373, .floatPair .f32),
    (7374, .floatPair .f32), (7375, .floatPair .f32), (7376, .floatPair .f32),
    (7377, .floatPair .f32), (7378, .floatPair .f32), (7379, .floatPair .f32),
    (7380, .floatPair .f32), (7381, .floatPair .f32), (7382, .floatPair .f32), (4037, .bits 32),
    (7249, .bits 32), (7249, .bits 32), prdS 632, (3977, .bits 32), (3976, .bits 32), prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5181, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, (3977, .bits 32),
    (3976, .bits 32), prdS 631, (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32),
    (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32),
    (1359, .bits 32), (7257, .float .f32), (1230, .float .f32), (7132, .bits 32),
    (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (5189, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5194, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5199, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5204, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5209, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5214, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5219, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5224, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5229, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5234, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5239, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5244, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5249, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5254, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5259, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5264, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5269, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, prdS 631,
    (7251, .floatOrNegInf), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (5271, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), prdS 632, (7251, .floatOrNegInf),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (5278, [
    (7415, .floatPair .f32), (7416, .floatPair .f32), (7417, .floatPair .f32),
    (7418, .floatPair .f32), (7419, .floatPair .f32), (7420, .floatPair .f32),
    (7421, .floatPair .f32), (7422, .floatPair .f32), (7423, .floatPair .f32),
    (7424, .floatPair .f32), (7425, .floatPair .f32), (7426, .floatPair .f32),
    (7427, .floatPair .f32), (7428, .floatPair .f32), (7429, .floatPair .f32),
    (7430, .floatPair .f32), (7399, .floatPair .f32), (7400, .floatPair .f32),
    (7401, .floatPair .f32), (7402, .floatPair .f32), (7403, .floatPair .f32),
    (7404, .floatPair .f32), (7405, .floatPair .f32), (7406, .floatPair .f32),
    (7407, .floatPair .f32), (7408, .floatPair .f32), (7409, .floatPair .f32),
    (7410, .floatPair .f32), (7411, .floatPair .f32), (7412, .floatPair .f32),
    (7413, .floatPair .f32), (7414, .floatPair .f32), (7383, .floatPair .f32),
    (7384, .floatPair .f32), (7385, .floatPair .f32), (7386, .floatPair .f32),
    (7387, .floatPair .f32), (7388, .floatPair .f32), (7389, .floatPair .f32),
    (7390, .floatPair .f32), (7391, .floatPair .f32), (7392, .floatPair .f32),
    (7393, .floatPair .f32), (7394, .floatPair .f32), (7395, .floatPair .f32),
    (7396, .floatPair .f32), (7397, .floatPair .f32), (7398, .floatPair .f32),
    (7367, .floatPair .f32), (7368, .floatPair .f32), (7369, .floatPair .f32),
    (7370, .floatPair .f32), (7371, .floatPair .f32), (7372, .floatPair .f32),
    (7373, .floatPair .f32), (7374, .floatPair .f32), (7375, .floatPair .f32),
    (7376, .floatPair .f32), (7377, .floatPair .f32), (7378, .floatPair .f32),
    (7379, .floatPair .f32), (7380, .floatPair .f32), (7381, .floatPair .f32),
    (7382, .floatPair .f32), (7249, .bits 32), (7249, .bits 32), (7251, .floatOrNegInf),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (5682, [
    prdS 637, (7256, .floatOrNegInf), prdS 634, (7249, .bits 32), (7249, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (5683, [
    prdS 637, (7256, .floatOrNegInf), prdS 634, (7249, .bits 32), (7249, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (6508, [
    (5063, .floatData .f32), (5062, .floatData .f32), (5061, .floatData .f32),
    (5060, .floatData .f32), (5059, .floatData .f32), (5058, .floatData .f32),
    (5057, .floatData .f32), (5056, .floatData .f32), (5055, .floatData .f32),
    (5054, .floatData .f32), (5053, .floatData .f32), (5052, .floatData .f32),
    (5051, .floatData .f32), (5050, .floatData .f32), (5049, .floatData .f32),
    (5048, .floatData .f32), (8594, .floatDataPair), (8593, .floatDataPair),
    (8592, .floatDataPair), (8591, .floatDataPair), (8590, .floatDataPair),
    (8589, .floatDataPair), (8588, .floatDataPair), (8587, .floatDataPair),
    (8586, .floatDataPair), (8585, .floatDataPair), (8584, .floatDataPair),
    (8583, .floatDataPair), (8582, .floatDataPair), (8581, .floatDataPair),
    (8580, .floatDataPair), (8579, .floatDataPair), (4905, .float .f32), (8578, .floatDataPair),
    (8577, .floatDataPair), (8576, .floatDataPair), (8575, .floatDataPair),
    (8574, .floatDataPair), (8573, .floatDataPair), (8572, .floatDataPair),
    (8571, .floatDataPair), (4888, .float .f32), (4887, .float .f32), (4884, .float .f32),
    (4883, .float .f32), (4880, .float .f32), (4879, .float .f32), (4876, .float .f32),
    (4875, .float .f32), (4872, .float .f32), (4871, .float .f32), (4868, .float .f32),
    (4867, .float .f32), (4864, .float .f32), (4863, .float .f32), (4860, .float .f32),
    (4859, .float .f32), (4856, .float .f32), (4855, .float .f32), (4852, .float .f32),
    (4851, .float .f32), (4848, .float .f32), (4847, .float .f32), (4844, .float .f32),
    (4843, .float .f32), (4840, .float .f32), (4839, .float .f32), (4836, .float .f32),
    (4835, .float .f32), (4832, .float .f32), (4831, .float .f32), (4828, .float .f32),
    (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32), (9554, .floatPair .f32),
    (9553, .floatPair .f32), (9552, .floatPair .f32), (9551, .floatPair .f32),
    (9550, .floatPair .f32), (9549, .floatPair .f32), (9548, .floatPair .f32),
    (9547, .floatPair .f32), (9546, .floatPair .f32), (9545, .floatPair .f32),
    (9544, .floatPair .f32), (9543, .floatPair .f32), (9542, .floatPair .f32),
    (9541, .floatPair .f32), (9604, .floatPair .f32), (9603, .floatPair .f32),
    (9602, .floatPair .f32), (9601, .floatPair .f32), (9600, .floatPair .f32),
    (9599, .floatPair .f32), (9598, .floatPair .f32), (9597, .floatPair .f32),
    (9596, .floatPair .f32), (9595, .floatPair .f32), (9594, .floatPair .f32),
    (9593, .floatPair .f32), (9592, .floatPair .f32), (9591, .floatPair .f32),
    (9590, .floatPair .f32), (9589, .floatPair .f32), (9573, .floatPair .f32),
    (9574, .floatPair .f32), (9575, .floatPair .f32), (9576, .floatPair .f32),
    (9577, .floatPair .f32), (9578, .floatPair .f32), (9579, .floatPair .f32),
    (9580, .floatPair .f32), (9581, .floatPair .f32), (9582, .floatPair .f32),
    (9583, .floatPair .f32), (9584, .floatPair .f32), (9585, .floatPair .f32),
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32), prdS 637,
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (6517, [
    (5079, .floatData .f32), (5078, .floatData .f32), (5077, .floatData .f32),
    (5076, .floatData .f32), (5075, .floatData .f32), (5074, .floatData .f32),
    (5073, .floatData .f32), (5072, .floatData .f32), (5071, .floatData .f32),
    (5070, .floatData .f32), (5069, .floatData .f32), (5068, .floatData .f32),
    (5067, .floatData .f32), (5066, .floatData .f32), (5065, .floatData .f32),
    (5064, .floatData .f32), (8586, .floatDataPair), (8585, .floatDataPair),
    (8584, .floatDataPair), (8583, .floatDataPair), (8582, .floatDataPair),
    (8581, .floatDataPair), (8580, .floatDataPair), (8579, .floatDataPair), (4905, .float .f32),
    (8578, .floatDataPair), (8577, .floatDataPair), (8576, .floatDataPair),
    (8575, .floatDataPair), (8574, .floatDataPair), (8573, .floatDataPair),
    (8572, .floatDataPair), (8571, .floatDataPair), (4888, .float .f32), (4887, .float .f32),
    (4884, .float .f32), (4883, .float .f32), (4880, .float .f32), (4879, .float .f32),
    (4876, .float .f32), (4875, .float .f32), (4872, .float .f32), (4871, .float .f32),
    (4868, .float .f32), (4867, .float .f32), (4864, .float .f32), (4863, .float .f32),
    (4860, .float .f32), (4859, .float .f32), (4856, .float .f32), (4855, .float .f32),
    (4852, .float .f32), (4851, .float .f32), (4848, .float .f32), (4847, .float .f32),
    (4844, .float .f32), (4843, .float .f32), (4840, .float .f32), (4839, .float .f32),
    (4836, .float .f32), (4835, .float .f32), (4832, .float .f32), (4831, .float .f32),
    (4828, .float .f32), (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32),
    (9554, .floatPair .f32), (9553, .floatPair .f32), (9552, .floatPair .f32),
    (9551, .floatPair .f32), (9550, .floatPair .f32), (9549, .floatPair .f32),
    (9548, .floatPair .f32), (9547, .floatPair .f32), (9546, .floatPair .f32),
    (9545, .floatPair .f32), (9544, .floatPair .f32), (9543, .floatPair .f32),
    (9542, .floatPair .f32), (9541, .floatPair .f32), (9604, .floatPair .f32),
    (9603, .floatPair .f32), (9602, .floatPair .f32), (9601, .floatPair .f32),
    (9600, .floatPair .f32), (9599, .floatPair .f32), (9598, .floatPair .f32),
    (9597, .floatPair .f32), (9596, .floatPair .f32), (9595, .floatPair .f32),
    (9594, .floatPair .f32), (9593, .floatPair .f32), (9592, .floatPair .f32),
    (9591, .floatPair .f32), (9590, .floatPair .f32), (9589, .floatPair .f32),
    (9573, .floatPair .f32), (9574, .floatPair .f32), (9575, .floatPair .f32),
    (9576, .floatPair .f32), (9577, .floatPair .f32), (9578, .floatPair .f32),
    (9579, .floatPair .f32), (9580, .floatPair .f32), (9581, .floatPair .f32),
    (9582, .floatPair .f32), (9583, .floatPair .f32), (9584, .floatPair .f32),
    (9585, .floatPair .f32), (9586, .floatPair .f32), (9587, .floatPair .f32),
    (9588, .floatPair .f32), prdS 637, (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (6526, [
    (5095, .floatData .f32), (5094, .floatData .f32), (5093, .floatData .f32),
    (5092, .floatData .f32), (5091, .floatData .f32), (5090, .floatData .f32),
    (5089, .floatData .f32), (5088, .floatData .f32), (5087, .floatData .f32),
    (5086, .floatData .f32), (5085, .floatData .f32), (5084, .floatData .f32),
    (5083, .floatData .f32), (5082, .floatData .f32), (5081, .floatData .f32),
    (5080, .floatData .f32), (4905, .float .f32), (8578, .floatDataPair), (8577, .floatDataPair),
    (8576, .floatDataPair), (8575, .floatDataPair), (8574, .floatDataPair),
    (8573, .floatDataPair), (8572, .floatDataPair), (8571, .floatDataPair), (4888, .float .f32),
    (4887, .float .f32), (4884, .float .f32), (4883, .float .f32), (4880, .float .f32),
    (4879, .float .f32), (4876, .float .f32), (4875, .float .f32), (4872, .float .f32),
    (4871, .float .f32), (4868, .float .f32), (4867, .float .f32), (4864, .float .f32),
    (4863, .float .f32), (4860, .float .f32), (4859, .float .f32), (4856, .float .f32),
    (4855, .float .f32), (4852, .float .f32), (4851, .float .f32), (4848, .float .f32),
    (4847, .float .f32), (4844, .float .f32), (4843, .float .f32), (4840, .float .f32),
    (4839, .float .f32), (4836, .float .f32), (4835, .float .f32), (4832, .float .f32),
    (4831, .float .f32), (4828, .float .f32), (4827, .float .f32), (7252, .float .f32),
    (9555, .floatPair .f32), (9554, .floatPair .f32), (9553, .floatPair .f32),
    (9552, .floatPair .f32), (9551, .floatPair .f32), (9550, .floatPair .f32),
    (9549, .floatPair .f32), (9548, .floatPair .f32), (9547, .floatPair .f32),
    (9546, .floatPair .f32), (9545, .floatPair .f32), (9544, .floatPair .f32),
    (9543, .floatPair .f32), (9542, .floatPair .f32), (9541, .floatPair .f32),
    (9604, .floatPair .f32), (9603, .floatPair .f32), (9602, .floatPair .f32),
    (9601, .floatPair .f32), (9600, .floatPair .f32), (9599, .floatPair .f32),
    (9598, .floatPair .f32), (9597, .floatPair .f32), (9596, .floatPair .f32),
    (9595, .floatPair .f32), (9594, .floatPair .f32), (9593, .floatPair .f32),
    (9592, .floatPair .f32), (9591, .floatPair .f32), (9590, .floatPair .f32),
    (9589, .floatPair .f32), (9573, .floatPair .f32), (9574, .floatPair .f32),
    (9575, .floatPair .f32), (9576, .floatPair .f32), (9577, .floatPair .f32),
    (9578, .floatPair .f32), (9579, .floatPair .f32), (9580, .floatPair .f32),
    (9581, .floatPair .f32), (9582, .floatPair .f32), (9583, .floatPair .f32),
    (9584, .floatPair .f32), (9585, .floatPair .f32), (9586, .floatPair .f32),
    (9587, .floatPair .f32), (9588, .floatPair .f32), prdS 637, (7256, .floatOrNegInf),
    (7249, .bits 32), (7249, .bits 32), (7258, .bits 32), (7258, .bits 32), (7250, .bits 32),
    (7253, .bits 32), (7253, .bits 32), (1361, .bits 32), (7248, .bits 32), (1359, .bits 32),
    (7257, .float .f32), (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441,
    (1215, .bits 32)]),
  (6527, [
    (4905, .float .f32), (8578, .floatDataPair), (8577, .floatDataPair), (8576, .floatDataPair),
    (8575, .floatDataPair), (8574, .floatDataPair), (8573, .floatDataPair),
    (8572, .floatDataPair), (8571, .floatDataPair), (4888, .float .f32), (4887, .float .f32),
    (4884, .float .f32), (4883, .float .f32), (4880, .float .f32), (4879, .float .f32),
    (4876, .float .f32), (4875, .float .f32), (4872, .float .f32), (4871, .float .f32),
    (4868, .float .f32), (4867, .float .f32), (4864, .float .f32), (4863, .float .f32),
    (4860, .float .f32), (4859, .float .f32), (4856, .float .f32), (4855, .float .f32),
    (4852, .float .f32), (4851, .float .f32), (4848, .float .f32), (4847, .float .f32),
    (4844, .float .f32), (4843, .float .f32), (4840, .float .f32), (4839, .float .f32),
    (4836, .float .f32), (4835, .float .f32), (4832, .float .f32), (4831, .float .f32),
    (4828, .float .f32), (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32),
    (9554, .floatPair .f32), (9553, .floatPair .f32), (9552, .floatPair .f32),
    (9551, .floatPair .f32), (9550, .floatPair .f32), (9549, .floatPair .f32),
    (9548, .floatPair .f32), (9547, .floatPair .f32), (9546, .floatPair .f32),
    (9545, .floatPair .f32), (9544, .floatPair .f32), (9543, .floatPair .f32),
    (9542, .floatPair .f32), (9541, .floatPair .f32), (9604, .floatPair .f32),
    (9603, .floatPair .f32), (9602, .floatPair .f32), (9601, .floatPair .f32),
    (9600, .floatPair .f32), (9599, .floatPair .f32), (9598, .floatPair .f32),
    (9597, .floatPair .f32), (9596, .floatPair .f32), (9595, .floatPair .f32),
    (9594, .floatPair .f32), (9593, .floatPair .f32), (9592, .floatPair .f32),
    (9591, .floatPair .f32), (9590, .floatPair .f32), (9589, .floatPair .f32),
    (9573, .floatPair .f32), (9574, .floatPair .f32), (9575, .floatPair .f32),
    (9576, .floatPair .f32), (9577, .floatPair .f32), (9578, .floatPair .f32),
    (9579, .floatPair .f32), (9580, .floatPair .f32), (9581, .floatPair .f32),
    (9582, .floatPair .f32), (9583, .floatPair .f32), (9584, .floatPair .f32),
    (9585, .floatPair .f32), (9586, .floatPair .f32), (9587, .floatPair .f32),
    (9588, .floatPair .f32), prdS 637, (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (6532, [
    (4905, .float .f32), (8578, .floatDataPair), (8577, .floatDataPair), (8576, .floatDataPair),
    (8575, .floatDataPair), (8574, .floatDataPair), (8573, .floatDataPair),
    (8572, .floatDataPair), (8571, .floatDataPair), (4888, .float .f32), (4887, .float .f32),
    (4884, .float .f32), (4883, .float .f32), (4880, .float .f32), (4879, .float .f32),
    (4876, .float .f32), (4875, .float .f32), (4872, .float .f32), (4871, .float .f32),
    (4868, .float .f32), (4867, .float .f32), (4864, .float .f32), (4863, .float .f32),
    (4860, .float .f32), (4859, .float .f32), (4856, .float .f32), (4855, .float .f32),
    (4852, .float .f32), (4851, .float .f32), (4848, .float .f32), (4847, .float .f32),
    (4844, .float .f32), (4843, .float .f32), (4840, .float .f32), (4839, .float .f32),
    (4836, .float .f32), (4835, .float .f32), (4832, .float .f32), (4831, .float .f32),
    (4828, .float .f32), (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32),
    (9554, .floatPair .f32), (9553, .floatPair .f32), (9552, .floatPair .f32),
    (9551, .floatPair .f32), (9550, .floatPair .f32), (9549, .floatPair .f32),
    (9548, .floatPair .f32), (9547, .floatPair .f32), (9546, .floatPair .f32),
    (9545, .floatPair .f32), (9544, .floatPair .f32), (9543, .floatPair .f32),
    (9542, .floatPair .f32), (9541, .floatPair .f32), (9604, .floatPair .f32),
    (9603, .floatPair .f32), (9602, .floatPair .f32), (9601, .floatPair .f32),
    (9600, .floatPair .f32), (9599, .floatPair .f32), (9598, .floatPair .f32),
    (9597, .floatPair .f32), (9596, .floatPair .f32), (9595, .floatPair .f32),
    (9594, .floatPair .f32), (9593, .floatPair .f32), (9592, .floatPair .f32),
    (9591, .floatPair .f32), (9590, .floatPair .f32), (9589, .floatPair .f32),
    (9573, .floatPair .f32), (9574, .floatPair .f32), (9575, .floatPair .f32),
    (9576, .floatPair .f32), (9577, .floatPair .f32), (9578, .floatPair .f32),
    (9579, .floatPair .f32), (9580, .floatPair .f32), (9581, .floatPair .f32),
    (9582, .floatPair .f32), (9583, .floatPair .f32), (9584, .floatPair .f32),
    (9585, .floatPair .f32), (9586, .floatPair .f32), (9587, .floatPair .f32),
    (9588, .floatPair .f32), (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (6541, [
    (5114, .floatData .f32), (5113, .floatData .f32), (5112, .floatData .f32),
    (5111, .floatData .f32), (5110, .floatData .f32), (5109, .floatData .f32),
    (5108, .floatData .f32), (5107, .floatData .f32), (5106, .floatData .f32),
    (5105, .floatData .f32), (5104, .floatData .f32), (5103, .floatData .f32),
    (5102, .floatData .f32), (5101, .floatData .f32), (5100, .floatData .f32),
    (5099, .floatData .f32), (4905, .float .f32), (4888, .float .f32), (4887, .float .f32),
    (4884, .float .f32), (4883, .float .f32), (4880, .float .f32), (4879, .float .f32),
    (4876, .float .f32), (4875, .float .f32), (4872, .float .f32), (4871, .float .f32),
    (4868, .float .f32), (4867, .float .f32), (4864, .float .f32), (4863, .float .f32),
    (4860, .float .f32), (4859, .float .f32), (4856, .float .f32), (4855, .float .f32),
    (4852, .float .f32), (4851, .float .f32), (4848, .float .f32), (4847, .float .f32),
    (4844, .float .f32), (4843, .float .f32), (4840, .float .f32), (4839, .float .f32),
    (4836, .float .f32), (4835, .float .f32), (4832, .float .f32), (4831, .float .f32),
    (4828, .float .f32), (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32),
    (9554, .floatPair .f32), (9553, .floatPair .f32), (9552, .floatPair .f32),
    (9551, .floatPair .f32), (9550, .floatPair .f32), (9549, .floatPair .f32),
    (9548, .floatPair .f32), (9547, .floatPair .f32), (9546, .floatPair .f32),
    (9545, .floatPair .f32), (9544, .floatPair .f32), (9543, .floatPair .f32),
    (9542, .floatPair .f32), (9541, .floatPair .f32), (9604, .floatPair .f32),
    (9603, .floatPair .f32), (9602, .floatPair .f32), (9601, .floatPair .f32),
    (9600, .floatPair .f32), (9599, .floatPair .f32), (9598, .floatPair .f32),
    (9597, .floatPair .f32), (9596, .floatPair .f32), (9595, .floatPair .f32),
    (9594, .floatPair .f32), (9593, .floatPair .f32), (9592, .floatPair .f32),
    (9591, .floatPair .f32), (9590, .floatPair .f32), (9589, .floatPair .f32),
    (9573, .floatPair .f32), (9574, .floatPair .f32), (9575, .floatPair .f32),
    (9576, .floatPair .f32), (9577, .floatPair .f32), (9578, .floatPair .f32),
    (9579, .floatPair .f32), (9580, .floatPair .f32), (9581, .floatPair .f32),
    (9582, .floatPair .f32), (9583, .floatPair .f32), (9584, .floatPair .f32),
    (9585, .floatPair .f32), (9586, .floatPair .f32), (9587, .floatPair .f32),
    (9588, .floatPair .f32), (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32),
    (7258, .bits 32), (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32),
    (1361, .bits 32), (7248, .bits 32), (1359, .bits 32), (7257, .float .f32),
    (1230, .float .f32), (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (6542, [
    (4905, .float .f32), (4888, .float .f32), (4887, .float .f32), (4884, .float .f32),
    (4883, .float .f32), (4880, .float .f32), (4879, .float .f32), (4876, .float .f32),
    (4875, .float .f32), (4872, .float .f32), (4871, .float .f32), (4868, .float .f32),
    (4867, .float .f32), (4864, .float .f32), (4863, .float .f32), (4860, .float .f32),
    (4859, .float .f32), (4856, .float .f32), (4855, .float .f32), (4852, .float .f32),
    (4851, .float .f32), (4848, .float .f32), (4847, .float .f32), (4844, .float .f32),
    (4843, .float .f32), (4840, .float .f32), (4839, .float .f32), (4836, .float .f32),
    (4835, .float .f32), (4832, .float .f32), (4831, .float .f32), (4828, .float .f32),
    (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32), (9554, .floatPair .f32),
    (9553, .floatPair .f32), (9552, .floatPair .f32), (9551, .floatPair .f32),
    (9550, .floatPair .f32), (9549, .floatPair .f32), (9548, .floatPair .f32),
    (9547, .floatPair .f32), (9546, .floatPair .f32), (9545, .floatPair .f32),
    (9544, .floatPair .f32), (9543, .floatPair .f32), (9542, .floatPair .f32),
    (9541, .floatPair .f32), (9604, .floatPair .f32), (9603, .floatPair .f32),
    (9602, .floatPair .f32), (9601, .floatPair .f32), (9600, .floatPair .f32),
    (9599, .floatPair .f32), (9598, .floatPair .f32), (9597, .floatPair .f32),
    (9596, .floatPair .f32), (9595, .floatPair .f32), (9594, .floatPair .f32),
    (9593, .floatPair .f32), (9592, .floatPair .f32), (9591, .floatPair .f32),
    (9590, .floatPair .f32), (9589, .floatPair .f32), (9573, .floatPair .f32),
    (9574, .floatPair .f32), (9575, .floatPair .f32), (9576, .floatPair .f32),
    (9577, .floatPair .f32), (9578, .floatPair .f32), (9579, .floatPair .f32),
    (9580, .floatPair .f32), (9581, .floatPair .f32), (9582, .floatPair .f32),
    (9583, .floatPair .f32), (9584, .floatPair .f32), (9585, .floatPair .f32),
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32),
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (6543, [
    (4905, .float .f32), (4888, .float .f32), (4887, .float .f32), (4884, .float .f32),
    (4883, .float .f32), (4880, .float .f32), (4879, .float .f32), (4876, .float .f32),
    (4875, .float .f32), (4872, .float .f32), (4871, .float .f32), (4868, .float .f32),
    (4867, .float .f32), (4864, .float .f32), (4863, .float .f32), (4860, .float .f32),
    (4859, .float .f32), (4856, .float .f32), (4855, .float .f32), (4852, .float .f32),
    (4851, .float .f32), (4848, .float .f32), (4847, .float .f32), (4844, .float .f32),
    (4843, .float .f32), (4840, .float .f32), (4839, .float .f32), (4836, .float .f32),
    (4835, .float .f32), (4832, .float .f32), (4831, .float .f32), (4828, .float .f32),
    (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32), (9554, .floatPair .f32),
    (9553, .floatPair .f32), (9552, .floatPair .f32), (9551, .floatPair .f32),
    (9550, .floatPair .f32), (9549, .floatPair .f32), (9548, .floatPair .f32),
    (9547, .floatPair .f32), (9546, .floatPair .f32), (9545, .floatPair .f32),
    (9544, .floatPair .f32), (9543, .floatPair .f32), (9542, .floatPair .f32),
    (9541, .floatPair .f32), (9604, .floatPair .f32), (9603, .floatPair .f32),
    (9602, .floatPair .f32), (9601, .floatPair .f32), (9600, .floatPair .f32),
    (9599, .floatPair .f32), (9598, .floatPair .f32), (9597, .floatPair .f32),
    (9596, .floatPair .f32), (9595, .floatPair .f32), (9594, .floatPair .f32),
    (9593, .floatPair .f32), (9592, .floatPair .f32), (9591, .floatPair .f32),
    (9590, .floatPair .f32), (9589, .floatPair .f32), (9573, .floatPair .f32),
    (9574, .floatPair .f32), (9575, .floatPair .f32), (9576, .floatPair .f32),
    (9577, .floatPair .f32), (9578, .floatPair .f32), (9579, .floatPair .f32),
    (9580, .floatPair .f32), (9581, .floatPair .f32), (9582, .floatPair .f32),
    (9583, .floatPair .f32), (9584, .floatPair .f32), (9585, .floatPair .f32),
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32),
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (6544, [
    (4905, .float .f32), (4888, .float .f32), (4887, .float .f32), (4884, .float .f32),
    (4883, .float .f32), (4880, .float .f32), (4879, .float .f32), (4876, .float .f32),
    (4875, .float .f32), (4872, .float .f32), (4871, .float .f32), (4868, .float .f32),
    (4867, .float .f32), (4864, .float .f32), (4863, .float .f32), (4860, .float .f32),
    (4859, .float .f32), (4856, .float .f32), (4855, .float .f32), (4852, .float .f32),
    (4851, .float .f32), (4848, .float .f32), (4847, .float .f32), (4844, .float .f32),
    (4843, .float .f32), (4840, .float .f32), (4839, .float .f32), (4836, .float .f32),
    (4835, .float .f32), (4832, .float .f32), (4831, .float .f32), (4828, .float .f32),
    (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32), (9554, .floatPair .f32),
    (9553, .floatPair .f32), (9552, .floatPair .f32), (9551, .floatPair .f32),
    (9550, .floatPair .f32), (9549, .floatPair .f32), (9548, .floatPair .f32),
    (9547, .floatPair .f32), (9546, .floatPair .f32), (9545, .floatPair .f32),
    (9544, .floatPair .f32), (9543, .floatPair .f32), (9542, .floatPair .f32),
    (9541, .floatPair .f32), (9604, .floatPair .f32), (9603, .floatPair .f32),
    (9602, .floatPair .f32), (9601, .floatPair .f32), (9600, .floatPair .f32),
    (9599, .floatPair .f32), (9598, .floatPair .f32), (9597, .floatPair .f32),
    (9596, .floatPair .f32), (9595, .floatPair .f32), (9594, .floatPair .f32),
    (9593, .floatPair .f32), (9592, .floatPair .f32), (9591, .floatPair .f32),
    (9590, .floatPair .f32), (9589, .floatPair .f32), (9573, .floatPair .f32),
    (9574, .floatPair .f32), (9575, .floatPair .f32), (9576, .floatPair .f32),
    (9577, .floatPair .f32), (9578, .floatPair .f32), (9579, .floatPair .f32),
    (9580, .floatPair .f32), (9581, .floatPair .f32), (9582, .floatPair .f32),
    (9583, .floatPair .f32), (9584, .floatPair .f32), (9585, .floatPair .f32),
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32),
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (6552, [
    (4905, .float .f32), (4888, .float .f32), (4887, .float .f32), (4884, .float .f32),
    (4883, .float .f32), (4880, .float .f32), (4879, .float .f32), (4876, .float .f32),
    (4875, .float .f32), (4872, .float .f32), (4871, .float .f32), (4868, .float .f32),
    (4867, .float .f32), (4864, .float .f32), (4863, .float .f32), (4860, .float .f32),
    (4859, .float .f32), (4856, .float .f32), (4855, .float .f32), (4852, .float .f32),
    (4851, .float .f32), (4848, .float .f32), (4847, .float .f32), (4844, .float .f32),
    (4843, .float .f32), (4840, .float .f32), (4839, .float .f32), (4836, .float .f32),
    (4835, .float .f32), (4832, .float .f32), (4831, .float .f32), (4828, .float .f32),
    (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32), (9554, .floatPair .f32),
    (9553, .floatPair .f32), (9552, .floatPair .f32), (9551, .floatPair .f32),
    (9550, .floatPair .f32), (9549, .floatPair .f32), (9548, .floatPair .f32),
    (9547, .floatPair .f32), (9546, .floatPair .f32), (9545, .floatPair .f32),
    (9544, .floatPair .f32), (9543, .floatPair .f32), (9542, .floatPair .f32),
    (9541, .floatPair .f32), (9604, .floatPair .f32), (9603, .floatPair .f32),
    (9602, .floatPair .f32), (9601, .floatPair .f32), (9600, .floatPair .f32),
    (9599, .floatPair .f32), (9598, .floatPair .f32), (9597, .floatPair .f32),
    (9596, .floatPair .f32), (9595, .floatPair .f32), (9594, .floatPair .f32),
    (9593, .floatPair .f32), (9592, .floatPair .f32), (9591, .floatPair .f32),
    (9590, .floatPair .f32), (9589, .floatPair .f32), (9573, .floatPair .f32),
    (9574, .floatPair .f32), (9575, .floatPair .f32), (9576, .floatPair .f32),
    (9577, .floatPair .f32), (9578, .floatPair .f32), (9579, .floatPair .f32),
    (9580, .floatPair .f32), (9581, .floatPair .f32), (9582, .floatPair .f32),
    (9583, .floatPair .f32), (9584, .floatPair .f32), (9585, .floatPair .f32),
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32),
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (6558, [
    (4905, .float .f32), (4888, .float .f32), (4887, .float .f32), (4884, .float .f32),
    (4883, .float .f32), (4880, .float .f32), (4879, .float .f32), (4876, .float .f32),
    (4875, .float .f32), (4872, .float .f32), (4871, .float .f32), (4868, .float .f32),
    (4867, .float .f32), (4864, .float .f32), (4863, .float .f32), (4860, .float .f32),
    (4859, .float .f32), (4856, .float .f32), (4855, .float .f32), (4852, .float .f32),
    (4851, .float .f32), (4848, .float .f32), (4847, .float .f32), (4844, .float .f32),
    (4843, .float .f32), (4840, .float .f32), (4839, .float .f32), (4836, .float .f32),
    (4835, .float .f32), (4832, .float .f32), (4831, .float .f32), (4828, .float .f32),
    (4827, .float .f32), (7252, .float .f32), (9555, .floatPair .f32), (9554, .floatPair .f32),
    (9553, .floatPair .f32), (9552, .floatPair .f32), (9551, .floatPair .f32),
    (9550, .floatPair .f32), (9549, .floatPair .f32), (9548, .floatPair .f32),
    (9547, .floatPair .f32), (9546, .floatPair .f32), (9545, .floatPair .f32),
    (9544, .floatPair .f32), (9543, .floatPair .f32), (9542, .floatPair .f32),
    (9541, .floatPair .f32), (9604, .floatPair .f32), (9603, .floatPair .f32),
    (9602, .floatPair .f32), (9601, .floatPair .f32), (9600, .floatPair .f32),
    (9599, .floatPair .f32), (9598, .floatPair .f32), (9597, .floatPair .f32),
    (9596, .floatPair .f32), (9595, .floatPair .f32), (9594, .floatPair .f32),
    (9593, .floatPair .f32), (9592, .floatPair .f32), (9591, .floatPair .f32),
    (9590, .floatPair .f32), (9589, .floatPair .f32), (9573, .floatPair .f32),
    (9574, .floatPair .f32), (9575, .floatPair .f32), (9576, .floatPair .f32),
    (9577, .floatPair .f32), (9578, .floatPair .f32), (9579, .floatPair .f32),
    (9580, .floatPair .f32), (9581, .floatPair .f32), (9582, .floatPair .f32),
    (9583, .floatPair .f32), (9584, .floatPair .f32), (9585, .floatPair .f32),
    (9586, .floatPair .f32), (9587, .floatPair .f32), (9588, .floatPair .f32),
    (7256, .floatOrNegInf), (7249, .bits 32), (7249, .bits 32), (7258, .bits 32),
    (7258, .bits 32), (7250, .bits 32), (7253, .bits 32), (7253, .bits 32), (1361, .bits 32),
    (7248, .bits 32), (1359, .bits 32), (7257, .float .f32), (1230, .float .f32),
    (7132, .bits 32), (1229, .bits 32), prdS 441, (1215, .bits 32)]),
  (6676, [
    (5177, .bits 32), (5176, .bits 32), (7255, .floatOrNegInf), (7133, .bits 32),
    (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)]),
  (6679, [
    (5177, .bits 32), (5176, .bits 32), (7255, .floatOrNegInf), (7133, .bits 32),
    (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)]),
  (6696, [
    (8690, .floatPair .f32), (8689, .floatPair .f32), (8688, .floatPair .f32),
    (8687, .floatPair .f32), (7431, .floatPair .f32), (7432, .floatPair .f32),
    (7433, .floatPair .f32), (7434, .floatPair .f32), (7435, .floatPair .f32),
    (7436, .floatPair .f32), (7437, .floatPair .f32), (7438, .floatPair .f32),
    (7439, .floatPair .f32), (7440, .floatPair .f32), (7441, .floatPair .f32),
    (7442, .floatPair .f32), (5177, .bits 32), (5176, .bits 32), (7255, .floatOrNegInf),
    (7133, .bits 32), (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)]),
  (6713, [
    (7443, .floatPair .f32), (7444, .floatPair .f32), (7445, .floatPair .f32),
    (7446, .floatPair .f32), (7447, .floatPair .f32), (7448, .floatPair .f32),
    (7449, .floatPair .f32), (7450, .floatPair .f32), (7451, .floatPair .f32),
    (7452, .floatPair .f32), (7453, .floatPair .f32), (7454, .floatPair .f32),
    (7455, .floatPair .f32), (7456, .floatPair .f32), (7457, .floatPair .f32),
    (7458, .floatPair .f32), (8690, .floatPair .f32), (8689, .floatPair .f32),
    (8688, .floatPair .f32), (8687, .floatPair .f32), (7431, .floatPair .f32),
    (7432, .floatPair .f32), (7433, .floatPair .f32), (7434, .floatPair .f32),
    (7435, .floatPair .f32), (7436, .floatPair .f32), (7437, .floatPair .f32),
    (7438, .floatPair .f32), (7439, .floatPair .f32), (7440, .floatPair .f32),
    (7441, .floatPair .f32), (7442, .floatPair .f32), (5177, .bits 32), (5176, .bits 32),
    (7255, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32), (7253, .bits 32),
    (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441, (1215, .bits 32)]),
  (6730, [
    (7459, .floatPair .f32), (7460, .floatPair .f32), (7461, .floatPair .f32),
    (7462, .floatPair .f32), (7463, .floatPair .f32), (7464, .floatPair .f32),
    (7465, .floatPair .f32), (7466, .floatPair .f32), (7467, .floatPair .f32),
    (7468, .floatPair .f32), (7469, .floatPair .f32), (7470, .floatPair .f32),
    (7471, .floatPair .f32), (7472, .floatPair .f32), (7473, .floatPair .f32),
    (7474, .floatPair .f32), (7443, .floatPair .f32), (7444, .floatPair .f32),
    (7445, .floatPair .f32), (7446, .floatPair .f32), (7447, .floatPair .f32),
    (7448, .floatPair .f32), (7449, .floatPair .f32), (7450, .floatPair .f32),
    (7451, .floatPair .f32), (7452, .floatPair .f32), (7453, .floatPair .f32),
    (7454, .floatPair .f32), (7455, .floatPair .f32), (7456, .floatPair .f32),
    (7457, .floatPair .f32), (7458, .floatPair .f32), (8690, .floatPair .f32),
    (8689, .floatPair .f32), (8688, .floatPair .f32), (8687, .floatPair .f32),
    (7431, .floatPair .f32), (7432, .floatPair .f32), (7433, .floatPair .f32),
    (7434, .floatPair .f32), (7435, .floatPair .f32), (7436, .floatPair .f32),
    (7437, .floatPair .f32), (7438, .floatPair .f32), (7439, .floatPair .f32),
    (7440, .floatPair .f32), (7441, .floatPair .f32), (7442, .floatPair .f32), (5177, .bits 32),
    (5176, .bits 32), (7255, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32),
    (7253, .bits 32), (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441,
    (1215, .bits 32)]),
  (6890, [
    (7256, .floatOrNegInf), (7475, .floatPair .f32), (7476, .floatPair .f32),
    (7477, .floatPair .f32), (7478, .floatPair .f32), (7479, .floatPair .f32),
    (7480, .floatPair .f32), (7481, .floatPair .f32), (7482, .floatPair .f32),
    (7483, .floatPair .f32), (7484, .floatPair .f32), (7485, .floatPair .f32),
    (7486, .floatPair .f32), (7487, .floatPair .f32), (7488, .floatPair .f32),
    (7489, .floatPair .f32), (7490, .floatPair .f32), (7459, .floatPair .f32),
    (7460, .floatPair .f32), (7461, .floatPair .f32), (7462, .floatPair .f32),
    (7463, .floatPair .f32), (7464, .floatPair .f32), (7465, .floatPair .f32),
    (7466, .floatPair .f32), (7467, .floatPair .f32), (7468, .floatPair .f32),
    (7469, .floatPair .f32), (7470, .floatPair .f32), (7471, .floatPair .f32),
    (7472, .floatPair .f32), (7473, .floatPair .f32), (7474, .floatPair .f32),
    (7443, .floatPair .f32), (7444, .floatPair .f32), (7445, .floatPair .f32),
    (7446, .floatPair .f32), (7447, .floatPair .f32), (7448, .floatPair .f32),
    (7449, .floatPair .f32), (7450, .floatPair .f32), (7451, .floatPair .f32),
    (7452, .floatPair .f32), (7453, .floatPair .f32), (7454, .floatPair .f32),
    (7455, .floatPair .f32), (7456, .floatPair .f32), (7457, .floatPair .f32),
    (7458, .floatPair .f32), (8690, .floatPair .f32), (8689, .floatPair .f32),
    (8688, .floatPair .f32), (8687, .floatPair .f32), (7431, .floatPair .f32),
    (7432, .floatPair .f32), (7433, .floatPair .f32), (7434, .floatPair .f32),
    (7435, .floatPair .f32), (7436, .floatPair .f32), (7437, .floatPair .f32),
    (7438, .floatPair .f32), (7439, .floatPair .f32), (7440, .floatPair .f32),
    (7441, .floatPair .f32), (7442, .floatPair .f32), (7133, .bits 32), (7254, .bits 32),
    (7253, .bits 32), (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441,
    (1215, .bits 32)]),
  (6891, [
    (7256, .floatOrNegInf), (7475, .floatPair .f32), (7476, .floatPair .f32),
    (7477, .floatPair .f32), (7478, .floatPair .f32), (7479, .floatPair .f32),
    (7480, .floatPair .f32), (7481, .floatPair .f32), (7482, .floatPair .f32),
    (7483, .floatPair .f32), (7484, .floatPair .f32), (7485, .floatPair .f32),
    (7486, .floatPair .f32), (7487, .floatPair .f32), (7488, .floatPair .f32),
    (7489, .floatPair .f32), (7490, .floatPair .f32), (7459, .floatPair .f32),
    (7460, .floatPair .f32), (7461, .floatPair .f32), (7462, .floatPair .f32),
    (7463, .floatPair .f32), (7464, .floatPair .f32), (7465, .floatPair .f32),
    (7466, .floatPair .f32), (7467, .floatPair .f32), (7468, .floatPair .f32),
    (7469, .floatPair .f32), (7470, .floatPair .f32), (7471, .floatPair .f32),
    (7472, .floatPair .f32), (7473, .floatPair .f32), (7474, .floatPair .f32),
    (7443, .floatPair .f32), (7444, .floatPair .f32), (7445, .floatPair .f32),
    (7446, .floatPair .f32), (7447, .floatPair .f32), (7448, .floatPair .f32),
    (7449, .floatPair .f32), (7450, .floatPair .f32), (7451, .floatPair .f32),
    (7452, .floatPair .f32), (7453, .floatPair .f32), (7454, .floatPair .f32),
    (7455, .floatPair .f32), (7456, .floatPair .f32), (7457, .floatPair .f32),
    (7458, .floatPair .f32), (8690, .floatPair .f32), (8689, .floatPair .f32),
    (8688, .floatPair .f32), (8687, .floatPair .f32), (7431, .floatPair .f32),
    (7432, .floatPair .f32), (7433, .floatPair .f32), (7434, .floatPair .f32),
    (7435, .floatPair .f32), (7436, .floatPair .f32), (7437, .floatPair .f32),
    (7438, .floatPair .f32), (7439, .floatPair .f32), (7440, .floatPair .f32),
    (7441, .floatPair .f32), (7442, .floatPair .f32), (7133, .bits 32), (7254, .bits 32),
    (7253, .bits 32), (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441,
    (1215, .bits 32)]),
  (7416, [
    (5748, .floatData .f32), (5747, .floatData .f32), (5746, .floatData .f32),
    (5745, .floatData .f32), (5744, .floatData .f32), (5743, .floatData .f32),
    (5742, .floatData .f32), (5741, .floatData .f32), (5740, .floatData .f32),
    (5739, .floatData .f32), (5738, .floatData .f32), (5737, .floatData .f32),
    (5736, .floatData .f32), (5735, .floatData .f32), (5734, .floatData .f32),
    (5733, .floatData .f32), (8849, .floatDataPair), (8848, .floatDataPair),
    (8847, .floatDataPair), (8846, .floatDataPair), (8845, .floatDataPair),
    (8844, .floatDataPair), (8843, .floatDataPair), (8842, .floatDataPair), (1604, .float .f32),
    (1603, .float .f32), (1602, .float .f32), (1601, .float .f32), (1600, .float .f32),
    (1599, .float .f32), (1598, .float .f32), (1597, .float .f32), (1596, .float .f32),
    (1595, .float .f32), (1594, .float .f32), (1593, .float .f32), (1592, .float .f32),
    (1591, .float .f32), (1590, .float .f32), (1589, .float .f32), (1588, .float .f32),
    (1587, .float .f32), (1586, .float .f32), (1585, .float .f32), (1584, .float .f32),
    (1583, .float .f32), (1582, .float .f32), (1581, .float .f32), (1580, .float .f32),
    (1579, .float .f32), (1578, .float .f32), (1577, .float .f32), (1576, .float .f32),
    (1575, .float .f32), (1574, .float .f32), (1573, .float .f32), (8841, .floatDataPair),
    (8840, .floatDataPair), (8839, .floatDataPair), (8838, .floatDataPair),
    (8837, .floatDataPair), (8836, .floatDataPair), (8835, .floatDataPair),
    (8834, .floatDataPair), (5170, .float .f32), (5173, .float .f32), (5164, .float .f32),
    (5167, .float .f32), (1572, .float .f32), (1571, .float .f32), (1570, .float .f32),
    (1569, .float .f32), (1568, .float .f32), (1567, .float .f32), (1566, .float .f32),
    (1565, .float .f32), (1564, .float .f32), (1563, .float .f32), (1562, .float .f32),
    (1561, .float .f32), (5158, .float .f32), (5161, .float .f32), (5152, .float .f32),
    (5155, .float .f32), (1560, .float .f32), (1559, .float .f32), (1558, .float .f32),
    (1557, .float .f32), (1556, .float .f32), (1555, .float .f32), (1554, .float .f32),
    (1553, .float .f32), (1552, .float .f32), (1551, .float .f32), (1550, .float .f32),
    (1549, .float .f32), (8805, .floatDataPair), (8804, .floatDataPair), (8803, .floatDataPair),
    (8802, .floatDataPair), (8801, .floatDataPair), (8800, .floatDataPair),
    (8799, .floatDataPair), (8798, .floatDataPair), (5146, .float .f32), (5149, .float .f32),
    (5140, .float .f32), (5143, .float .f32), (1548, .float .f32), (1547, .float .f32),
    (1546, .float .f32), (1545, .float .f32), (1544, .float .f32), (1543, .float .f32),
    (1542, .float .f32), (1541, .float .f32), (1540, .float .f32), (1539, .float .f32),
    (1538, .float .f32), (1537, .float .f32), (5134, .float .f32), (5137, .float .f32),
    (5128, .float .f32), (5131, .float .f32), (1536, .float .f32), (1535, .float .f32),
    (1534, .float .f32), (1533, .float .f32), (1532, .float .f32), (1531, .float .f32),
    (1530, .float .f32), (1529, .float .f32), (1528, .float .f32), (1527, .float .f32),
    (1526, .float .f32), (1525, .float .f32), (1524, .float .f32), (1523, .float .f32),
    (1522, .float .f32), (1521, .float .f32), (1520, .float .f32), (1519, .float .f32),
    (1518, .float .f32), (1517, .float .f32), (1516, .float .f32), (1515, .float .f32),
    (1514, .float .f32), (1513, .float .f32), (1512, .float .f32), (1511, .float .f32),
    (1510, .float .f32), (1509, .float .f32), (1508, .float .f32), (1507, .float .f32),
    (1506, .float .f32), (1505, .float .f32), (1504, .float .f32), (1503, .float .f32),
    (1502, .float .f32), (1501, .float .f32), (1500, .float .f32), (1499, .float .f32),
    (1498, .float .f32), (1497, .float .f32), (1496, .float .f32), (1495, .float .f32),
    (1494, .float .f32), (1493, .float .f32), (7256, .floatOrNegInf), (7133, .bits 32),
    (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)]),
  (7425, [
    (5764, .floatData .f32), (5763, .floatData .f32), (5762, .floatData .f32),
    (5761, .floatData .f32), (5760, .floatData .f32), (5759, .floatData .f32),
    (5758, .floatData .f32), (5757, .floatData .f32), (5756, .floatData .f32),
    (5755, .floatData .f32), (5754, .floatData .f32), (5753, .floatData .f32),
    (5752, .floatData .f32), (5751, .floatData .f32), (5750, .floatData .f32),
    (5749, .floatData .f32), (8849, .floatDataPair), (8848, .floatDataPair),
    (8847, .floatDataPair), (8846, .floatDataPair), (8845, .floatDataPair),
    (8844, .floatDataPair), (8843, .floatDataPair), (8842, .floatDataPair), (1604, .float .f32),
    (1603, .float .f32), (1602, .float .f32), (1601, .float .f32), (1600, .float .f32),
    (1599, .float .f32), (1598, .float .f32), (1597, .float .f32), (1596, .float .f32),
    (1595, .float .f32), (1594, .float .f32), (1593, .float .f32), (1592, .float .f32),
    (1591, .float .f32), (1590, .float .f32), (1589, .float .f32), (1588, .float .f32),
    (1587, .float .f32), (1586, .float .f32), (1585, .float .f32), (1584, .float .f32),
    (1583, .float .f32), (1582, .float .f32), (1581, .float .f32), (1580, .float .f32),
    (1579, .float .f32), (1578, .float .f32), (1577, .float .f32), (1576, .float .f32),
    (1575, .float .f32), (1574, .float .f32), (1573, .float .f32), (8841, .floatDataPair),
    (8840, .floatDataPair), (8839, .floatDataPair), (8838, .floatDataPair),
    (8837, .floatDataPair), (8836, .floatDataPair), (8835, .floatDataPair),
    (8834, .floatDataPair), (5170, .float .f32), (5173, .float .f32), (5164, .float .f32),
    (5167, .float .f32), (1572, .float .f32), (1571, .float .f32), (1570, .float .f32),
    (1569, .float .f32), (1568, .float .f32), (1567, .float .f32), (1566, .float .f32),
    (1565, .float .f32), (1564, .float .f32), (1563, .float .f32), (1562, .float .f32),
    (1561, .float .f32), (5158, .float .f32), (5161, .float .f32), (5152, .float .f32),
    (5155, .float .f32), (1560, .float .f32), (1559, .float .f32), (1558, .float .f32),
    (1557, .float .f32), (1556, .float .f32), (1555, .float .f32), (1554, .float .f32),
    (1553, .float .f32), (1552, .float .f32), (1551, .float .f32), (1550, .float .f32),
    (1549, .float .f32), (5146, .float .f32), (5149, .float .f32), (5140, .float .f32),
    (5143, .float .f32), (1548, .float .f32), (1547, .float .f32), (1546, .float .f32),
    (1545, .float .f32), (1544, .float .f32), (1543, .float .f32), (1542, .float .f32),
    (1541, .float .f32), (1540, .float .f32), (1539, .float .f32), (1538, .float .f32),
    (1537, .float .f32), (5134, .float .f32), (5137, .float .f32), (5128, .float .f32),
    (5131, .float .f32), (1536, .float .f32), (1535, .float .f32), (1534, .float .f32),
    (1533, .float .f32), (1532, .float .f32), (1531, .float .f32), (1530, .float .f32),
    (1529, .float .f32), (1528, .float .f32), (1527, .float .f32), (1526, .float .f32),
    (1525, .float .f32), (1524, .float .f32), (1523, .float .f32), (1522, .float .f32),
    (1521, .float .f32), (1520, .float .f32), (1519, .float .f32), (1518, .float .f32),
    (1517, .float .f32), (1516, .float .f32), (1515, .float .f32), (1514, .float .f32),
    (1513, .float .f32), (1512, .float .f32), (1511, .float .f32), (1510, .float .f32),
    (1509, .float .f32), (1508, .float .f32), (1507, .float .f32), (1506, .float .f32),
    (1505, .float .f32), (1504, .float .f32), (1503, .float .f32), (1502, .float .f32),
    (1501, .float .f32), (1500, .float .f32), (1499, .float .f32), (1498, .float .f32),
    (1497, .float .f32), (1496, .float .f32), (1495, .float .f32), (1494, .float .f32),
    (1493, .float .f32), (7256, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32),
    (7253, .bits 32), (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441,
    (1215, .bits 32)]),
  (7434, [
    (5780, .floatData .f32), (5779, .floatData .f32), (5778, .floatData .f32),
    (5777, .floatData .f32), (5776, .floatData .f32), (5775, .floatData .f32),
    (5774, .floatData .f32), (5773, .floatData .f32), (5772, .floatData .f32),
    (5771, .floatData .f32), (5770, .floatData .f32), (5769, .floatData .f32),
    (5768, .floatData .f32), (5767, .floatData .f32), (5766, .floatData .f32),
    (5765, .floatData .f32), (8849, .floatDataPair), (8848, .floatDataPair),
    (8847, .floatDataPair), (8846, .floatDataPair), (8845, .floatDataPair),
    (8844, .floatDataPair), (8843, .floatDataPair), (8842, .floatDataPair), (1604, .float .f32),
    (1603, .float .f32), (1602, .float .f32), (1601, .float .f32), (1600, .float .f32),
    (1599, .float .f32), (1598, .float .f32), (1597, .float .f32), (1596, .float .f32),
    (1595, .float .f32), (1594, .float .f32), (1593, .float .f32), (1592, .float .f32),
    (1591, .float .f32), (1590, .float .f32), (1589, .float .f32), (1588, .float .f32),
    (1587, .float .f32), (1586, .float .f32), (1585, .float .f32), (1584, .float .f32),
    (1583, .float .f32), (1582, .float .f32), (1581, .float .f32), (1580, .float .f32),
    (1579, .float .f32), (1578, .float .f32), (1577, .float .f32), (1576, .float .f32),
    (1575, .float .f32), (1574, .float .f32), (1573, .float .f32), (5170, .float .f32),
    (5173, .float .f32), (5164, .float .f32), (5167, .float .f32), (1572, .float .f32),
    (1571, .float .f32), (1570, .float .f32), (1569, .float .f32), (1568, .float .f32),
    (1567, .float .f32), (1566, .float .f32), (1565, .float .f32), (1564, .float .f32),
    (1563, .float .f32), (1562, .float .f32), (1561, .float .f32), (5158, .float .f32),
    (5161, .float .f32), (5152, .float .f32), (5155, .float .f32), (1560, .float .f32),
    (1559, .float .f32), (1558, .float .f32), (1557, .float .f32), (1556, .float .f32),
    (1555, .float .f32), (1554, .float .f32), (1553, .float .f32), (1552, .float .f32),
    (1551, .float .f32), (1550, .float .f32), (1549, .float .f32), (5146, .float .f32),
    (5149, .float .f32), (5140, .float .f32), (5143, .float .f32), (1548, .float .f32),
    (1547, .float .f32), (1546, .float .f32), (1545, .float .f32), (1544, .float .f32),
    (1543, .float .f32), (1542, .float .f32), (1541, .float .f32), (1540, .float .f32),
    (1539, .float .f32), (1538, .float .f32), (1537, .float .f32), (5134, .float .f32),
    (5137, .float .f32), (5128, .float .f32), (5131, .float .f32), (1536, .float .f32),
    (1535, .float .f32), (1534, .float .f32), (1533, .float .f32), (1532, .float .f32),
    (1531, .float .f32), (1530, .float .f32), (1529, .float .f32), (1528, .float .f32),
    (1527, .float .f32), (1526, .float .f32), (1525, .float .f32), (1524, .float .f32),
    (1523, .float .f32), (1522, .float .f32), (1521, .float .f32), (1520, .float .f32),
    (1519, .float .f32), (1518, .float .f32), (1517, .float .f32), (1516, .float .f32),
    (1515, .float .f32), (1514, .float .f32), (1513, .float .f32), (1512, .float .f32),
    (1511, .float .f32), (1510, .float .f32), (1509, .float .f32), (1508, .float .f32),
    (1507, .float .f32), (1506, .float .f32), (1505, .float .f32), (1504, .float .f32),
    (1503, .float .f32), (1502, .float .f32), (1501, .float .f32), (1500, .float .f32),
    (1499, .float .f32), (1498, .float .f32), (1497, .float .f32), (1496, .float .f32),
    (1495, .float .f32), (1494, .float .f32), (1493, .float .f32), (7256, .floatOrNegInf),
    (7133, .bits 32), (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)]),
  (7435, [
    (8849, .floatDataPair), (8848, .floatDataPair), (8847, .floatDataPair),
    (8846, .floatDataPair), (8845, .floatDataPair), (8844, .floatDataPair),
    (8843, .floatDataPair), (8842, .floatDataPair), (1604, .float .f32), (1603, .float .f32),
    (1602, .float .f32), (1601, .float .f32), (1600, .float .f32), (1599, .float .f32),
    (1598, .float .f32), (1597, .float .f32), (1596, .float .f32), (1595, .float .f32),
    (1594, .float .f32), (1593, .float .f32), (1592, .float .f32), (1591, .float .f32),
    (1590, .float .f32), (1589, .float .f32), (1588, .float .f32), (1587, .float .f32),
    (1586, .float .f32), (1585, .float .f32), (1584, .float .f32), (1583, .float .f32),
    (1582, .float .f32), (1581, .float .f32), (1580, .float .f32), (1579, .float .f32),
    (1578, .float .f32), (1577, .float .f32), (1576, .float .f32), (1575, .float .f32),
    (1574, .float .f32), (1573, .float .f32), (5170, .float .f32), (5173, .float .f32),
    (5164, .float .f32), (5167, .float .f32), (1572, .float .f32), (1571, .float .f32),
    (1570, .float .f32), (1569, .float .f32), (1568, .float .f32), (1567, .float .f32),
    (1566, .float .f32), (1565, .float .f32), (1564, .float .f32), (1563, .float .f32),
    (1562, .float .f32), (1561, .float .f32), (5158, .float .f32), (5161, .float .f32),
    (5152, .float .f32), (5155, .float .f32), (1560, .float .f32), (1559, .float .f32),
    (1558, .float .f32), (1557, .float .f32), (1556, .float .f32), (1555, .float .f32),
    (1554, .float .f32), (1553, .float .f32), (1552, .float .f32), (1551, .float .f32),
    (1550, .float .f32), (1549, .float .f32), (5146, .float .f32), (5149, .float .f32),
    (5140, .float .f32), (5143, .float .f32), (1548, .float .f32), (1547, .float .f32),
    (1546, .float .f32), (1545, .float .f32), (1544, .float .f32), (1543, .float .f32),
    (1542, .float .f32), (1541, .float .f32), (1540, .float .f32), (1539, .float .f32),
    (1538, .float .f32), (1537, .float .f32), (5134, .float .f32), (5137, .float .f32),
    (5128, .float .f32), (5131, .float .f32), (1536, .float .f32), (1535, .float .f32),
    (1534, .float .f32), (1533, .float .f32), (1532, .float .f32), (1531, .float .f32),
    (1530, .float .f32), (1529, .float .f32), (1528, .float .f32), (1527, .float .f32),
    (1526, .float .f32), (1525, .float .f32), (1524, .float .f32), (1523, .float .f32),
    (1522, .float .f32), (1521, .float .f32), (1520, .float .f32), (1519, .float .f32),
    (1518, .float .f32), (1517, .float .f32), (1516, .float .f32), (1515, .float .f32),
    (1514, .float .f32), (1513, .float .f32), (1512, .float .f32), (1511, .float .f32),
    (1510, .float .f32), (1509, .float .f32), (1508, .float .f32), (1507, .float .f32),
    (1506, .float .f32), (1505, .float .f32), (1504, .float .f32), (1503, .float .f32),
    (1502, .float .f32), (1501, .float .f32), (1500, .float .f32), (1499, .float .f32),
    (1498, .float .f32), (1497, .float .f32), (1496, .float .f32), (1495, .float .f32),
    (1494, .float .f32), (1493, .float .f32), (7256, .floatOrNegInf), (7133, .bits 32),
    (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)]),
  (7437, [
    (8849, .floatDataPair), (8848, .floatDataPair), (8847, .floatDataPair),
    (8846, .floatDataPair), (8845, .floatDataPair), (8844, .floatDataPair),
    (8843, .floatDataPair), (8842, .floatDataPair), (1604, .float .f32), (1603, .float .f32),
    (1602, .float .f32), (1601, .float .f32), (1600, .float .f32), (1599, .float .f32),
    (1598, .float .f32), (1597, .float .f32), (1596, .float .f32), (1595, .float .f32),
    (1594, .float .f32), (1593, .float .f32), (1592, .float .f32), (1591, .float .f32),
    (1590, .float .f32), (1589, .float .f32), (1588, .float .f32), (1587, .float .f32),
    (1586, .float .f32), (1585, .float .f32), (1584, .float .f32), (1583, .float .f32),
    (1582, .float .f32), (1581, .float .f32), (1580, .float .f32), (1579, .float .f32),
    (1578, .float .f32), (1577, .float .f32), (1576, .float .f32), (1575, .float .f32),
    (1574, .float .f32), (1573, .float .f32), (5170, .float .f32), (5173, .float .f32),
    (5164, .float .f32), (5167, .float .f32), (1572, .float .f32), (1571, .float .f32),
    (1570, .float .f32), (1569, .float .f32), (1568, .float .f32), (1567, .float .f32),
    (1566, .float .f32), (1565, .float .f32), (1564, .float .f32), (1563, .float .f32),
    (1562, .float .f32), (1561, .float .f32), (5158, .float .f32), (5161, .float .f32),
    (5152, .float .f32), (5155, .float .f32), (1560, .float .f32), (1559, .float .f32),
    (1558, .float .f32), (1557, .float .f32), (1556, .float .f32), (1555, .float .f32),
    (1554, .float .f32), (1553, .float .f32), (1552, .float .f32), (1551, .float .f32),
    (1550, .float .f32), (1549, .float .f32), (5146, .float .f32), (5149, .float .f32),
    (5140, .float .f32), (5143, .float .f32), (1548, .float .f32), (1547, .float .f32),
    (1546, .float .f32), (1545, .float .f32), (1544, .float .f32), (1543, .float .f32),
    (1542, .float .f32), (1541, .float .f32), (1540, .float .f32), (1539, .float .f32),
    (1538, .float .f32), (1537, .float .f32), (5134, .float .f32), (5137, .float .f32),
    (5128, .float .f32), (5131, .float .f32), (1536, .float .f32), (1535, .float .f32),
    (1534, .float .f32), (1533, .float .f32), (1532, .float .f32), (1531, .float .f32),
    (1530, .float .f32), (1529, .float .f32), (1528, .float .f32), (1527, .float .f32),
    (1526, .float .f32), (1525, .float .f32), (1524, .float .f32), (1523, .float .f32),
    (1522, .float .f32), (1521, .float .f32), (1520, .float .f32), (1519, .float .f32),
    (1518, .float .f32), (1517, .float .f32), (1516, .float .f32), (1515, .float .f32),
    (1514, .float .f32), (1513, .float .f32), (1512, .float .f32), (1511, .float .f32),
    (1510, .float .f32), (1509, .float .f32), (1508, .float .f32), (1507, .float .f32),
    (1506, .float .f32), (1505, .float .f32), (1504, .float .f32), (1503, .float .f32),
    (1502, .float .f32), (1501, .float .f32), (1500, .float .f32), (1499, .float .f32),
    (1498, .float .f32), (1497, .float .f32), (1496, .float .f32), (1495, .float .f32),
    (1494, .float .f32), (1493, .float .f32), (7256, .floatOrNegInf), (7133, .bits 32),
    (7254, .bits 32), (7253, .bits 32), (7258, .bits 32), (7257, .float .f32),
    (1230, .float .f32), prdS 441, (1215, .bits 32)]),
  (7446, [
    (5797, .floatData .f32), (5796, .floatData .f32), (5795, .floatData .f32),
    (5794, .floatData .f32), (5793, .floatData .f32), (5792, .floatData .f32),
    (5791, .floatData .f32), (5790, .floatData .f32), (5789, .floatData .f32),
    (5788, .floatData .f32), (5787, .floatData .f32), (5786, .floatData .f32),
    (5785, .floatData .f32), (5784, .floatData .f32), (5783, .floatData .f32),
    (5782, .floatData .f32), (1604, .float .f32), (1603, .float .f32), (1602, .float .f32),
    (1601, .float .f32), (1600, .float .f32), (1599, .float .f32), (1598, .float .f32),
    (1597, .float .f32), (1596, .float .f32), (1595, .float .f32), (1594, .float .f32),
    (1593, .float .f32), (1592, .float .f32), (1591, .float .f32), (1590, .float .f32),
    (1589, .float .f32), (1588, .float .f32), (1587, .float .f32), (1586, .float .f32),
    (1585, .float .f32), (1584, .float .f32), (1583, .float .f32), (1582, .float .f32),
    (1581, .float .f32), (1580, .float .f32), (1579, .float .f32), (1578, .float .f32),
    (1577, .float .f32), (1576, .float .f32), (1575, .float .f32), (1574, .float .f32),
    (1573, .float .f32), (5170, .float .f32), (5173, .float .f32), (5164, .float .f32),
    (5167, .float .f32), (1572, .float .f32), (1571, .float .f32), (1570, .float .f32),
    (1569, .float .f32), (1568, .float .f32), (1567, .float .f32), (1566, .float .f32),
    (1565, .float .f32), (1564, .float .f32), (1563, .float .f32), (1562, .float .f32),
    (1561, .float .f32), (5158, .float .f32), (5161, .float .f32), (5152, .float .f32),
    (5155, .float .f32), (1560, .float .f32), (1559, .float .f32), (1558, .float .f32),
    (1557, .float .f32), (1556, .float .f32), (1555, .float .f32), (1554, .float .f32),
    (1553, .float .f32), (1552, .float .f32), (1551, .float .f32), (1550, .float .f32),
    (1549, .float .f32), (5146, .float .f32), (5149, .float .f32), (5140, .float .f32),
    (5143, .float .f32), (1548, .float .f32), (1547, .float .f32), (1546, .float .f32),
    (1545, .float .f32), (1544, .float .f32), (1543, .float .f32), (1542, .float .f32),
    (1541, .float .f32), (1540, .float .f32), (1539, .float .f32), (1538, .float .f32),
    (1537, .float .f32), (5134, .float .f32), (5137, .float .f32), (5128, .float .f32),
    (5131, .float .f32), (1536, .float .f32), (1535, .float .f32), (1534, .float .f32),
    (1533, .float .f32), (1532, .float .f32), (1531, .float .f32), (1530, .float .f32),
    (1529, .float .f32), (1528, .float .f32), (1527, .float .f32), (1526, .float .f32),
    (1525, .float .f32), (1524, .float .f32), (1523, .float .f32), (1522, .float .f32),
    (1521, .float .f32), (1520, .float .f32), (1519, .float .f32), (1518, .float .f32),
    (1517, .float .f32), (1516, .float .f32), (1515, .float .f32), (1514, .float .f32),
    (1513, .float .f32), (1512, .float .f32), (1511, .float .f32), (1510, .float .f32),
    (1509, .float .f32), (1508, .float .f32), (1507, .float .f32), (1506, .float .f32),
    (1505, .float .f32), (1504, .float .f32), (1503, .float .f32), (1502, .float .f32),
    (1501, .float .f32), (1500, .float .f32), (1499, .float .f32), (1498, .float .f32),
    (1497, .float .f32), (1496, .float .f32), (1495, .float .f32), (1494, .float .f32),
    (1493, .float .f32), (7256, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32),
    (7253, .bits 32), (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441,
    (1215, .bits 32)]),
  (7447, [
    (1604, .float .f32), (1603, .float .f32), (1602, .float .f32), (1601, .float .f32),
    (1600, .float .f32), (1599, .float .f32), (1598, .float .f32), (1597, .float .f32),
    (1596, .float .f32), (1595, .float .f32), (1594, .float .f32), (1593, .float .f32),
    (1592, .float .f32), (1591, .float .f32), (1590, .float .f32), (1589, .float .f32),
    (1588, .float .f32), (1587, .float .f32), (1586, .float .f32), (1585, .float .f32),
    (1584, .float .f32), (1583, .float .f32), (1582, .float .f32), (1581, .float .f32),
    (1580, .float .f32), (1579, .float .f32), (1578, .float .f32), (1577, .float .f32),
    (1576, .float .f32), (1575, .float .f32), (1574, .float .f32), (1573, .float .f32),
    (5170, .float .f32), (5173, .float .f32), (5164, .float .f32), (5167, .float .f32),
    (1572, .float .f32), (1571, .float .f32), (1570, .float .f32), (1569, .float .f32),
    (1568, .float .f32), (1567, .float .f32), (1566, .float .f32), (1565, .float .f32),
    (1564, .float .f32), (1563, .float .f32), (1562, .float .f32), (1561, .float .f32),
    (5158, .float .f32), (5161, .float .f32), (5152, .float .f32), (5155, .float .f32),
    (1560, .float .f32), (1559, .float .f32), (1558, .float .f32), (1557, .float .f32),
    (1556, .float .f32), (1555, .float .f32), (1554, .float .f32), (1553, .float .f32),
    (1552, .float .f32), (1551, .float .f32), (1550, .float .f32), (1549, .float .f32),
    (5146, .float .f32), (5149, .float .f32), (5140, .float .f32), (5143, .float .f32),
    (1548, .float .f32), (1547, .float .f32), (1546, .float .f32), (1545, .float .f32),
    (1544, .float .f32), (1543, .float .f32), (1542, .float .f32), (1541, .float .f32),
    (1540, .float .f32), (1539, .float .f32), (1538, .float .f32), (1537, .float .f32),
    (5134, .float .f32), (5137, .float .f32), (5128, .float .f32), (5131, .float .f32),
    (1536, .float .f32), (1535, .float .f32), (1534, .float .f32), (1533, .float .f32),
    (1532, .float .f32), (1531, .float .f32), (1530, .float .f32), (1529, .float .f32),
    (1528, .float .f32), (1527, .float .f32), (1526, .float .f32), (1525, .float .f32),
    (1524, .float .f32), (1523, .float .f32), (1522, .float .f32), (1521, .float .f32),
    (1520, .float .f32), (1519, .float .f32), (1518, .float .f32), (1517, .float .f32),
    (1516, .float .f32), (1515, .float .f32), (1514, .float .f32), (1513, .float .f32),
    (1512, .float .f32), (1511, .float .f32), (1510, .float .f32), (1509, .float .f32),
    (1508, .float .f32), (1507, .float .f32), (1506, .float .f32), (1505, .float .f32),
    (1504, .float .f32), (1503, .float .f32), (1502, .float .f32), (1501, .float .f32),
    (1500, .float .f32), (1499, .float .f32), (1498, .float .f32), (1497, .float .f32),
    (1496, .float .f32), (1495, .float .f32), (1494, .float .f32), (1493, .float .f32),
    (7256, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32), (7253, .bits 32),
    (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441, (1215, .bits 32)]),
  (7448, [
    (1604, .float .f32), (1603, .float .f32), (1602, .float .f32), (1601, .float .f32),
    (1600, .float .f32), (1599, .float .f32), (1598, .float .f32), (1597, .float .f32),
    (1596, .float .f32), (1595, .float .f32), (1594, .float .f32), (1593, .float .f32),
    (1592, .float .f32), (1591, .float .f32), (1590, .float .f32), (1589, .float .f32),
    (1588, .float .f32), (1587, .float .f32), (1586, .float .f32), (1585, .float .f32),
    (1584, .float .f32), (1583, .float .f32), (1582, .float .f32), (1581, .float .f32),
    (1580, .float .f32), (1579, .float .f32), (1578, .float .f32), (1577, .float .f32),
    (1576, .float .f32), (1575, .float .f32), (1574, .float .f32), (1573, .float .f32),
    (5170, .float .f32), (5173, .float .f32), (5164, .float .f32), (5167, .float .f32),
    (1572, .float .f32), (1571, .float .f32), (1570, .float .f32), (1569, .float .f32),
    (1568, .float .f32), (1567, .float .f32), (1566, .float .f32), (1565, .float .f32),
    (1564, .float .f32), (1563, .float .f32), (1562, .float .f32), (1561, .float .f32),
    (5158, .float .f32), (5161, .float .f32), (5152, .float .f32), (5155, .float .f32),
    (1560, .float .f32), (1559, .float .f32), (1558, .float .f32), (1557, .float .f32),
    (1556, .float .f32), (1555, .float .f32), (1554, .float .f32), (1553, .float .f32),
    (1552, .float .f32), (1551, .float .f32), (1550, .float .f32), (1549, .float .f32),
    (5146, .float .f32), (5149, .float .f32), (5140, .float .f32), (5143, .float .f32),
    (1548, .float .f32), (1547, .float .f32), (1546, .float .f32), (1545, .float .f32),
    (1544, .float .f32), (1543, .float .f32), (1542, .float .f32), (1541, .float .f32),
    (1540, .float .f32), (1539, .float .f32), (1538, .float .f32), (1537, .float .f32),
    (5134, .float .f32), (5137, .float .f32), (5128, .float .f32), (5131, .float .f32),
    (1536, .float .f32), (1535, .float .f32), (1534, .float .f32), (1533, .float .f32),
    (1532, .float .f32), (1531, .float .f32), (1530, .float .f32), (1529, .float .f32),
    (1528, .float .f32), (1527, .float .f32), (1526, .float .f32), (1525, .float .f32),
    (1524, .float .f32), (1523, .float .f32), (1522, .float .f32), (1521, .float .f32),
    (1520, .float .f32), (1519, .float .f32), (1518, .float .f32), (1517, .float .f32),
    (1516, .float .f32), (1515, .float .f32), (1514, .float .f32), (1513, .float .f32),
    (1512, .float .f32), (1511, .float .f32), (1510, .float .f32), (1509, .float .f32),
    (1508, .float .f32), (1507, .float .f32), (1506, .float .f32), (1505, .float .f32),
    (1504, .float .f32), (1503, .float .f32), (1502, .float .f32), (1501, .float .f32),
    (1500, .float .f32), (1499, .float .f32), (1498, .float .f32), (1497, .float .f32),
    (1496, .float .f32), (1495, .float .f32), (1494, .float .f32), (1493, .float .f32),
    (7256, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32), (7253, .bits 32),
    (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441, (1215, .bits 32)]),
  (7449, [
    (1604, .float .f32), (1603, .float .f32), (1602, .float .f32), (1601, .float .f32),
    (1600, .float .f32), (1599, .float .f32), (1598, .float .f32), (1597, .float .f32),
    (1596, .float .f32), (1595, .float .f32), (1594, .float .f32), (1593, .float .f32),
    (1592, .float .f32), (1591, .float .f32), (1590, .float .f32), (1589, .float .f32),
    (1588, .float .f32), (1587, .float .f32), (1586, .float .f32), (1585, .float .f32),
    (1584, .float .f32), (1583, .float .f32), (1582, .float .f32), (1581, .float .f32),
    (1580, .float .f32), (1579, .float .f32), (1578, .float .f32), (1577, .float .f32),
    (1576, .float .f32), (1575, .float .f32), (1574, .float .f32), (1573, .float .f32),
    (5170, .float .f32), (5173, .float .f32), (5164, .float .f32), (5167, .float .f32),
    (1572, .float .f32), (1571, .float .f32), (1570, .float .f32), (1569, .float .f32),
    (1568, .float .f32), (1567, .float .f32), (1566, .float .f32), (1565, .float .f32),
    (1564, .float .f32), (1563, .float .f32), (1562, .float .f32), (1561, .float .f32),
    (5158, .float .f32), (5161, .float .f32), (5152, .float .f32), (5155, .float .f32),
    (1560, .float .f32), (1559, .float .f32), (1558, .float .f32), (1557, .float .f32),
    (1556, .float .f32), (1555, .float .f32), (1554, .float .f32), (1553, .float .f32),
    (1552, .float .f32), (1551, .float .f32), (1550, .float .f32), (1549, .float .f32),
    (5146, .float .f32), (5149, .float .f32), (5140, .float .f32), (5143, .float .f32),
    (1548, .float .f32), (1547, .float .f32), (1546, .float .f32), (1545, .float .f32),
    (1544, .float .f32), (1543, .float .f32), (1542, .float .f32), (1541, .float .f32),
    (1540, .float .f32), (1539, .float .f32), (1538, .float .f32), (1537, .float .f32),
    (5134, .float .f32), (5137, .float .f32), (5128, .float .f32), (5131, .float .f32),
    (1536, .float .f32), (1535, .float .f32), (1534, .float .f32), (1533, .float .f32),
    (1532, .float .f32), (1531, .float .f32), (1530, .float .f32), (1529, .float .f32),
    (1528, .float .f32), (1527, .float .f32), (1526, .float .f32), (1525, .float .f32),
    (1524, .float .f32), (1523, .float .f32), (1522, .float .f32), (1521, .float .f32),
    (1520, .float .f32), (1519, .float .f32), (1518, .float .f32), (1517, .float .f32),
    (1516, .float .f32), (1515, .float .f32), (1514, .float .f32), (1513, .float .f32),
    (1512, .float .f32), (1511, .float .f32), (1510, .float .f32), (1509, .float .f32),
    (1508, .float .f32), (1507, .float .f32), (1506, .float .f32), (1505, .float .f32),
    (1504, .float .f32), (1503, .float .f32), (1502, .float .f32), (1501, .float .f32),
    (1500, .float .f32), (1499, .float .f32), (1498, .float .f32), (1497, .float .f32),
    (1496, .float .f32), (1495, .float .f32), (1494, .float .f32), (1493, .float .f32),
    (7256, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32), (7253, .bits 32),
    (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441, (1215, .bits 32)]),
  (7457, [
    (1604, .float .f32), (1603, .float .f32), (1602, .float .f32), (1601, .float .f32),
    (1600, .float .f32), (1599, .float .f32), (1598, .float .f32), (1597, .float .f32),
    (1596, .float .f32), (1595, .float .f32), (1594, .float .f32), (1593, .float .f32),
    (1592, .float .f32), (1591, .float .f32), (1590, .float .f32), (1589, .float .f32),
    (1588, .float .f32), (1587, .float .f32), (1586, .float .f32), (1585, .float .f32),
    (1584, .float .f32), (1583, .float .f32), (1582, .float .f32), (1581, .float .f32),
    (1580, .float .f32), (1579, .float .f32), (1578, .float .f32), (1577, .float .f32),
    (1576, .float .f32), (1575, .float .f32), (1574, .float .f32), (1573, .float .f32),
    (5170, .float .f32), (5173, .float .f32), (5164, .float .f32), (5167, .float .f32),
    (1572, .float .f32), (1571, .float .f32), (1570, .float .f32), (1569, .float .f32),
    (1568, .float .f32), (1567, .float .f32), (1566, .float .f32), (1565, .float .f32),
    (1564, .float .f32), (1563, .float .f32), (1562, .float .f32), (1561, .float .f32),
    (5158, .float .f32), (5161, .float .f32), (5152, .float .f32), (5155, .float .f32),
    (1560, .float .f32), (1559, .float .f32), (1558, .float .f32), (1557, .float .f32),
    (1556, .float .f32), (1555, .float .f32), (1554, .float .f32), (1553, .float .f32),
    (1552, .float .f32), (1551, .float .f32), (1550, .float .f32), (1549, .float .f32),
    (5146, .float .f32), (5149, .float .f32), (5140, .float .f32), (5143, .float .f32),
    (1548, .float .f32), (1547, .float .f32), (1546, .float .f32), (1545, .float .f32),
    (1544, .float .f32), (1543, .float .f32), (1542, .float .f32), (1541, .float .f32),
    (1540, .float .f32), (1539, .float .f32), (1538, .float .f32), (1537, .float .f32),
    (5134, .float .f32), (5137, .float .f32), (5128, .float .f32), (5131, .float .f32),
    (1536, .float .f32), (1535, .float .f32), (1534, .float .f32), (1533, .float .f32),
    (1532, .float .f32), (1531, .float .f32), (1530, .float .f32), (1529, .float .f32),
    (1528, .float .f32), (1527, .float .f32), (1526, .float .f32), (1525, .float .f32),
    (1524, .float .f32), (1523, .float .f32), (1522, .float .f32), (1521, .float .f32),
    (1520, .float .f32), (1519, .float .f32), (1518, .float .f32), (1517, .float .f32),
    (1516, .float .f32), (1515, .float .f32), (1514, .float .f32), (1513, .float .f32),
    (1512, .float .f32), (1511, .float .f32), (1510, .float .f32), (1509, .float .f32),
    (1508, .float .f32), (1507, .float .f32), (1506, .float .f32), (1505, .float .f32),
    (1504, .float .f32), (1503, .float .f32), (1502, .float .f32), (1501, .float .f32),
    (1500, .float .f32), (1499, .float .f32), (1498, .float .f32), (1497, .float .f32),
    (1496, .float .f32), (1495, .float .f32), (1494, .float .f32), (1493, .float .f32),
    (7256, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32), (7253, .bits 32),
    (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441, (1215, .bits 32)]),
  (7463, [
    (1604, .float .f32), (1603, .float .f32), (1602, .float .f32), (1601, .float .f32),
    (1600, .float .f32), (1599, .float .f32), (1598, .float .f32), (1597, .float .f32),
    (1596, .float .f32), (1595, .float .f32), (1594, .float .f32), (1593, .float .f32),
    (1592, .float .f32), (1591, .float .f32), (1590, .float .f32), (1589, .float .f32),
    (1588, .float .f32), (1587, .float .f32), (1586, .float .f32), (1585, .float .f32),
    (1584, .float .f32), (1583, .float .f32), (1582, .float .f32), (1581, .float .f32),
    (1580, .float .f32), (1579, .float .f32), (1578, .float .f32), (1577, .float .f32),
    (1576, .float .f32), (1575, .float .f32), (1574, .float .f32), (1573, .float .f32),
    (5170, .float .f32), (5173, .float .f32), (5164, .float .f32), (5167, .float .f32),
    (1572, .float .f32), (1571, .float .f32), (1570, .float .f32), (1569, .float .f32),
    (1568, .float .f32), (1567, .float .f32), (1566, .float .f32), (1565, .float .f32),
    (1564, .float .f32), (1563, .float .f32), (1562, .float .f32), (1561, .float .f32),
    (5158, .float .f32), (5161, .float .f32), (5152, .float .f32), (5155, .float .f32),
    (1560, .float .f32), (1559, .float .f32), (1558, .float .f32), (1557, .float .f32),
    (1556, .float .f32), (1555, .float .f32), (1554, .float .f32), (1553, .float .f32),
    (1552, .float .f32), (1551, .float .f32), (1550, .float .f32), (1549, .float .f32),
    (5146, .float .f32), (5149, .float .f32), (5140, .float .f32), (5143, .float .f32),
    (1548, .float .f32), (1547, .float .f32), (1546, .float .f32), (1545, .float .f32),
    (1544, .float .f32), (1543, .float .f32), (1542, .float .f32), (1541, .float .f32),
    (1540, .float .f32), (1539, .float .f32), (1538, .float .f32), (1537, .float .f32),
    (5134, .float .f32), (5137, .float .f32), (5128, .float .f32), (5131, .float .f32),
    (1536, .float .f32), (1535, .float .f32), (1534, .float .f32), (1533, .float .f32),
    (1532, .float .f32), (1531, .float .f32), (1530, .float .f32), (1529, .float .f32),
    (1528, .float .f32), (1527, .float .f32), (1526, .float .f32), (1525, .float .f32),
    (1524, .float .f32), (1523, .float .f32), (1522, .float .f32), (1521, .float .f32),
    (1520, .float .f32), (1519, .float .f32), (1518, .float .f32), (1517, .float .f32),
    (1516, .float .f32), (1515, .float .f32), (1514, .float .f32), (1513, .float .f32),
    (1512, .float .f32), (1511, .float .f32), (1510, .float .f32), (1509, .float .f32),
    (1508, .float .f32), (1507, .float .f32), (1506, .float .f32), (1505, .float .f32),
    (1504, .float .f32), (1503, .float .f32), (1502, .float .f32), (1501, .float .f32),
    (1500, .float .f32), (1499, .float .f32), (1498, .float .f32), (1497, .float .f32),
    (1496, .float .f32), (1495, .float .f32), (1494, .float .f32), (1493, .float .f32),
    (7256, .floatOrNegInf), (7133, .bits 32), (7254, .bits 32), (7253, .bits 32),
    (7258, .bits 32), (7257, .float .f32), (1230, .float .f32), prdS 441, (1215, .bits 32)]),
  (7614, [
    prdS 652, (7151, .bits 32), (7257, .float .f32), (7256, .floatOrNegInf), prdS 441,
    (1215, .bits 32)]),
  (7615, [
    prdS 652, (7151, .bits 32), (7256, .floatOrNegInf), prdS 441, (1215, .bits 32)]),
  (7616, [
    prdS 652, (7151, .bits 32), prdS 441, (1215, .bits 32)]),
  (7621, [
    (7151, .bits 32), prdS 441, (1215, .bits 32)]),
  (7622, [
    (7259, .bits 32), (7151, .bits 32), prdS 441, (1215, .bits 32)]),
  (7642, [
    prdS 661, prdS 660, prdS 659, prdS 658, prdS 657, (7141, .bits 32), (7262, .bits 32),
    (7151, .bits 32), (1215, .bits 32)]),
  (7645, [
    (5824, .bits 32), prdS 660, prdS 659, prdS 658, prdS 657, (7141, .bits 32), (7151, .bits 32),
    (1215, .bits 32)]),
  (7648, [
    (5827, .bits 32), prdS 659, prdS 658, prdS 657, (7141, .bits 32), (7151, .bits 32),
    (1215, .bits 32)]),
  (7651, [
    (5830, .bits 32), prdS 658, prdS 657, (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)]),
  (7654, [
    (5833, .bits 32), prdS 657, (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)]),
  (7657, [
    (7263, .bits 32), (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)]),
  (7677, [
    (1609, .bits 32), (7265, .bits 32), (7265, .bits 32), (7265, .bits 32), (7260, .bits 32),
    (7260, .bits 32), (1607, .bits 32), (1606, .bits 32), (7141, .bits 32), (7151, .bits 32),
    (1215, .bits 32)]),
  (7679, [
    prdS 665, (7261, .bits 32), (1609, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32),
    (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)]),
  (7700, [
    prdS 675, prdS 674, prdS 673, prdS 672, prdS 671, (7262, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (1607, .bits 32),
    (1606, .bits 32), (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)]),
  (7703, [
    (5845, .bits 32), prdS 674, prdS 673, prdS 672, prdS 671, (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32),
    (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)]),
  (7706, [
    (5848, .bits 32), prdS 673, prdS 672, prdS 671, (7265, .bits 32), (7265, .bits 32),
    (7265, .bits 32), (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32),
    (7141, .bits 32), (7151, .bits 32), (1215, .bits 32)]),
  (7709, [
    (5851, .bits 32), prdS 672, prdS 671, (7265, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32), (7141, .bits 32),
    (7151, .bits 32), (1215, .bits 32)]),
  (7712, [
    (5854, .bits 32), prdS 671, (7265, .bits 32), (7265, .bits 32), (7265, .bits 32),
    (7260, .bits 32), (7260, .bits 32), (1607, .bits 32), (1606, .bits 32), (7141, .bits 32),
    (7151, .bits 32), (1215, .bits 32)]),
  (7715, [
    (7263, .bits 32), (7265, .bits 32), (7265, .bits 32), (7265, .bits 32), (7260, .bits 32),
    (7260, .bits 32), (1607, .bits 32), (1606, .bits 32), (7141, .bits 32), (7151, .bits 32),
    (1215, .bits 32)]),
  (7726, []),
  (7731, []),
  (7732, []),
  (7738, []),
  (7741, []),
  (9205, [])]

/-- The carried classes. -/
@[expose] def xL : List (Nat × List (Nat × XC)) := [
  (4397, [
    (3685, .zf), (7896, .k 3), (7132, .k 0)]),
  (4826, [
    (7896, .k 3), (7132, .k 0)]),
  (4835, [
    (7896, .k 3), (7132, .k 0)]),
  (4844, [
    (7896, .k 3), (7132, .k 0)]),
  (4845, [
    (7896, .k 3), (7132, .k 0)]),
  (4847, [
    (7896, .k 3), (7132, .k 0)]),
  (4856, [
    (7896, .k 3), (7132, .k 0)]),
  (4857, [
    (7896, .k 3), (7132, .k 0)]),
  (4858, [
    (7896, .k 3), (7132, .k 0)]),
  (4859, [
    (7896, .k 3), (7132, .k 0)]),
  (4867, [
    (7896, .k 3), (7132, .k 0)]),
  (4874, [
    (7896, .k 3), (7132, .k 0)]),
  (5109, [
    (7896, .k 3), (7132, .k 0)]),
  (5112, [
    (7896, .k 3), (7132, .k 0)]),
  (5129, [
    (7896, .k 3), (7132, .k 0)]),
  (5146, [
    (7896, .k 3), (7132, .k 0)]),
  (5163, [
    (7896, .k 3), (7132, .k 0)]),
  (5181, [
    (7896, .k 3), (7132, .k 0)]),
  (5189, [
    (7896, .k 3), (7132, .k 0)]),
  (5194, [
    (7896, .k 3), (7132, .k 0)]),
  (5199, [
    (7896, .k 3), (7132, .k 0)]),
  (5204, [
    (7896, .k 3), (7132, .k 0)]),
  (5209, [
    (7896, .k 3), (7132, .k 0)]),
  (5214, [
    (7896, .k 3), (7132, .k 0)]),
  (5219, [
    (7896, .k 3), (7132, .k 0)]),
  (5224, [
    (7896, .k 3), (7132, .k 0)]),
  (5229, [
    (7896, .k 3), (7132, .k 0)]),
  (5234, [
    (7896, .k 3), (7132, .k 0)]),
  (5239, [
    (7896, .k 3), (7132, .k 0)]),
  (5244, [
    (7896, .k 3), (7132, .k 0)]),
  (5249, [
    (7896, .k 3), (7132, .k 0)]),
  (5254, [
    (7896, .k 3), (7132, .k 0)]),
  (5259, [
    (7896, .k 3), (7132, .k 0)]),
  (5264, [
    (7896, .k 3), (7132, .k 0)]),
  (5269, [
    (7896, .k 3), (7132, .k 0)]),
  (5271, [
    (7896, .k 3), (7132, .k 0)]),
  (5278, [
    (7896, .k 3), (7132, .k 0)]),
  (5682, [
    (4565, .zf), (1362, .f1), (8443, .pni), (8441, .pni), (8439, .pni), (8437, .pni),
    (8435, .pni), (8433, .pni), (8431, .pni), (8429, .pni), (8427, .pni), (8425, .pni),
    (8423, .pni), (8421, .pni), (8419, .pni), (8417, .pni), (8415, .pni), (8413, .pni),
    (8411, .pni), (8409, .pni), (8407, .pni), (8405, .pni), (8403, .pni), (8401, .pni),
    (8399, .pni), (8397, .pni), (8395, .pni), (8393, .pni), (8391, .pni), (8389, .pni),
    (8387, .pni), (8385, .pni), (8383, .pni), (8381, .pni), (8379, .pni), (8377, .pni),
    (8375, .pni), (8373, .pni), (8371, .pni), (8369, .pni), (8367, .pni), (8365, .pni),
    (8363, .pni), (8361, .pni), (8359, .pni), (8357, .pni), (8355, .pni), (8353, .pni),
    (8351, .pni), (8349, .pni), (8347, .pni), (8345, .pni), (8343, .pni), (8341, .pni),
    (8339, .pni), (8337, .pni), (8335, .pni), (8333, .pni), (8331, .pni), (8329, .pni),
    (8327, .pni), (8325, .pni), (8323, .pni), (8321, .pni), (8319, .pni), (8317, .pni),
    (7896, .k 3), (7132, .k 0)]),
  (5683, [
    (4565, .zf), (1362, .f1), (8443, .pni), (8441, .pni), (8439, .pni), (8437, .pni),
    (8435, .pni), (8433, .pni), (8431, .pni), (8429, .pni), (8427, .pni), (8425, .pni),
    (8423, .pni), (8421, .pni), (8419, .pni), (8417, .pni), (8415, .pni), (8413, .pni),
    (8411, .pni), (8409, .pni), (8407, .pni), (8405, .pni), (8403, .pni), (8401, .pni),
    (8399, .pni), (8397, .pni), (8395, .pni), (8393, .pni), (8391, .pni), (8389, .pni),
    (8387, .pni), (8385, .pni), (8383, .pni), (8381, .pni), (8379, .pni), (8377, .pni),
    (8375, .pni), (8373, .pni), (8371, .pni), (8369, .pni), (8367, .pni), (8365, .pni),
    (8363, .pni), (8361, .pni), (8359, .pni), (8357, .pni), (8355, .pni), (8353, .pni),
    (8351, .pni), (8349, .pni), (8347, .pni), (8345, .pni), (8343, .pni), (8341, .pni),
    (8339, .pni), (8337, .pni), (8335, .pni), (8333, .pni), (8331, .pni), (8329, .pni),
    (8327, .pni), (8325, .pni), (8323, .pni), (8321, .pni), (8319, .pni), (8317, .pni),
    (7896, .k 3), (7132, .k 0)]),
  (6508, [
    (1362, .f1), (7896, .k 3), (7132, .k 0)]),
  (6517, [
    (1362, .f1), (7896, .k 3), (7132, .k 0)]),
  (6526, [
    (1362, .f1), (7896, .k 3), (7132, .k 0)]),
  (6527, [
    (1362, .f1), (7896, .k 3), (7132, .k 0)]),
  (6532, [
    (1362, .f1), (7896, .k 3), (7132, .k 0)]),
  (6541, [
    (1362, .f1), (7896, .k 3), (7132, .k 0)]),
  (6542, [
    (1362, .f1), (7896, .k 3), (7132, .k 0)]),
  (6543, [
    (1362, .f1), (7896, .k 3), (7132, .k 0)]),
  (6544, [
    (1362, .f1), (7896, .k 3), (7132, .k 0)]),
  (6552, [
    (1362, .f1), (7896, .k 3), (7132, .k 0)]),
  (6558, [
    (1362, .f1), (7896, .k 3), (7132, .k 0)]),
  (6676, [
    (8692, .k 1), (7133, .k 0)]),
  (6679, [
    (8692, .k 1), (7133, .k 0)]),
  (6696, [
    (8692, .k 1), (7133, .k 0)]),
  (6713, [
    (8692, .k 1), (7133, .k 0)]),
  (6730, [
    (8692, .k 1), (7133, .k 0)]),
  (6890, [
    (5514, .zf), (1492, .f1), (8692, .k 1), (7133, .k 0)]),
  (6891, [
    (5514, .zf), (1492, .f1), (8692, .k 1), (7133, .k 0)]),
  (7416, [
    (1492, .f1), (8692, .k 1), (7133, .k 0)]),
  (7425, [
    (1492, .f1), (8692, .k 1), (7133, .k 0)]),
  (7434, [
    (1492, .f1), (8692, .k 1), (7133, .k 0)]),
  (7435, [
    (1492, .f1), (8692, .k 1), (7133, .k 0)]),
  (7437, [
    (1492, .f1), (8692, .k 1), (7133, .k 0)]),
  (7446, [
    (1492, .f1), (8692, .k 1), (7133, .k 0)]),
  (7447, [
    (1492, .f1), (8692, .k 1), (7133, .k 0)]),
  (7448, [
    (1492, .f1), (8692, .k 1), (7133, .k 0)]),
  (7449, [
    (1492, .f1), (8692, .k 1), (7133, .k 0)]),
  (7457, [
    (1492, .f1), (8692, .k 1), (7133, .k 0)]),
  (7463, [
    (1492, .f1), (8692, .k 1), (7133, .k 0)])]

/-- The event tags. -/
@[expose] def evL : List (Nat × List (Nat × VTag)) := [
  (3110, [
    (7237, .bits 32)]),
  (3111, [
    (2683, .bits 32)]),
  (3130, [
    (2690, .bits 32)]),
  (3134, [
    (2693, .bits 32)]),
  (3138, [
    (2696, .bits 32)]),
  (3142, [
    (2699, .bits 32)]),
  (3146, [
    (2702, .bits 32)]),
  (3150, [
    (7242, .bits 32)]),
  (3169, [
    (7239, .bits 32)]),
  (3171, [
    (2704, .bits 32)]),
  (3192, [
    (2711, .bits 32)]),
  (3195, [
    (2714, .bits 32)]),
  (3198, [
    (2717, .bits 32)]),
  (3201, [
    (2720, .bits 32)]),
  (3204, [
    (2723, .bits 32)]),
  (3207, [
    (7242, .bits 32)]),
  (3220, [
    (2727, .bits 32)]),
  (3227, [
    (2729, .bits 32)]),
  (3231, [
    (2730, .bits 32)]),
  (3369, [
    (2848, .bits 32)]),
  (3370, [
    (2849, .bits 32)]),
  (3373, [
    (1224, .bits 32)]),
  (3420, [
    prdS 9750]),
  (3425, [
    prdS 9751]),
  (3428, [
    (2881, .float .f32), (2882, .float .f32), (2883, .float .f32), (2884, .float .f32),
    (2885, .float .f32), (2886, .float .f32), (2887, .float .f32), (2888, .float .f32),
    (2889, .float .f32), (2890, .float .f32), (2891, .float .f32), (2892, .float .f32),
    (2893, .float .f32), (2894, .float .f32), (2895, .float .f32), (2896, .float .f32),
    (2897, .float .f32), (2898, .float .f32), (2899, .float .f32), (2900, .float .f32),
    (2901, .float .f32), (2902, .float .f32), (2903, .float .f32), (2904, .float .f32),
    (2905, .float .f32), (2906, .float .f32), (2907, .float .f32), (2908, .float .f32),
    (2909, .float .f32), (2910, .float .f32), (2911, .float .f32), (2912, .float .f32)]),
  (3446, [
    (2914, .float .f32), (2915, .float .f32), (2916, .float .f32), (2917, .float .f32),
    (2918, .float .f32), (2919, .float .f32), (2920, .float .f32), (2921, .float .f32),
    (2922, .float .f32), (2923, .float .f32), (2924, .float .f32), (2925, .float .f32),
    (2926, .float .f32), (2927, .float .f32), (2928, .float .f32), (2929, .float .f32),
    (2930, .float .f32), (2931, .float .f32), (2932, .float .f32), (2933, .float .f32),
    (2934, .float .f32), (2935, .float .f32), (2936, .float .f32), (2937, .float .f32),
    (2938, .float .f32), (2939, .float .f32), (2940, .float .f32), (2941, .float .f32),
    (2942, .float .f32), (2943, .float .f32), (2944, .float .f32), (2945, .float .f32)]),
  (3463, [
    (2946, .float .f32), (2947, .float .f32), (2948, .float .f32), (2949, .float .f32),
    (2950, .float .f32), (2951, .float .f32), (2952, .float .f32), (2953, .float .f32),
    (2954, .float .f32), (2955, .float .f32), (2956, .float .f32), (2957, .float .f32),
    (2958, .float .f32), (2959, .float .f32), (2960, .float .f32), (2961, .float .f32),
    (2962, .float .f32), (2963, .float .f32), (2964, .float .f32), (2965, .float .f32),
    (2966, .float .f32), (2967, .float .f32), (2968, .float .f32), (2969, .float .f32),
    (2970, .float .f32), (2971, .float .f32), (2972, .float .f32), (2973, .float .f32),
    (2974, .float .f32), (2975, .float .f32), (2976, .float .f32), (2977, .float .f32)]),
  (3481, [
    (2979, .float .f32), (2980, .float .f32), (2981, .float .f32), (2982, .float .f32),
    (2983, .float .f32), (2984, .float .f32), (2985, .float .f32), (2986, .float .f32),
    (2987, .float .f32), (2988, .float .f32), (2989, .float .f32), (2990, .float .f32),
    (2991, .float .f32), (2992, .float .f32), (2993, .float .f32), (2994, .float .f32),
    (2995, .float .f32), (2996, .float .f32), (2997, .float .f32), (2998, .float .f32),
    (2999, .float .f32), (3000, .float .f32), (3001, .float .f32), (3002, .float .f32),
    (3003, .float .f32), (3004, .float .f32), (3005, .float .f32), (3006, .float .f32),
    (3007, .float .f32), (3008, .float .f32), (3009, .float .f32), (3010, .float .f32)]),
  (3498, [
    prdS 9752]),
  (4859, [
    (3944, .bits 32), prdS 623]),
  (4874, [
    prdS 9753]),
  (5109, [
    prdS 9754]),
  (5112, [
    (4038, .float .f32), (4039, .float .f32), (4040, .float .f32), (4041, .float .f32),
    (4042, .float .f32), (4043, .float .f32), (4044, .float .f32), (4045, .float .f32),
    (4046, .float .f32), (4047, .float .f32), (4048, .float .f32), (4049, .float .f32),
    (4050, .float .f32), (4051, .float .f32), (4052, .float .f32), (4053, .float .f32),
    (4054, .float .f32), (4055, .float .f32), (4056, .float .f32), (4057, .float .f32),
    (4058, .float .f32), (4059, .float .f32), (4060, .float .f32), (4061, .float .f32),
    (4062, .float .f32), (4063, .float .f32), (4064, .float .f32), (4065, .float .f32),
    (4066, .float .f32), (4067, .float .f32), (4068, .float .f32), (4069, .float .f32)]),
  (5129, [
    (4070, .float .f32), (4071, .float .f32), (4072, .float .f32), (4073, .float .f32),
    (4074, .float .f32), (4075, .float .f32), (4076, .float .f32), (4077, .float .f32),
    (4078, .float .f32), (4079, .float .f32), (4080, .float .f32), (4081, .float .f32),
    (4082, .float .f32), (4083, .float .f32), (4084, .float .f32), (4085, .float .f32),
    (4086, .float .f32), (4087, .float .f32), (4088, .float .f32), (4089, .float .f32),
    (4090, .float .f32), (4091, .float .f32), (4092, .float .f32), (4093, .float .f32),
    (4094, .float .f32), (4095, .float .f32), (4096, .float .f32), (4097, .float .f32),
    (4098, .float .f32), (4099, .float .f32), (4100, .float .f32), (4101, .float .f32)]),
  (5146, [
    (4102, .float .f32), (4103, .float .f32), (4104, .float .f32), (4105, .float .f32),
    (4106, .float .f32), (4107, .float .f32), (4108, .float .f32), (4109, .float .f32),
    (4110, .float .f32), (4111, .float .f32), (4112, .float .f32), (4113, .float .f32),
    (4114, .float .f32), (4115, .float .f32), (4116, .float .f32), (4117, .float .f32),
    (4118, .float .f32), (4119, .float .f32), (4120, .float .f32), (4121, .float .f32),
    (4122, .float .f32), (4123, .float .f32), (4124, .float .f32), (4125, .float .f32),
    (4126, .float .f32), (4127, .float .f32), (4128, .float .f32), (4129, .float .f32),
    (4130, .float .f32), (4131, .float .f32), (4132, .float .f32), (4133, .float .f32)]),
  (5163, [
    (4134, .float .f32), (4135, .float .f32), (4136, .float .f32), (4137, .float .f32),
    (4138, .float .f32), (4139, .float .f32), (4140, .float .f32), (4141, .float .f32),
    (4142, .float .f32), (4143, .float .f32), (4144, .float .f32), (4145, .float .f32),
    (4146, .float .f32), (4147, .float .f32), (4148, .float .f32), (4149, .float .f32),
    (4150, .float .f32), (4151, .float .f32), (4152, .float .f32), (4153, .float .f32),
    (4154, .float .f32), (4155, .float .f32), (4156, .float .f32), (4157, .float .f32),
    (4158, .float .f32), (4159, .float .f32), (4160, .float .f32), (4161, .float .f32),
    (4162, .float .f32), (4163, .float .f32), (4164, .float .f32), (4165, .float .f32)]),
  (5181, [
    prdS 9755]),
  (6544, [
    (5115, .bits 32), prdS 638]),
  (6558, [
    prdS 9820]),
  (6676, [
    prdS 9821]),
  (6679, [
    (5188, .float .f32), (5189, .float .f32), (5190, .float .f32), (5191, .float .f32),
    (5192, .float .f32), (5193, .float .f32), (5194, .float .f32), (5195, .float .f32),
    (5196, .float .f32), (5197, .float .f32), (5198, .float .f32), (5199, .float .f32),
    (5200, .float .f32), (5201, .float .f32), (5202, .float .f32), (5203, .float .f32),
    (5204, .float .f32), (5205, .float .f32), (5206, .float .f32), (5207, .float .f32),
    (5208, .float .f32), (5209, .float .f32), (5210, .float .f32), (5211, .float .f32),
    (5212, .float .f32), (5213, .float .f32), (5214, .float .f32), (5215, .float .f32),
    (5216, .float .f32), (5217, .float .f32), (5218, .float .f32), (5219, .float .f32)]),
  (6696, [
    (5220, .float .f32), (5221, .float .f32), (5222, .float .f32), (5223, .float .f32),
    (5224, .float .f32), (5225, .float .f32), (5226, .float .f32), (5227, .float .f32),
    (5228, .float .f32), (5229, .float .f32), (5230, .float .f32), (5231, .float .f32),
    (5232, .float .f32), (5233, .float .f32), (5234, .float .f32), (5235, .float .f32),
    (5236, .float .f32), (5237, .float .f32), (5238, .float .f32), (5239, .float .f32),
    (5240, .float .f32), (5241, .float .f32), (5242, .float .f32), (5243, .float .f32),
    (5244, .float .f32), (5245, .float .f32), (5246, .float .f32), (5247, .float .f32),
    (5248, .float .f32), (5249, .float .f32), (5250, .float .f32), (5251, .float .f32)]),
  (6713, [
    (5252, .float .f32), (5253, .float .f32), (5254, .float .f32), (5255, .float .f32),
    (5256, .float .f32), (5257, .float .f32), (5258, .float .f32), (5259, .float .f32),
    (5260, .float .f32), (5261, .float .f32), (5262, .float .f32), (5263, .float .f32),
    (5264, .float .f32), (5265, .float .f32), (5266, .float .f32), (5267, .float .f32),
    (5268, .float .f32), (5269, .float .f32), (5270, .float .f32), (5271, .float .f32),
    (5272, .float .f32), (5273, .float .f32), (5274, .float .f32), (5275, .float .f32),
    (5276, .float .f32), (5277, .float .f32), (5278, .float .f32), (5279, .float .f32),
    (5280, .float .f32), (5281, .float .f32), (5282, .float .f32), (5283, .float .f32)]),
  (6730, [
    (5284, .float .f32), (5285, .float .f32), (5286, .float .f32), (5287, .float .f32),
    (5288, .float .f32), (5289, .float .f32), (5290, .float .f32), (5291, .float .f32),
    (5292, .float .f32), (5293, .float .f32), (5294, .float .f32), (5295, .float .f32),
    (5296, .float .f32), (5297, .float .f32), (5298, .float .f32), (5299, .float .f32),
    (5300, .float .f32), (5301, .float .f32), (5302, .float .f32), (5303, .float .f32),
    (5304, .float .f32), (5305, .float .f32), (5306, .float .f32), (5307, .float .f32),
    (5308, .float .f32), (5309, .float .f32), (5310, .float .f32), (5311, .float .f32),
    (5312, .float .f32), (5313, .float .f32), (5314, .float .f32), (5315, .float .f32)]),
  (7449, [
    (5798, .bits 32), prdS 647]),
  (7463, [
    prdS 9886]),
  (7621, [
    (7259, .bits 32)]),
  (7622, [
    (5815, .bits 32)]),
  (7642, [
    (5822, .bits 32)]),
  (7645, [
    (5825, .bits 32)]),
  (7648, [
    (5828, .bits 32)]),
  (7651, [
    (5831, .bits 32)]),
  (7654, [
    (5834, .bits 32)]),
  (7657, [
    (7264, .bits 32)]),
  (7677, [
    (7261, .bits 32)]),
  (7679, [
    (5836, .bits 32)]),
  (7700, [
    (5843, .bits 32)]),
  (7703, [
    (5846, .bits 32)]),
  (7706, [
    (5849, .bits 32)]),
  (7709, [
    (5852, .bits 32)]),
  (7712, [
    (5855, .bits 32)]),
  (7715, [
    (7264, .bits 32)]),
  (7726, [
    (5860, .bits 32)]),
  (7731, [
    (5862, .bits 32)]),
  (7732, [
    (5863, .bits 32)]),
  (7738, [
    prdS 9887])]

/-- The event classes. -/
@[expose] def evXL : List (Nat × List (Nat × XC)) := [
  (3501, [
    (3011, .bw), (3012, .bw), (3013, .bw), (3014, .bw)]),
  (3506, [
    (3015, .bw), (3016, .bw), (3017, .bw), (3018, .bw)]),
  (3511, [
    (3019, .bw), (3020, .bw), (3021, .bw), (3022, .bw)]),
  (3516, [
    (3023, .bw), (3024, .bw), (3025, .bw), (3026, .bw)]),
  (3521, [
    (3027, .bw), (3028, .bw), (3029, .bw), (3030, .bw)]),
  (3526, [
    (3031, .bw), (3032, .bw), (3033, .bw), (3034, .bw)]),
  (3531, [
    (3035, .bw), (3036, .bw), (3037, .bw), (3038, .bw)]),
  (3536, [
    (3039, .bw), (3040, .bw), (3041, .bw), (3042, .bw)]),
  (3541, [
    (3043, .bw), (3044, .bw), (3045, .bw), (3046, .bw)]),
  (3546, [
    (3047, .bw), (3048, .bw), (3049, .bw), (3050, .bw)]),
  (3551, [
    (3051, .bw), (3052, .bw), (3053, .bw), (3054, .bw)]),
  (3556, [
    (3055, .bw), (3056, .bw), (3057, .bw), (3058, .bw)]),
  (3561, [
    (3059, .bw), (3060, .bw), (3061, .bw), (3062, .bw)]),
  (3566, [
    (3063, .bw), (3064, .bw), (3065, .bw), (3066, .bw)]),
  (3571, [
    (3067, .bw), (3068, .bw), (3069, .bw), (3070, .bw)]),
  (3576, [
    (3071, .bw), (3072, .bw), (3073, .bw), (3074, .bw)]),
  (5189, [
    (4171, .bw), (4172, .bw), (4173, .bw), (4174, .bw)]),
  (5194, [
    (4175, .bw), (4176, .bw), (4177, .bw), (4178, .bw)]),
  (5199, [
    (4179, .bw), (4180, .bw), (4181, .bw), (4182, .bw)]),
  (5204, [
    (4183, .bw), (4184, .bw), (4185, .bw), (4186, .bw)]),
  (5209, [
    (4187, .bw), (4188, .bw), (4189, .bw), (4190, .bw)]),
  (5214, [
    (4191, .bw), (4192, .bw), (4193, .bw), (4194, .bw)]),
  (5219, [
    (4195, .bw), (4196, .bw), (4197, .bw), (4198, .bw)]),
  (5224, [
    (4199, .bw), (4200, .bw), (4201, .bw), (4202, .bw)]),
  (5229, [
    (4203, .bw), (4204, .bw), (4205, .bw), (4206, .bw)]),
  (5234, [
    (4207, .bw), (4208, .bw), (4209, .bw), (4210, .bw)]),
  (5239, [
    (4211, .bw), (4212, .bw), (4213, .bw), (4214, .bw)]),
  (5244, [
    (4215, .bw), (4216, .bw), (4217, .bw), (4218, .bw)]),
  (5249, [
    (4219, .bw), (4220, .bw), (4221, .bw), (4222, .bw)]),
  (5254, [
    (4223, .bw), (4224, .bw), (4225, .bw), (4226, .bw)]),
  (5259, [
    (4227, .bw), (4228, .bw), (4229, .bw), (4230, .bw)]),
  (5264, [
    (4231, .bw), (4232, .bw), (4233, .bw), (4234, .bw)])]

/-- The provided registers. -/
@[expose] def provL : List (Nat × List Nat) := [
  (3102, [
    7247, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3103, [
    7247, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3110, [
    7237, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3111, [
    2683, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3130, [
    2690, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3134, [
    2693, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3138, [
    2696, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3142, [
    2699, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3146, [
    2702, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3150, [
    7242, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3169, [
    7239, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3171, [
    2704, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3192, [
    2711, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3195, [
    2714, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3198, [
    2717, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3201, [
    2720, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3204, [
    2723, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3207, [
    7242, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3220, [
    2727, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3227, [
    2729, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3231, [
    2730, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3369, [
    2848, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3370, [
    2849, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3373, [
    1224, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3420, [
    9750, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3425, [
    9751, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3428, [
    2881, 2882, 2883, 2884, 2885, 2886, 2887, 2888, 2889, 2890, 2891, 2892, 2893, 2894, 2895,
    2896, 2897, 2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905, 2906, 2907, 2908, 2909, 2910,
    2911, 2912, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3446, [
    2914, 2915, 2916, 2917, 2918, 2919, 2920, 2921, 2922, 2923, 2924, 2925, 2926, 2927, 2928,
    2929, 2930, 2931, 2932, 2933, 2934, 2935, 2936, 2937, 2938, 2939, 2940, 2941, 2942, 2943,
    2944, 2945, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3463, [
    2946, 2947, 2948, 2949, 2950, 2951, 2952, 2953, 2954, 2955, 2956, 2957, 2958, 2959, 2960,
    2961, 2962, 2963, 2964, 2965, 2966, 2967, 2968, 2969, 2970, 2971, 2972, 2973, 2974, 2975,
    2976, 2977, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3481, [
    2979, 2980, 2981, 2982, 2983, 2984, 2985, 2986, 2987, 2988, 2989, 2990, 2991, 2992, 2993,
    2994, 2995, 2996, 2997, 2998, 2999, 3000, 3001, 3002, 3003, 3004, 3005, 3006, 3007, 3008,
    3009, 3010, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3498, [
    9752, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (3501, [
    3011, 3012, 3013, 3014, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3506, [
    3015, 3016, 3017, 3018, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3511, [
    3019, 3020, 3021, 3022, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3516, [
    3023, 3024, 3025, 3026, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3521, [
    3027, 3028, 3029, 3030, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3526, [
    3031, 3032, 3033, 3034, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3531, [
    3035, 3036, 3037, 3038, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3536, [
    3039, 3040, 3041, 3042, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3541, [
    3043, 3044, 3045, 3046, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3546, [
    3047, 3048, 3049, 3050, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3551, [
    3051, 3052, 3053, 3054, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3556, [
    3055, 3056, 3057, 3058, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3561, [
    3059, 3060, 3061, 3062, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3566, [
    3063, 3064, 3065, 3066, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3571, [
    3067, 3068, 3069, 3070, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3576, [
    3071, 3072, 3073, 3074, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (3581, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 793, 792, 791, 790,
    789, 788, 787, 786, 801, 800, 799, 798, 797, 796, 795, 794, 809, 808, 807, 806, 805, 804, 803,
    802, 817, 816, 815, 814, 813, 812, 811, 810, 825, 824, 823, 822, 821, 820, 819, 818, 833, 832,
    831, 830, 829, 828, 827, 826, 841, 840, 839, 838, 837, 836, 835, 834, 849, 848, 847, 846, 845,
    844, 843, 842, 857, 856, 855, 854, 853, 852, 851, 850, 865, 864, 863, 862, 861, 860, 859, 858,
    873, 872, 871, 870, 869, 868, 867, 866, 881, 880, 879, 878, 877, 876, 875, 874, 889, 888, 887,
    886, 885, 884, 883, 882, 897, 896, 895, 894, 893, 892, 891, 890, 905, 904, 903, 902, 901, 900,
    899, 898, 913, 912, 911, 910, 909, 908, 907, 906]),
  (3583, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 793, 792, 791, 790,
    789, 788, 787, 786, 801, 800, 799, 798, 797, 796, 795, 794, 809, 808, 807, 806, 805, 804, 803,
    802, 817, 816, 815, 814, 813, 812, 811, 810, 825, 824, 823, 822, 821, 820, 819, 818, 833, 832,
    831, 830, 829, 828, 827, 826, 841, 840, 839, 838, 837, 836, 835, 834, 849, 848, 847, 846, 845,
    844, 843, 842, 857, 856, 855, 854, 853, 852, 851, 850, 865, 864, 863, 862, 861, 860, 859, 858,
    873, 872, 871, 870, 869, 868, 867, 866, 881, 880, 879, 878, 877, 876, 875, 874, 889, 888, 887,
    886, 885, 884, 883, 882, 897, 896, 895, 894, 893, 892, 891, 890, 905, 904, 903, 902, 901, 900,
    899, 898, 913, 912, 911, 910, 909, 908, 907, 906]),
  (3590, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 793, 792, 791, 790,
    789, 788, 787, 786, 801, 800, 799, 798, 797, 796, 795, 794, 809, 808, 807, 806, 805, 804, 803,
    802, 817, 816, 815, 814, 813, 812, 811, 810, 825, 824, 823, 822, 821, 820, 819, 818, 833, 832,
    831, 830, 829, 828, 827, 826, 841, 840, 839, 838, 837, 836, 835, 834, 849, 848, 847, 846, 845,
    844, 843, 842, 857, 856, 855, 854, 853, 852, 851, 850, 865, 864, 863, 862, 861, 860, 859, 858,
    873, 872, 871, 870, 869, 868, 867, 866, 881, 880, 879, 878, 877, 876, 875, 874, 889, 888, 887,
    886, 885, 884, 883, 882, 897, 896, 895, 894, 893, 892, 891, 890, 905, 904, 903, 902, 901, 900,
    899, 898, 913, 912, 911, 910, 909, 908, 907, 906]),
  (4397, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4826, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4835, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4844, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4845, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4847, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4856, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4857, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4858, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4859, [
    3944, 623, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4867, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (4874, [
    9753, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5109, [
    9754, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5112, [
    4038, 4039, 4040, 4041, 4042, 4043, 4044, 4045, 4046, 4047, 4048, 4049, 4050, 4051, 4052,
    4053, 4054, 4055, 4056, 4057, 4058, 4059, 4060, 4061, 4062, 4063, 4064, 4065, 4066, 4067,
    4068, 4069, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5129, [
    4070, 4071, 4072, 4073, 4074, 4075, 4076, 4077, 4078, 4079, 4080, 4081, 4082, 4083, 4084,
    4085, 4086, 4087, 4088, 4089, 4090, 4091, 4092, 4093, 4094, 4095, 4096, 4097, 4098, 4099,
    4100, 4101, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5146, [
    4102, 4103, 4104, 4105, 4106, 4107, 4108, 4109, 4110, 4111, 4112, 4113, 4114, 4115, 4116,
    4117, 4118, 4119, 4120, 4121, 4122, 4123, 4124, 4125, 4126, 4127, 4128, 4129, 4130, 4131,
    4132, 4133, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5163, [
    4134, 4135, 4136, 4137, 4138, 4139, 4140, 4141, 4142, 4143, 4144, 4145, 4146, 4147, 4148,
    4149, 4150, 4151, 4152, 4153, 4154, 4155, 4156, 4157, 4158, 4159, 4160, 4161, 4162, 4163,
    4164, 4165, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5181, [
    9755, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5189, [
    4171, 4172, 4173, 4174, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5194, [
    4175, 4176, 4177, 4178, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5199, [
    4179, 4180, 4181, 4182, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5204, [
    4183, 4184, 4185, 4186, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5209, [
    4187, 4188, 4189, 4190, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5214, [
    4191, 4192, 4193, 4194, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5219, [
    4195, 4196, 4197, 4198, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5224, [
    4199, 4200, 4201, 4202, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5229, [
    4203, 4204, 4205, 4206, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5234, [
    4207, 4208, 4209, 4210, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5239, [
    4211, 4212, 4213, 4214, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5244, [
    4215, 4216, 4217, 4218, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5249, [
    4219, 4220, 4221, 4222, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5254, [
    4223, 4224, 4225, 4226, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5259, [
    4227, 4228, 4229, 4230, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5264, [
    4231, 4232, 4233, 4234, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503,
      7506]),
  (5269, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 921, 920, 919, 918,
    917, 916, 915, 914, 929, 928, 927, 926, 925, 924, 923, 922, 937, 936, 935, 934, 933, 932, 931,
    930, 945, 944, 943, 942, 941, 940, 939, 938, 953, 952, 951, 950, 949, 948, 947, 946, 961, 960,
    959, 958, 957, 956, 955, 954, 969, 968, 967, 966, 965, 964, 963, 962, 977, 976, 975, 974, 973,
    972, 971, 970, 985, 984, 983, 982, 981, 980, 979, 978, 993, 992, 991, 990, 989, 988, 987, 986,
    1001, 1000, 999, 998, 997, 996, 995, 994, 1009, 1008, 1007, 1006, 1005, 1004, 1003, 1002,
    1017, 1016, 1015, 1014, 1013, 1012, 1011, 1010, 1025, 1024, 1023, 1022, 1021, 1020, 1019,
    1018, 1033, 1032, 1031, 1030, 1029, 1028, 1027, 1026, 1041, 1040, 1039, 1038, 1037, 1036,
    1035, 1034]),
  (5271, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 921, 920, 919, 918,
    917, 916, 915, 914, 929, 928, 927, 926, 925, 924, 923, 922, 937, 936, 935, 934, 933, 932, 931,
    930, 945, 944, 943, 942, 941, 940, 939, 938, 953, 952, 951, 950, 949, 948, 947, 946, 961, 960,
    959, 958, 957, 956, 955, 954, 969, 968, 967, 966, 965, 964, 963, 962, 977, 976, 975, 974, 973,
    972, 971, 970, 985, 984, 983, 982, 981, 980, 979, 978, 993, 992, 991, 990, 989, 988, 987, 986,
    1001, 1000, 999, 998, 997, 996, 995, 994, 1009, 1008, 1007, 1006, 1005, 1004, 1003, 1002,
    1017, 1016, 1015, 1014, 1013, 1012, 1011, 1010, 1025, 1024, 1023, 1022, 1021, 1020, 1019,
    1018, 1033, 1032, 1031, 1030, 1029, 1028, 1027, 1026, 1041, 1040, 1039, 1038, 1037, 1036,
    1035, 1034]),
  (5278, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506, 921, 920, 919, 918,
    917, 916, 915, 914, 929, 928, 927, 926, 925, 924, 923, 922, 937, 936, 935, 934, 933, 932, 931,
    930, 945, 944, 943, 942, 941, 940, 939, 938, 953, 952, 951, 950, 949, 948, 947, 946, 961, 960,
    959, 958, 957, 956, 955, 954, 969, 968, 967, 966, 965, 964, 963, 962, 977, 976, 975, 974, 973,
    972, 971, 970, 985, 984, 983, 982, 981, 980, 979, 978, 993, 992, 991, 990, 989, 988, 987, 986,
    1001, 1000, 999, 998, 997, 996, 995, 994, 1009, 1008, 1007, 1006, 1005, 1004, 1003, 1002,
    1017, 1016, 1015, 1014, 1013, 1012, 1011, 1010, 1025, 1024, 1023, 1022, 1021, 1020, 1019,
    1018, 1033, 1032, 1031, 1030, 1029, 1028, 1027, 1026, 1041, 1040, 1039, 1038, 1037, 1036,
    1035, 1034]),
  (5682, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (5683, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6508, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6517, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6526, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6527, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6532, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6541, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6542, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6543, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6544, [
    5115, 638, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6552, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6558, [
    9820, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6676, [
    9821, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6679, [
    5188, 5189, 5190, 5191, 5192, 5193, 5194, 5195, 5196, 5197, 5198, 5199, 5200, 5201, 5202,
    5203, 5204, 5205, 5206, 5207, 5208, 5209, 5210, 5211, 5212, 5213, 5214, 5215, 5216, 5217,
    5218, 5219, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6696, [
    5220, 5221, 5222, 5223, 5224, 5225, 5226, 5227, 5228, 5229, 5230, 5231, 5232, 5233, 5234,
    5235, 5236, 5237, 5238, 5239, 5240, 5241, 5242, 5243, 5244, 5245, 5246, 5247, 5248, 5249,
    5250, 5251, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6713, [
    5252, 5253, 5254, 5255, 5256, 5257, 5258, 5259, 5260, 5261, 5262, 5263, 5264, 5265, 5266,
    5267, 5268, 5269, 5270, 5271, 5272, 5273, 5274, 5275, 5276, 5277, 5278, 5279, 5280, 5281,
    5282, 5283, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6730, [
    5284, 5285, 5286, 5287, 5288, 5289, 5290, 5291, 5292, 5293, 5294, 5295, 5296, 5297, 5298,
    5299, 5300, 5301, 5302, 5303, 5304, 5305, 5306, 5307, 5308, 5309, 5310, 5311, 5312, 5313,
    5314, 5315, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6890, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (6891, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7416, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7425, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7434, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7435, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7437, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7446, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7447, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7448, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7449, [
    5798, 647, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7457, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7463, [
    9886, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7614, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7615, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7616, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7621, [
    7259, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7622, [
    5815, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7642, [
    5822, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7645, [
    5825, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7648, [
    5828, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7651, [
    5831, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7654, [
    5834, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7657, [
    7264, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7677, [
    7261, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7679, [
    5836, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7700, [
    5843, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7703, [
    5846, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7706, [
    5849, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7709, [
    5852, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7712, [
    5855, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7715, [
    7264, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7726, [
    5860, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7731, [
    5862, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7732, [
    5863, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7738, [
    9887, 1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (7741, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506]),
  (9205, [
    1062, 1069, 1072, 2390, 2535, 6495, 6497, 7500, 7501, 7502, 7503, 7506])]

/-- The site tags. -/
@[expose] def atdEL : List (Nat × List (Nat × VTag)) := [
  (3102, [
    (7247, .bits 32), (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32),
    (2535, .bits 32), (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64),
    (7502, .bits 64), (7503, .bits 64), (7506, .bits 64)]),
  (3103, [
    (7247, .bits 32), (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32),
    (2535, .bits 32), (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64),
    (7502, .bits 64), (7503, .bits 64), (7506, .bits 64)]),
  (3110, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3111, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3130, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3134, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3138, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3142, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3146, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3150, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3169, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3171, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3192, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3195, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3198, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3201, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3204, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3207, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3220, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3227, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3231, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3369, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3370, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3373, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3420, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3425, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3428, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3446, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3463, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3481, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3498, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3501, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3506, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3511, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3516, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3521, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3526, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3531, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3536, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3541, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3546, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3551, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3556, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3561, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3566, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3571, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3576, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3581, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3583, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (3590, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (4397, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (4826, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (4835, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (4844, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (4845, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (4847, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (4856, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (4857, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (4858, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (4859, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (4867, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (4874, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5109, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5112, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5129, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5146, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5163, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5181, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5189, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5194, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5199, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5204, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5209, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5214, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5219, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5224, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5229, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5234, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5239, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5244, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5249, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5254, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5259, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5264, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5269, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5271, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5278, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5682, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (5683, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6508, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6517, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6526, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6527, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6532, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6541, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6542, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6543, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6544, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6552, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6558, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6676, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6679, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6696, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6713, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6730, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6890, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (6891, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7416, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7425, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7434, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7435, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7437, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7446, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7447, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7448, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7449, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7457, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7463, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7614, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7615, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7616, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7621, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7622, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7642, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7645, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7648, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7651, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7654, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7657, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7677, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7679, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7700, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7703, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7706, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7709, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7712, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7715, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7726, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7731, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7732, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7738, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (7741, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)]),
  (9205, [
    (1062, .bits 32), (1069, .bits 32), (1072, .bits 32), (2390, .bits 32), (2535, .bits 32),
    (6495, .bits 32), (6497, .bits 32), (7500, .bits 64), (7501, .bits 64), (7502, .bits 64),
    (7503, .bits 64), (7506, .bits 64)])]

/-- The site classes. -/
@[expose] def atdXL : List (Nat × List (Nat × XC)) := [
  (3581, [
    (793, .half), (792, .half), (791, .half), (790, .half), (789, .half), (788, .half),
    (787, .half), (786, .half), (801, .half), (800, .half), (799, .half), (798, .half),
    (797, .half), (796, .half), (795, .half), (794, .half), (809, .half), (808, .half),
    (807, .half), (806, .half), (805, .half), (804, .half), (803, .half), (802, .half),
    (817, .half), (816, .half), (815, .half), (814, .half), (813, .half), (812, .half),
    (811, .half), (810, .half), (825, .half), (824, .half), (823, .half), (822, .half),
    (821, .half), (820, .half), (819, .half), (818, .half), (833, .half), (832, .half),
    (831, .half), (830, .half), (829, .half), (828, .half), (827, .half), (826, .half),
    (841, .half), (840, .half), (839, .half), (838, .half), (837, .half), (836, .half),
    (835, .half), (834, .half), (849, .half), (848, .half), (847, .half), (846, .half),
    (845, .half), (844, .half), (843, .half), (842, .half), (857, .half), (856, .half),
    (855, .half), (854, .half), (853, .half), (852, .half), (851, .half), (850, .half),
    (865, .half), (864, .half), (863, .half), (862, .half), (861, .half), (860, .half),
    (859, .half), (858, .half), (873, .half), (872, .half), (871, .half), (870, .half),
    (869, .half), (868, .half), (867, .half), (866, .half), (881, .half), (880, .half),
    (879, .half), (878, .half), (877, .half), (876, .half), (875, .half), (874, .half),
    (889, .half), (888, .half), (887, .half), (886, .half), (885, .half), (884, .half),
    (883, .half), (882, .half), (897, .half), (896, .half), (895, .half), (894, .half),
    (893, .half), (892, .half), (891, .half), (890, .half), (905, .half), (904, .half),
    (903, .half), (902, .half), (901, .half), (900, .half), (899, .half), (898, .half),
    (913, .half), (912, .half), (911, .half), (910, .half), (909, .half), (908, .half),
    (907, .half), (906, .half)]),
  (3583, [
    (793, .half), (792, .half), (791, .half), (790, .half), (789, .half), (788, .half),
    (787, .half), (786, .half), (801, .half), (800, .half), (799, .half), (798, .half),
    (797, .half), (796, .half), (795, .half), (794, .half), (809, .half), (808, .half),
    (807, .half), (806, .half), (805, .half), (804, .half), (803, .half), (802, .half),
    (817, .half), (816, .half), (815, .half), (814, .half), (813, .half), (812, .half),
    (811, .half), (810, .half), (825, .half), (824, .half), (823, .half), (822, .half),
    (821, .half), (820, .half), (819, .half), (818, .half), (833, .half), (832, .half),
    (831, .half), (830, .half), (829, .half), (828, .half), (827, .half), (826, .half),
    (841, .half), (840, .half), (839, .half), (838, .half), (837, .half), (836, .half),
    (835, .half), (834, .half), (849, .half), (848, .half), (847, .half), (846, .half),
    (845, .half), (844, .half), (843, .half), (842, .half), (857, .half), (856, .half),
    (855, .half), (854, .half), (853, .half), (852, .half), (851, .half), (850, .half),
    (865, .half), (864, .half), (863, .half), (862, .half), (861, .half), (860, .half),
    (859, .half), (858, .half), (873, .half), (872, .half), (871, .half), (870, .half),
    (869, .half), (868, .half), (867, .half), (866, .half), (881, .half), (880, .half),
    (879, .half), (878, .half), (877, .half), (876, .half), (875, .half), (874, .half),
    (889, .half), (888, .half), (887, .half), (886, .half), (885, .half), (884, .half),
    (883, .half), (882, .half), (897, .half), (896, .half), (895, .half), (894, .half),
    (893, .half), (892, .half), (891, .half), (890, .half), (905, .half), (904, .half),
    (903, .half), (902, .half), (901, .half), (900, .half), (899, .half), (898, .half),
    (913, .half), (912, .half), (911, .half), (910, .half), (909, .half), (908, .half),
    (907, .half), (906, .half)]),
  (3590, [
    (793, .half), (792, .half), (791, .half), (790, .half), (789, .half), (788, .half),
    (787, .half), (786, .half), (801, .half), (800, .half), (799, .half), (798, .half),
    (797, .half), (796, .half), (795, .half), (794, .half), (809, .half), (808, .half),
    (807, .half), (806, .half), (805, .half), (804, .half), (803, .half), (802, .half),
    (817, .half), (816, .half), (815, .half), (814, .half), (813, .half), (812, .half),
    (811, .half), (810, .half), (825, .half), (824, .half), (823, .half), (822, .half),
    (821, .half), (820, .half), (819, .half), (818, .half), (833, .half), (832, .half),
    (831, .half), (830, .half), (829, .half), (828, .half), (827, .half), (826, .half),
    (841, .half), (840, .half), (839, .half), (838, .half), (837, .half), (836, .half),
    (835, .half), (834, .half), (849, .half), (848, .half), (847, .half), (846, .half),
    (845, .half), (844, .half), (843, .half), (842, .half), (857, .half), (856, .half),
    (855, .half), (854, .half), (853, .half), (852, .half), (851, .half), (850, .half),
    (865, .half), (864, .half), (863, .half), (862, .half), (861, .half), (860, .half),
    (859, .half), (858, .half), (873, .half), (872, .half), (871, .half), (870, .half),
    (869, .half), (868, .half), (867, .half), (866, .half), (881, .half), (880, .half),
    (879, .half), (878, .half), (877, .half), (876, .half), (875, .half), (874, .half),
    (889, .half), (888, .half), (887, .half), (886, .half), (885, .half), (884, .half),
    (883, .half), (882, .half), (897, .half), (896, .half), (895, .half), (894, .half),
    (893, .half), (892, .half), (891, .half), (890, .half), (905, .half), (904, .half),
    (903, .half), (902, .half), (901, .half), (900, .half), (899, .half), (898, .half),
    (913, .half), (912, .half), (911, .half), (910, .half), (909, .half), (908, .half),
    (907, .half), (906, .half)]),
  (5269, [
    (921, .half), (920, .half), (919, .half), (918, .half), (917, .half), (916, .half),
    (915, .half), (914, .half), (929, .half), (928, .half), (927, .half), (926, .half),
    (925, .half), (924, .half), (923, .half), (922, .half), (937, .half), (936, .half),
    (935, .half), (934, .half), (933, .half), (932, .half), (931, .half), (930, .half),
    (945, .half), (944, .half), (943, .half), (942, .half), (941, .half), (940, .half),
    (939, .half), (938, .half), (953, .half), (952, .half), (951, .half), (950, .half),
    (949, .half), (948, .half), (947, .half), (946, .half), (961, .half), (960, .half),
    (959, .half), (958, .half), (957, .half), (956, .half), (955, .half), (954, .half),
    (969, .half), (968, .half), (967, .half), (966, .half), (965, .half), (964, .half),
    (963, .half), (962, .half), (977, .half), (976, .half), (975, .half), (974, .half),
    (973, .half), (972, .half), (971, .half), (970, .half), (985, .half), (984, .half),
    (983, .half), (982, .half), (981, .half), (980, .half), (979, .half), (978, .half),
    (993, .half), (992, .half), (991, .half), (990, .half), (989, .half), (988, .half),
    (987, .half), (986, .half), (1001, .half), (1000, .half), (999, .half), (998, .half),
    (997, .half), (996, .half), (995, .half), (994, .half), (1009, .half), (1008, .half),
    (1007, .half), (1006, .half), (1005, .half), (1004, .half), (1003, .half), (1002, .half),
    (1017, .half), (1016, .half), (1015, .half), (1014, .half), (1013, .half), (1012, .half),
    (1011, .half), (1010, .half), (1025, .half), (1024, .half), (1023, .half), (1022, .half),
    (1021, .half), (1020, .half), (1019, .half), (1018, .half), (1033, .half), (1032, .half),
    (1031, .half), (1030, .half), (1029, .half), (1028, .half), (1027, .half), (1026, .half),
    (1041, .half), (1040, .half), (1039, .half), (1038, .half), (1037, .half), (1036, .half),
    (1035, .half), (1034, .half)]),
  (5271, [
    (921, .half), (920, .half), (919, .half), (918, .half), (917, .half), (916, .half),
    (915, .half), (914, .half), (929, .half), (928, .half), (927, .half), (926, .half),
    (925, .half), (924, .half), (923, .half), (922, .half), (937, .half), (936, .half),
    (935, .half), (934, .half), (933, .half), (932, .half), (931, .half), (930, .half),
    (945, .half), (944, .half), (943, .half), (942, .half), (941, .half), (940, .half),
    (939, .half), (938, .half), (953, .half), (952, .half), (951, .half), (950, .half),
    (949, .half), (948, .half), (947, .half), (946, .half), (961, .half), (960, .half),
    (959, .half), (958, .half), (957, .half), (956, .half), (955, .half), (954, .half),
    (969, .half), (968, .half), (967, .half), (966, .half), (965, .half), (964, .half),
    (963, .half), (962, .half), (977, .half), (976, .half), (975, .half), (974, .half),
    (973, .half), (972, .half), (971, .half), (970, .half), (985, .half), (984, .half),
    (983, .half), (982, .half), (981, .half), (980, .half), (979, .half), (978, .half),
    (993, .half), (992, .half), (991, .half), (990, .half), (989, .half), (988, .half),
    (987, .half), (986, .half), (1001, .half), (1000, .half), (999, .half), (998, .half),
    (997, .half), (996, .half), (995, .half), (994, .half), (1009, .half), (1008, .half),
    (1007, .half), (1006, .half), (1005, .half), (1004, .half), (1003, .half), (1002, .half),
    (1017, .half), (1016, .half), (1015, .half), (1014, .half), (1013, .half), (1012, .half),
    (1011, .half), (1010, .half), (1025, .half), (1024, .half), (1023, .half), (1022, .half),
    (1021, .half), (1020, .half), (1019, .half), (1018, .half), (1033, .half), (1032, .half),
    (1031, .half), (1030, .half), (1029, .half), (1028, .half), (1027, .half), (1026, .half),
    (1041, .half), (1040, .half), (1039, .half), (1038, .half), (1037, .half), (1036, .half),
    (1035, .half), (1034, .half)]),
  (5278, [
    (921, .half), (920, .half), (919, .half), (918, .half), (917, .half), (916, .half),
    (915, .half), (914, .half), (929, .half), (928, .half), (927, .half), (926, .half),
    (925, .half), (924, .half), (923, .half), (922, .half), (937, .half), (936, .half),
    (935, .half), (934, .half), (933, .half), (932, .half), (931, .half), (930, .half),
    (945, .half), (944, .half), (943, .half), (942, .half), (941, .half), (940, .half),
    (939, .half), (938, .half), (953, .half), (952, .half), (951, .half), (950, .half),
    (949, .half), (948, .half), (947, .half), (946, .half), (961, .half), (960, .half),
    (959, .half), (958, .half), (957, .half), (956, .half), (955, .half), (954, .half),
    (969, .half), (968, .half), (967, .half), (966, .half), (965, .half), (964, .half),
    (963, .half), (962, .half), (977, .half), (976, .half), (975, .half), (974, .half),
    (973, .half), (972, .half), (971, .half), (970, .half), (985, .half), (984, .half),
    (983, .half), (982, .half), (981, .half), (980, .half), (979, .half), (978, .half),
    (993, .half), (992, .half), (991, .half), (990, .half), (989, .half), (988, .half),
    (987, .half), (986, .half), (1001, .half), (1000, .half), (999, .half), (998, .half),
    (997, .half), (996, .half), (995, .half), (994, .half), (1009, .half), (1008, .half),
    (1007, .half), (1006, .half), (1005, .half), (1004, .half), (1003, .half), (1002, .half),
    (1017, .half), (1016, .half), (1015, .half), (1014, .half), (1013, .half), (1012, .half),
    (1011, .half), (1010, .half), (1025, .half), (1024, .half), (1023, .half), (1022, .half),
    (1021, .half), (1020, .half), (1019, .half), (1018, .half), (1033, .half), (1032, .half),
    (1031, .half), (1030, .half), (1029, .half), (1028, .half), (1027, .half), (1026, .half),
    (1041, .half), (1040, .half), (1039, .half), (1038, .half), (1037, .half), (1036, .half),
    (1035, .half), (1034, .half)])]

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps


/-- The class steps of the softmax table. -/
@[expose] noncomputable def ktS (pc : Nat) : Option Kind :=
  (((ktB.lookup (pc / 64)).getD []).lookup pc).map (KS.toKind pc)

theorem ktB_ok : ktB.all (fun b => b.2.all fun e => e.2.ok e.1) = true := by decide +kernel

theorem ktS_sound {p : Params} {L : Launch} {g : Nat} {m : Mem0} (hp : Pre p L m) :
    ∀ pc k, ktS pc = some k → XStepOk p L g pc k.len k.nE k.nX k.oE k.oX k.W := by
  intro pc k hk
  unfold ktS at hk
  cases hb : ktB.lookup (pc / 64) with
  | none => simp [hb] at hk
  | some bs =>
    rw [hb] at hk
    have hbs := List.all_eq_true.mp ktB_ok _ (lookup_mem' hb)
    exact kt_sound hp hbs pc k hk

/-- The carried tags and classes of the softmax sites. -/
@[expose] def qtS (pc : Nat) : List (Nat × VTag) := (qL.lookup pc).getD []
@[expose] def xtS (pc : Nat) : List (Nat × XC) := (xL.lookup pc).getD []

/-- The tags and classes the event of site `s` gives, and the registers it provides. -/
@[expose] def evTS (s : Nat) : List (Nat × VTag) := (evL.lookup s).getD []
@[expose] def evXS (s : Nat) : List (Nat × XC) := (evXL.lookup s).getD []
@[expose] def provS (s : Nat) : List Nat := (provL.lookup s).getD []
@[expose] def atdES (s : Nat) : List (Nat × VTag) := (atdEL.lookup s).getD []
@[expose] def atdXS (s : Nat) : List (Nat × XC) := (atdXL.lookup s).getD []

/-- **The input of the crossing after site `s`'s event.** -/
@[expose] def inS (s : Nat) : SX :=
  (evTS s ++ atdES s ++ (qtS s).filter fun x => !(provS s).contains x.1,
   evXS s ++ atdXS s ++ (xtS s).filter fun x => !(provS s).contains x.1)

/-- The state after a checked stretch of the softmax code. -/
@[expose] noncomputable def runS (lo hi : Nat) (st : SX) : SX :=
  (chkToD ktS (dpOf dtS) hi (hi - lo) lo st).getD ([], [])

/-- The landing of the softmax lanes. -/
abbrev LandS (p : Params) (L : Launch) (g : Nat) : TState → Prop := LandX p L g qtS xtS

/-- The strict landing after the tile-count shuffle, when both divisions are defined. -/
@[expose] def TileCountLand (p : Params) (L : Launch) (g : Nat) : Prop :=
  ∀ {cd : Softmax.Control.D} {t : TState}, cd.site = .tiles false →
    t.pc = 3231 → t.fault = none → t.sub = 0 → t.acc = [] →
    Softmax.Control.StartRegs p L g t → Softmax.Control.SiteRegs p L g cd t →
    ∀ {x : BitVec 64},
    Arith32.divOk (Softmax.coords p L g { cd.v.sc with nt := x }).n1
      (Softmax.coords p L g { cd.v.sc with nt := x }).d1 = true →
    Arith32.divOk (Softmax.coords p L g { cd.v.sc with nt := x }).n2
      (Softmax.coords p L g { cd.v.sc with nt := x }).d2 = true →
    LandS p L g (PTX.next (setReg t 2730 (.bits 32 x)))

theorem LandS.run {p : Params} {L : Launch} {g : Nat} {m : Mem0} (hp : Pre p L m) {lo hi : Nat}
    {st : SX} (h : (chkToD ktS (dpOf dtS) hi (hi - lo) lo st).isSome = true) {u : TState}
    (hpc : u.pc = lo) (hf : u.fault = none) (hsub : u.sub = 0) (hac : u.acc = [])
    (ht : EnvTyped st.1 u) (hX : XTyped p st.2 u)
    (k : ∀ t1, t1.pc = hi → t1.fault = none → t1.sub = 0 → t1.acc = [] →
      EnvTyped (runS lo hi st).1 t1 → XTyped p (runS lo hi st).2 t1 → LandS p L g t1) :
    LandS p L g u := by
  obtain ⟨st', hst⟩ := Option.isSome_iff_exists.mp h
  have ho : runS lo hi st = st' := by simp [runS, hst]
  rw [ho] at k
  obtain ⟨u', hr, h1, h2, h3, h4, h5, h6⟩ :=
    chkToD_sound (ktS_sound (L := L) (g := g) hp) _ lo hst u hpc hf hsub hac ht hX
  exact LandX.of_rtg hr (k u' h1 h2 h3 h4 h5 h6)

/-- A checked stretch whose end state entails `st'`. -/
@[expose] noncomputable def chkA (lo hi : Nat) (st st' : SX) : Bool :=
  match chkToD ktS (dpOf dtS) hi (hi - lo) lo st with
  | some o => envEntails o.1 st'.1 && xEntails o.2 st'.2
  | none => false

theorem LandS.runA {p : Params} {L : Launch} {g : Nat} {m : Mem0} (hp : Pre p L m)
    {lo hi : Nat} {st : SX} (st' : SX) (h : chkA lo hi st st' = true) {u : TState}
    (hpc : u.pc = lo) (hf : u.fault = none) (hsub : u.sub = 0) (hac : u.acc = [])
    (ht : EnvTyped st.1 u) (hX : XTyped p st.2 u)
    (k : ∀ t1, t1.pc = hi → t1.fault = none → t1.sub = 0 → t1.acc = [] →
      EnvTyped st'.1 t1 → XTyped p st'.2 t1 → LandS p L g t1) :
    LandS p L g u := by
  unfold chkA at h
  split at h
  · rename_i o hst
    simp only [Bool.and_eq_true] at h
    obtain ⟨u', hr, h1, h2, h3, h4, h5, h6⟩ :=
      chkToD_sound (ktS_sound (L := L) (g := g) hp) _ lo hst u hpc hf hsub hac ht hX
    exact LandX.of_rtg hr (k u' h1 h2 h3 h4 (envEntails_sound h.1 h5) (xEntails_sound h.2 h6))
  · cases h


end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== SLchk =====
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The local run of a state ends at a stopping state. -/
@[expose] def Term (L : Launch) (g : Nat) (u : TState) : Prop :=
  ∃ T, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u T ∧
    Stops kernel Assumptions.all L g T

theorem Term.of_rtg {u w : TState} (hT : Term L g u)
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u w) : Term L g w := by
  obtain ⟨T, hr, hs⟩ := hT
  rcases rtg_tau_total h hr with h' | h'
  · exact ⟨T, h', hs⟩
  · rcases Relation.ReflTransGen.cases_head h' with rfl | ⟨d, hd, -⟩
    · exact ⟨_, .refl, hs⟩
    · exact absurd hd (not_tau_of_stops hs)

theorem acc_of_term {u : TState} (hT : Term L g u) :
    _root_.Acc (fun a b => Tau kernel Assumptions.all L g b a) u := by
  obtain ⟨T, hr, hs⟩ := hT
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_, fun a ha => absurd ha (not_tau_of_stops hs)⟩
  | head h1 _ ih => exact ⟨_, fun a ha => by rw [tau_det ha h1]; exact ih⟩

/-- **A local loop lands** once its body lands or comes back to the invariant strictly later,
on a state whose local run stops. -/
theorem landS_loop {I : TState → Prop}
    (hb : ∀ w, I w → (∀ w', Relation.TransGen (Tau kernel Assumptions.all L g) w w' → I w' →
      LandS p L g w') → LandS p L g w) :
    ∀ w, I w → Term L g w → LandS p L g w := by
  intro w hI hT
  have ha := (acc_of_term hT).transGen
  induction ha with
  | intro w _ ih =>
    refine hb w hI fun w' hr hI' => ih w' ?_ hI' (hT.of_rtg hr.to_reflTransGen)
    exact Relation.transGen_swap.mpr hr

/-- `LandS.runA` with the run to the continuation's state. -/
theorem LandS.runAR (hp : Pre p L m) {lo hi : Nat} {st : SX} (st' : SX)
    (h : chkA lo hi st st' = true) {u : TState}
    (hpc : u.pc = lo) (hf : u.fault = none) (hsub : u.sub = 0) (hac : u.acc = [])
    (ht : EnvTyped st.1 u) (hX : XTyped p st.2 u)
    (k : ∀ t1, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t1 → t1.pc = hi →
      t1.fault = none → t1.sub = 0 → t1.acc = [] →
      EnvTyped st'.1 t1 → XTyped p st'.2 t1 → LandS p L g t1) :
    LandS p L g u := by
  unfold chkA at h
  split at h
  · rename_i o hst
    simp only [Bool.and_eq_true] at h
    obtain ⟨u', hr, h1, h2, h3, h4, h5, h6⟩ :=
      chkToD_sound (ktS_sound (L := L) (g := g) hp) _ lo hst u hpc hf hsub hac ht hX
    exact LandX.of_rtg hr
      (k u' hr h1 h2 h3 h4 (envEntails_sound h.1 h5) (xEntails_sound h.2 h6))
  · cases h

/-- `LandX.gbra` with the step to the continuations' states. -/
theorem LandX.gbraR {pc pr tgt : Nat} {neg uni : Bool}
    (hb : braOk pc tgt uni (some (pr, neg)) = true) {env : List (Nat × VTag)}
    (hpr : env.lookup pr = some .pred) {u : TState} (hpc : u.pc = pc) (hf : u.fault = none)
    (ht : EnvTyped env u) (hsub : u.sub = 0) (hac : u.acc = [])
    (k1 : ∀ t1 : TState, Tau kernel Assumptions.all L g u t1 → t1.pc = tgt →
      t1.fault = none → t1.regs = u.regs → t1.sub = 0 → t1.acc = [] → LandS p L g t1)
    (k2 : ∀ t1 : TState, Tau kernel Assumptions.all L g u t1 → t1.pc = pc + 1 →
      t1.fault = none → t1.regs = u.regs → t1.sub = 0 → t1.acc = [] → LandS p L g t1) :
    LandS p L g u := by
  obtain ⟨hc, hsw⟩ := braOk_code hb
  have hk := sAtS_kernel hc
  obtain ⟨v, hv, b0, rfl⟩ := ht pr .pred hpr
  subst hpc
  have hg : guardHolds u (some (pr, neg)) = .ok (b0 != neg) := by
    cases b0 <;> cases neg <;> simp [guardHolds, readReg, hv, bind, Except.bind, pure,
      Except.pure]
  cases hb : (b0 != neg) with
  | false =>
    rw [hb] at hg
    have hT : Tau kernel Assumptions.all L g u (skip u) := by
      simp [Tau, out, hf, hk, hg]
    exact LandX.of_rtg (.single hT) (k2 _ hT rfl hf rfl rfl rfl)
  | true =>
    rw [hb] at hg
    have hT : Tau kernel Assumptions.all L g u { u with pc := tgt } := by
      simp only [Tau, out, hf, hk, hg]
      simp [execA_core hsw (op := .bra tgt uni) rfl, V5.Cert.execLocal_bra, Op.isLocal, pure,
        Except.pure, hf]
    exact LandX.of_rtg (.single hT) (k1 _ hT rfl hf rfl hsub hac)

/-- Four runs around a local loop. -/
theorem tg4 {a b c d e : TState}
    (h1 : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a b)
    (h2 : Tau kernel Assumptions.all L g b c)
    (h3 : Relation.ReflTransGen (Tau kernel Assumptions.all L g) c d)
    (h4 : Tau kernel Assumptions.all L g d e) :
    Relation.TransGen (Tau kernel Assumptions.all L g) a e :=
  Relation.TransGen.tail' ((h1.tail h2).trans h3) h4

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

-- ===== SQ =====
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.V5 PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch}

/-- The carried invariant of the softmax lanes. -/
@[expose] def QS (p : Params) (_g : Nat) (t : TState) : Prop :=
  EnvTyped (qtS t.pc) t ∧ XTyped p (xtS t.pc) t

theorem qtS_startup : ∀ s : Startup.Site, qtS s.pc = [] ∧ xtS s.pc = [] := by
  intro s
  cases s with
  | sh j => revert j; decide +kernel
  | elect j => revert j; decide +kernel
  | init n => revert n; decide +kernel
  | fence => decide +kernel
  | bar => decide +kernel
  | enter r => cases r <;> decide +kernel

/-- The carried invariant holds at every startup state (no tags are carried there). -/
theorem startQS : LocalUb.NoUb.StartQ p L (QS p) := by
  intro g _ s t ha
  unfold QS
  rw [ha.1, (qtS_startup _).1, (qtS_startup _).2]
  exact ⟨fun r tg h => (by simp at h), fun r c h => (by simp at h)⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The landing obligation of a softmax data step with a carried invariant.** -/
@[expose] def SoftLandQ (p : Params) (L : Launch) (g : Nat) (Q : TState → Prop)
    (d : (Softmax.Data.code p L g).D) (e : Event) : Prop :=
  ∀ {t u : TState} (ins : Instr), (Softmax.Data.code p L g).AtD d t →
    (Softmax.Data.code p L g).inv d →
    kernel.code[(Softmax.Data.code p L g).pc d]? = some ins → Q t →
    Fires ((Softmax.Data.code p L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e
      (some u) →
    ∃ t' ins', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ t'.fault = none ∧
      kernel.code[t'.pc]? = some ins' ∧ ins'.op.isLocal = false ∧
      guardHolds t' ins'.guard = .ok true ∧ Q t'

/-- **The control-level site obligation**: no undefined behaviour at a concrete control state
satisfying the invariant. -/
@[expose] def SoftSiteC (p : Params) (L : Launch) (g : Nat) (Q : TState → Prop) : Prop :=
  ∀ (c : (Softmax.Control.code p L g).D) t', (Softmax.Control.code p L g).AtD c t' →
    (Softmax.Control.code p L g).inv c → Q t' →
    ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f)
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
open PTX PTX.Assumption PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Cert PTX.Kernels.TmlFa4Fwd.Proof.SoftOps

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **The landing of the crossing after site `s`'s event**, from its input facts `inS s`. -/
@[expose] def LandAfter (p : Params) (L : Launch) (g s : Nat) : Prop :=
  ∀ {u : TState}, u.pc = s + 1 → u.fault = none → u.sub = 0 → u.acc = [] →
    EnvTyped (inS s).1 u → XTyped p (inS s).2 u → Term L g u → LandS p L g u
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftStrict
