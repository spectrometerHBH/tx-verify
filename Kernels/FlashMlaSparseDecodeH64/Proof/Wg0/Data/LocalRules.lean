-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Events
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.ScalarRules

section

-- domain: consistent
public section

/-! # Peer-score pack rules

At the peer exchange, the shared-bits assumption tracks the ideal score payload through
the widening conversion, shift, and merge. On other values the local readings use Core's
results. The final pack uses the ordinary local move rule. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section
variable {L : Launch} {g : Nat}

theorem w0SegFree (pc : Nat) : V5.Core.SegFreePc Assumptions.all pc :=
  noSegments.segFreePc

/-- `cvt.u64.u32 d, a`. -/
@[expose]
def extC (d a : Nat) : CvtInstr :=
  { dst := .int .u 64, src := .int .u 32, d := d, srcs := [.reg a] }

@[expose]
def extOp (d : Nat) (s : List Nat) : Op := .cvt (extC d (s.getD 0 0))

/-- Core's `cvt.u64.u32` of a register holding `v` (THREAD-CVT): a non-generic 32-bit pointer
widens, any other value's low 32 bits are zero-extended. -/
@[expose]
def coreExt (v : Value) : Exec Value :=
  match v with
  | .ptr w generic sp off =>
    if w = 32 ∧ generic = false then .ok (.ptr 64 generic sp off) else .error .noRule
  | .policy => .error .noRule
  | .bits _ x => .ok (.bits 64 (truncBits 64 (truncBits 32 x)))
  | v => match v.bitPattern with
    | some n => .ok (.bits 64 (truncBits 64 (truncBits 32 (BitVec.ofNat 64 n))))
    | none => .error .typeMismatch

/-- `scoreHalf` as a Boolean the kernel evaluates (the assumption's own decision procedure is
built with a private splitter that importing modules cannot reduce). -/
@[expose]
def halfB : Value → Bool
  | .float .f32 _ => true
  | .bits 32 b => decide (b.toNat < 2 ^ 32)
  | _ => false

theorem halfB_iff (v : Value) : halfB v = true ↔ Assumptions.scoreHalf v := by
  unfold halfB Assumptions.scoreHalf
  split <;> split <;> simp_all

/-- What the peer pack's widening writes: a score half paired with the zero word, else Core's. -/
@[expose]
def extE : List Value → Exec Value
  | [v] => if halfB v then .ok (.pair v Assumptions.peerPackZero) else coreExt v
  | _ => .error .noRule

theorem execLocal_ext {t : TState} {d a : Nat} {v : Value} (h : t.regs a = some v) :
    execLocal L g t (.cvt (extC d a)) = (coreExt v).map fun w => PTX.next (setReg t d w) := by
  have hr : (Op.cvt (extC d a)).rule = some .threadCvt := by
    simp [Op.rule, CvtInstr.rule, CvtInstr.exact, extC]
  simp only [execLocal, hr]
  cases v <;>
    simp [execCvt, extC, readValue, readReg, readBits, h, coreExt, bind, Except.bind, pure,
      Except.pure, Except.map, throw, throwThe, MonadExceptOf.throw]
  all_goals first
    | (split_ifs <;> simp_all)
    | (split <;> rename_i hx <;> split at hx <;> simp_all)

/-- Every assumption other than `sharedBits` declines a conversion of the pack. -/
theorem execLocalA_peer {t : TState} {d a : Nat} (hs : 394 ≤ t.pc) (he : t.pc < 474) :
    execLocalA Assumptions.all L g t (.cvt (extC d a)) =
      (Assumptions.peerPackRule t (.cvt (extC d a))).getD (execLocal L g t (.cvt (extC d a))) := by
  have hpa : t.pc ∉ paramAdds := by simp [paramAdds]; omega
  have hpf : t.pc ∉ prefetchTensorMapSites := by simp [prefetchTensorMapSites]; omega
  have hsb : Assumptions.sharedBitsSites.contains t.pc = false := by
    simp [Assumptions.sharedBitsSites]; omega
  have hd : Assumptions.deadPackWords t.pc = none :=
    Assumptions.deadPackWords.eq_3 _ (by omega) (by omega)
  rw [execLocalA_noSegment (fun a ha => noSegments a ha L g t), execLocalRule]
  simp only [Assumptions.all, List.findSome?_cons, List.findSome?_nil]
  have hpar : Assumptions.paramPointers.localRule L g t (.cvt (extC d a)) = none := by
    simp [Assumptions.paramPointers, hpa, hpf]
  have hsh : Assumptions.sharedBits.localRule L g t (.cvt (extC d a)) =
      Assumptions.peerPackRule t (.cvt (extC d a)) := by
    simp only [Assumptions.sharedBits, hsb, Bool.false_eq_true, ↓reduceIte,
      Assumptions.deadPackRule_of_none hd, Option.orElse]
  rw [show Assumptions.idealArith.localRule L g t (.cvt (extC d a)) = none from rfl,
    show Assumptions.approx.localRule L g t (.cvt (extC d a)) = none from rfl,
    show Assumptions.mulBf16x2.localRule L g t (.cvt (extC d a)) = none from rfl,
    show Assumptions.cvtBf16x2.localRule L g t (.cvt (extC d a)) = none from rfl,
    show Assumptions.cvtUe8m0.localRule L g t (.cvt (extC d a)) = none from rfl,
    show Assumptions.lg2Exact.localRule L g t (.cvt (extC d a)) = none from rfl,
    show Assumptions.ncReadOnly.localRule L g t (.cvt (extC d a)) = none from rfl, hpar,
    show Assumptions.storeDrain.localRule L g t (.cvt (extC d a)) = none from rfl, hsh,
    show Assumptions.commitOrder.localRule L g t (.cvt (extC d a)) = none from rfl]
  cases Assumptions.peerPackRule t (.cvt (extC d a)) <;> rfl

/-- **The pack's widening** at a pc whose peer step is `extend d a`. -/
theorem rule_ext {d a : Nat} (pc : Nat) (hp : Assumptions.peerPack pc = some (.extend d a)) :
    ∀ s : TState, s.pc = pc →
      (WindowStep.fn (extOp d [a]) d [a] extE).Rule Assumptions.all L g s := by
  intro t ht W hW
  have h := hW a (by simp)
  have hr : 394 ≤ pc ∧ pc < 474 := by
    unfold Assumptions.peerPack at hp; split_ifs at hp with hc
    · exact hc
  rw [show extOp d [a] = .cvt (extC d a) from rfl, execLocalA_peer (ht ▸ hr.1) (ht ▸ hr.2),
    execLocal_ext h]
  have hpk : Assumptions.peerPackRule t (.cvt (extC d a)) =
      ((Assumptions.PeerPack.extend d a).run t).map Except.ok := by
    simp [Assumptions.peerPackRule, extC, ht, hp]
  have hrun : (Assumptions.PeerPack.extend d a).run t =
      if Assumptions.scoreHalf (W a) then
        some (PTX.next (setReg t d (.pair (W a) Assumptions.peerPackZero))) else none := by
    show (t.regs a).bind _ = _
    rw [h, Option.bind_some]
  rw [hpk, hrun, show List.map W [a] = [W a] from rfl]
  by_cases hs : Assumptions.scoreHalf (W a)
  · have he : extE [W a] = .ok (.pair (W a) Assumptions.peerPackZero) := by
      simp only [extE, (halfB_iff _).mpr hs, ↓reduceIte]
    simp only [hs, ↓reduceIte, he]
    rfl
  · have hb : halfB (W a) = false := by
      cases hh : halfB (W a)
      · rfl
      · exact absurd ((halfB_iff _).mp hh) hs
    have he : extE [W a] = coreExt (W a) := by simp only [extE, hb, Bool.false_eq_true, ↓reduceIte]
    simp only [hs, ↓reduceIte, he]
    rfl

/-- At a pc of the pack, the rules other than `sharedBits` decline an instruction they do not
read, and `sharedBits` is the pack's rule. -/
theorem execLocalA_peerOp {t : TState} {op : Op} (hs : 394 ≤ t.pc) (he : t.pc < 477)
    (hn : ∀ a ∈ [Assumptions.idealArith, Assumptions.approx, Assumptions.mulBf16x2,
      Assumptions.cvtBf16x2, Assumptions.cvtUe8m0, Assumptions.lg2Exact, Assumptions.ncReadOnly,
      Assumptions.storeDrain, Assumptions.commitOrder], a.localRule L g t op = none) :
    execLocalA Assumptions.all L g t op =
      (Assumptions.peerPackRule t op).getD (execLocal L g t op) := by
  have hpa : t.pc ∉ paramAdds := by simp [paramAdds]; omega
  have hpf : t.pc ∉ prefetchTensorMapSites := by simp [prefetchTensorMapSites]; omega
  have hsb : Assumptions.sharedBitsSites.contains t.pc = false := by
    simp [Assumptions.sharedBitsSites]; omega
  have hd : Assumptions.deadPackWords t.pc = none :=
    Assumptions.deadPackWords.eq_3 _ (by omega) (by omega)
  rw [execLocalA_noSegment (fun a ha => noSegments a ha L g t), execLocalRule]
  simp only [Assumptions.all, List.findSome?_cons, List.findSome?_nil]
  have hpar : Assumptions.paramPointers.localRule L g t op = none := by
    simp [Assumptions.paramPointers, hpa, hpf]
  have hsh : Assumptions.sharedBits.localRule L g t op = Assumptions.peerPackRule t op := by
    simp only [Assumptions.sharedBits, hsb, Bool.false_eq_true, ↓reduceIte,
      Assumptions.deadPackRule_of_none hd, Option.orElse]
  rw [hn _ (by simp), hn _ (by simp), hn _ (by simp), hn _ (by simp), hn _ (by simp),
    hn _ (by simp), hn _ (by simp), hpar, hn _ (by simp), hsh, hn _ (by simp)]
  cases Assumptions.peerPackRule t op <;> rfl

theorem peer_pc {s : Assumptions.PeerPack} {pc : Nat} (hp : Assumptions.peerPack pc = some s) :
    394 ≤ pc ∧ pc < 474 := by
  unfold Assumptions.peerPack at hp; split_ifs at hp with hc
  · exact hc

/-- `noRuleMove`: no assumption reads a move at a pc of the stretch. -/
theorem noRuleMove {op : Op} (pc : Nat)
    (hk : (match op with | .move _ => true | _ => false) = true := by exact rfl)
    (hp : 394 ≤ pc ∧ pc < 477 := by decide) : NoLocalRule Assumptions.all L g pc op := by
  cases op <;> simp at hk
  intro s hs a ha
  have hpa : s.pc ∉ paramAdds := by simp [paramAdds]; omega
  have hpf : s.pc ∉ prefetchTensorMapSites := by simp [prefetchTensorMapSites]; omega
  have hsb : Assumptions.sharedBitsSites.contains s.pc = false := by
    simp [Assumptions.sharedBitsSites]; omega
  have hd : Assumptions.deadPackWords s.pc = none :=
    Assumptions.deadPackWords.eq_3 _ (by omega) (by omega)
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (simp [Assumptions.paramPointers, hpa, hpf]; done)
    | simp only [Assumptions.sharedBits, hsb, Bool.false_eq_true, ↓reduceIte,
        Assumptions.deadPackRule_of_none hd, Option.orElse, Assumptions.peerPackRule_move]

theorem rule_pack {d a b : Nat} (pc : Nat) (hp : 394 ≤ pc ∧ pc < 477 := by decide) :
    ∀ s : TState, s.pc = pc → (WindowStep.base (.pack d a b)).Rule Assumptions.all L g s :=
  fun s hs => noRuleMove pc rfl hp s hs

/-! ### The shifts -/

/-- `shl.b64 d, a, 32`. -/
@[expose]
def upOp (d : Nat) (s : List Nat) : Op :=
  .int ⟨.shl, .int .b 64, false, [some d], [.reg (s.getD 0 0), .imm 32]⟩

/-- What the pack's shift writes: a score half paired with the zero word moves to the high half;
otherwise Core's value. -/
@[expose]
def upperE (d : Nat) (s : List Nat) : List Value → Exec Value
  | [.pair x z] => if z = Assumptions.peerPackZero ∧ halfB x = true then
      .ok (.pair Assumptions.peerPackZero x) else coreF (upOp d s) s [.pair x z]
  | vs => coreF (upOp d s) s vs

theorem rule_upper {d a : Nat} (pc : Nat) (hp : Assumptions.peerPack pc = some (.upper d a)) :
    ∀ s : TState, s.pc = pc →
      (WindowStep.fn (upOp d [a]) d [a] (upperE d [a])).Rule Assumptions.all L g s := by
  intro t ht W hW
  have h := hW a (by simp)
  have hr := peer_pc hp
  have hc : execLocal L g t (upOp d [a]) =
      (coreF (upOp d [a]) [a] [W a]).map (fun v => PTX.next (setReg t d v)) := by
    have hW' (r : Nat) (he : Opnd.reg a = .reg r) : t.regs r = some (W r) := by
      cases Opnd.reg.inj he
      exact h
    change execInt L g t ⟨.shl, .int .b 64, false, [some d], [.reg a, .imm 32]⟩ = _
    simp only [upOp, execInt, coreF, coreW, DType.width, List.getD_cons_zero,
      readBits_oBits rfl hW']
    have hv : lk [a] [W a] a = W a := lk_map (by simp)
    have hbits : oBits (lk [a] [W a]) 64 (.reg a) = oBits W 64 (.reg a) := by
      simp only [oBits, hv]
    rw [hbits]
    cases oBits W 64 (.reg a) <;> rfl
  rw [execLocalA_peerOp (ht ▸ hr.1) (by omega) (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), hc]
  have hpk : Assumptions.peerPackRule t (upOp d [a]) =
      ((Assumptions.PeerPack.upper d a).run t).map Except.ok := by
    simp [Assumptions.peerPackRule, upOp, ht, hp]
  rw [hpk, show List.map W [a] = [W a] from rfl]
  simp only [Assumptions.PeerPack.run, h, Option.bind_eq_bind, Option.bind_some]
  cases hv : W a
  case pair x z => ?_
  all_goals try rfl
  by_cases hz : z = Assumptions.peerPackZero ∧ Assumptions.scoreHalf x
  · have hb : z = Assumptions.peerPackZero ∧ halfB x = true := ⟨hz.1, (halfB_iff x).mpr hz.2⟩
    simp only [hz, hb, and_self, ↓reduceIte, upperE]
    rfl
  · have hb : ¬ (z = Assumptions.peerPackZero ∧ halfB x = true) :=
      fun h' => hz ⟨h'.1, (halfB_iff x).mp h'.2⟩
    simp only [hz, hb, ↓reduceIte, upperE]
    rfl

/-! ### The merges -/

/-- `or.b64 d, x, y`. -/
@[expose]
def mgOp (d : Nat) (s : List Nat) : Op :=
  .int ⟨.or, .int .b 64, false, [some d], [.reg (s.getD 0 0), .reg (s.getD 1 0)]⟩

/-- The pack's step of a merge with sources `s`: the high pair first when its register is the
smaller. -/
@[expose]
def mergeStep (d : Nat) (s : List Nat) : Assumptions.PeerPack :=
  if s.getD 0 0 < s.getD 1 0 then .merge d (s.getD 1 0) (s.getD 0 0) true
  else .merge d (s.getD 0 0) (s.getD 1 0) false

/-- The merged pair of a low pair `l` and a high pair `h`, if both carry a score half beside the
zero word. -/
@[expose]
def mergeOf (l h : Value) : Option Value :=
  match l, h with
  | .pair lo zl, .pair zh hi =>
    if zl = Assumptions.peerPackZero ∧ zh = Assumptions.peerPackZero ∧ halfB lo = true ∧
        halfB hi = true then some (.pair lo hi) else none
  | _, _ => none

/-- What the pack's merge writes: the merged pair, else Core's value. -/
@[expose]
def mergeE (d : Nat) (s : List Nat) : List Value → Exec Value
  | [va, vb] =>
    let r := if s.getD 0 0 < s.getD 1 0 then mergeOf vb va else mergeOf va vb
    match r with
    | some v => .ok v
    | none => coreF (mgOp d s) s [va, vb]
  | vs => coreF (mgOp d s) s vs

theorem run_merge {t : TState} {d low high : Nat} {hf : Bool} {vl vh : Value}
    (h1 : t.regs low = some vl) (h2 : t.regs high = some vh) :
    (Assumptions.PeerPack.merge d low high hf).run t =
      (mergeOf vl vh).map fun v => PTX.next (setReg t d v) := by
  simp only [Assumptions.PeerPack.run, h1, h2, Option.bind_eq_bind, Option.bind_some]
  cases vl
  case pair lo zl =>
    cases vh
    case pair zh hi =>
      simp only [mergeOf]
      by_cases hz : zl = Assumptions.peerPackZero ∧ zh = Assumptions.peerPackZero ∧
          Assumptions.scoreHalf lo ∧ Assumptions.scoreHalf hi
      · obtain ⟨hzl, hzh, hlo, hhi⟩ := hz
        have hb : zl = Assumptions.peerPackZero ∧ zh = Assumptions.peerPackZero ∧
            halfB lo = true ∧ halfB hi = true :=
          ⟨hzl, hzh, (halfB_iff lo).mpr hlo, (halfB_iff hi).mpr hhi⟩
        have hz : zl = Assumptions.peerPackZero ∧ zh = Assumptions.peerPackZero ∧
            Assumptions.scoreHalf lo ∧ Assumptions.scoreHalf hi := ⟨hzl, hzh, hlo, hhi⟩
        simp only [hz, hb, and_self, ↓reduceIte, Option.map_some]
      · have hb : ¬ (zl = Assumptions.peerPackZero ∧ zh = Assumptions.peerPackZero ∧
            halfB lo = true ∧ halfB hi = true) := fun ⟨h1, h2, h3, h4⟩ =>
          hz ⟨h1, h2, (halfB_iff lo).mp h3, (halfB_iff hi).mp h4⟩
        simp only [hz, hb, ↓reduceIte, Option.map_none]
    all_goals rfl
  all_goals rfl

theorem rule_merge {d a b : Nat} (pc : Nat)
    (hp : Assumptions.peerPack pc = some (mergeStep d [a, b])) :
    ∀ s : TState, s.pc = pc →
      (WindowStep.fn (mgOp d [a, b]) d [a, b] (mergeE d [a, b])).Rule Assumptions.all L g s := by
  intro t ht W hW
  have ha := hW a (by simp)
  have hb := hW b (by simp)
  have hr := peer_pc hp
  have hc : execLocal L g t (mgOp d [a, b]) =
      (coreF (mgOp d [a, b]) [a, b] [W a, W b]).map
        (fun v => PTX.next (setReg t d v)) := by
    have hW' {x : Nat} (hx : x ∈ [a, b]) (r : Nat) (he : Opnd.reg x = .reg r) :
        t.regs r = some (W r) := by
      cases Opnd.reg.inj he
      exact hW x hx
    change execInt L g t ⟨.or, .int .b 64, false, [some d], [.reg a, .reg b]⟩ = _
    simp only [mgOp, execInt, coreF, coreW, logicW, DType.width,
      List.getD_cons_zero, List.getD_cons_succ, Nat.reduceEqDiff, ↓reduceIte]
    have hbits {x : Nat} (hx : x ∈ [a, b]) :
        oBits (lk [a, b] [W a, W b]) 64 (.reg x) = oBits W 64 (.reg x) := by
      have hv : lk [a, b] [W a, W b] x = W x := lk_map hx
      simp only [oBits, hv]
    rw [readBits_oBits rfl (hW' (x := a) (by simp)),
      readBits_oBits rfl (hW' (x := b) (by simp)),
      hbits (x := a) (by simp), hbits (x := b) (by simp)]
    cases oBits W 64 (.reg a) <;> cases oBits W 64 (.reg b) <;> rfl
  rw [execLocalA_peerOp (ht ▸ hr.1) (by omega) (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), hc,
    show List.map W [a, b] = [W a, W b] from rfl]
  by_cases hab : a < b
  · have hs : mergeStep d [a, b] = .merge d b a true := by simp [mergeStep, hab]
    have hpk : Assumptions.peerPackRule t (mgOp d [a, b]) =
        ((Assumptions.PeerPack.merge d b a true).run t).map Except.ok := by
      simp [Assumptions.peerPackRule, mgOp, ht, hp, hs]
    rw [hpk, run_merge hb ha]
    simp only [mergeE, List.getD_cons_zero, List.getD_cons_succ, hab, ↓reduceIte]
    cases mergeOf (W b) (W a) <;> rfl
  · have hs : mergeStep d [a, b] = .merge d a b false := by simp [mergeStep, hab]
    have hpk : Assumptions.peerPackRule t (mgOp d [a, b]) =
        ((Assumptions.PeerPack.merge d a b false).run t).map Except.ok := by
      simp [Assumptions.peerPackRule, mgOp, ht, hp, hs]
    rw [hpk, run_merge ha hb]
    simp only [mergeE, List.getD_cons_zero, List.getD_cons_succ, hab, ↓reduceIte]
    cases mergeOf (W a) (W b) <;> rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's numeric readings for generated runs (softmax loop and epilogue)

The lemmas `Tools/out_gen.py` names in the run declarations of the online softmax
(`Gen/Out/wg0_*.json`), at a pc of the runs (`w0Pc`: pc 157, the sink word's scaling, pcs 253
to 393 and from 474 on, outside the dead pack at 712 and the parameter addition at 1197). There
the assumption list is its numeric head (`execLocalA_w0`): `idealArith` reads the floating forms
of the runs exactly (`w0Ideal` gives the ideal reading and its fallback for every form), `approx`
reads `ex2.approx` and
`div.approx` as the exact `2 ^ x` and `x / y` on finite operands (`w0Approx`), and two kernel
readings are items of their own:

* `lg2.approx.ftz.f32 d, a` (`lg2E`, `rule_lg2`). Core's semantics (THREAD-FLOAT-APPROX) gives
  only the table of special values: `lg2(+0) = lg2(-0) = -inf`, `lg2(+inf) = +inf`, a negative
  operand or NaN gives NaN, a finite positive operand has no exact value (the table's `none` arm
  makes the Core rule fail). The kernel's `lg2Exact` gives a positive finite operand the exact
  `Real.log x / Real.log 2` and leaves every other operand to Core. `Spec.Post` speaks of the
  LSE only through `lse P e q h = lseLog2Factor * (Real.log (rowSum P e q h) / Real.log 2)` for a
  row with `rowSum ≠ 0`, and of the `+inf` bytes otherwise: at pc 1162 the operand is the
  combined row sum `l + l'` in units of `2 ^ m` (positive exactly when `rowSum ≠ 0` under the
  exact readings), so the exact branch is the one `Post` needs, and the zero row takes Core's
  `-inf`, which the `selp` of pc 1166 replaces by `+inf`.
* `cvt.rn.bf16x2.f32 d, a, b` (`bfE`, `rule_bf`): the kernel's `cvtBf16x2` packs two finite
  `f32` numbers as their exact values (`b`'s in the low half), else Core's conversion
  (`PTX.V5.Step.coreBf2`).

`div.approx.ftz.f32` (pc 1196, `1 / (l + l' + 2 ^ (sink - m))`): Core's table gives only special
values (`x / ±0`, infinities, NaN); the `approx` assumption gives two finite operands with a
nonzero divisor the exact `x / y` (a zero divisor faults), and Core's table otherwise. `Post`'s
`attn` divides by `rowSum + sinkWeight` for a row with `rowSum ≠ 0`, where the divisor at
pc 1196 is that sum in units of `2 ^ m`, positive and finite: the exact branch again. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section
variable {L : Launch} {g : Nat}

/-- A pc of warpgroup 0's numeric runs: the loop body outside the peer pack, and after it. -/
@[expose]
def w0Pc (pc : Nat) : Bool :=
  (decide (253 ≤ pc ∧ pc < 394) || decide (474 ≤ pc) || decide (pc = 157)) && pc != 712 &&
    !paramAdds.contains pc

/-- At a pc of the runs the pc-selected rules decline. -/
theorem w0_pcRules {t : TState} {op : Op} (hp : w0Pc t.pc = true) :
    Assumptions.paramPointers.localRule L g t op = none ∧
      Assumptions.sharedBits.localRule L g t op = none := by
  simp only [w0Pc, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hp
  obtain ⟨⟨h474, h712⟩, hpa⟩ := hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h474
  have hpa : t.pc ∉ paramAdds := by simpa [paramAdds] using hpa
  have hf : t.pc ∉ prefetchTensorMapSites := by
    simp [prefetchTensorMapSites]; omega
  have hs : t.pc ∉ Assumptions.sharedBitsSites := by simp [Assumptions.sharedBitsSites]; omega
  have hd : Assumptions.deadPackRule L g t op = none :=
    Assumptions.deadPackRule_of_none (Assumptions.deadPackWords.eq_3 _ (by omega) h712)
  have hpeer : Assumptions.peerPackRule t op = none :=
    Assumptions.peerPackRule_of_none (Assumptions.peerPack_none_of_outside (by omega))
  exact ⟨by simp [Assumptions.paramPointers, hpa, hf],
    by simp [Assumptions.sharedBits, hs, hd, hpeer]⟩

/-- **At a pc of the runs the assumption list is its numeric head.** -/
theorem execLocalA_w0 {t : TState} {op : Op} (hp : w0Pc t.pc = true) :
    execLocalA Assumptions.all L g t op =
      (Assumptions.idealArith.localRule L g t op).getD
        ((Assumptions.approx.localRule L g t op).getD
          ((Assumptions.mulBf16x2.localRule L g t op).getD
            ((Assumptions.cvtBf16x2.localRule L g t op).getD
              ((Assumptions.cvtUe8m0.localRule L g t op).getD
                ((Assumptions.lg2Exact.localRule L g t op).getD (execLocal L g t op)))))) := by
  obtain ⟨hpar, hsh⟩ := w0_pcRules (L := L) (g := g) (op := op) hp
  rw [execLocalA_noSegment (fun a ha => noSegments a ha L g t), execLocalRule]
  simp only [Assumptions.all, List.findSome?_cons, List.findSome?_nil, hpar, hsh,
    show Assumptions.ncReadOnly.localRule L g t op = none from rfl,
    show Assumptions.storeDrain.localRule L g t op = none from rfl,
    show Assumptions.commitOrder.localRule L g t op = none from rfl]
  cases Assumptions.idealArith.localRule L g t op <;>
    cases Assumptions.approx.localRule L g t op <;>
    cases Assumptions.mulBf16x2.localRule L g t op <;>
    cases Assumptions.cvtBf16x2.localRule L g t op <;>
    cases Assumptions.cvtUe8m0.localRule L g t op <;>
    cases Assumptions.lg2Exact.localRule L g t op <;> rfl

/-! ### The readings of the floating forms -/

private theorem floatFormOfApprox {op : Op} {f : ApproxForm}
    (h : ApproxForm.ofOp op = some f) : FloatForm.ofOp op = none := by
  cases op with
  | float fi =>
    simp only [ApproxForm.ofOp] at h
    split_ifs at h
    rcases hop : fi.op <;> simp [hop] at h <;> simp [FloatForm.ofOp, hop]
  | _ => simp [ApproxForm.ofOp] at h

private theorem approxFormOfFloat {op : Op} {f : FloatForm}
    (h : FloatForm.ofOp op = some f) : ApproxForm.ofOp op = none := by
  cases hA : ApproxForm.ofOp op with
  | none => rfl
  | some f' =>
    rw [floatFormOfApprox hA] at h
    cases h

/-- An instruction of a floating form has no kernel reading other than the ideal one. -/
theorem kernel_none {t : TState} {op : Op} {f : FloatForm} (ho : FloatForm.ofOp op = some f)
    (hc : f ≠ .cvtF32F16 ∧ f ≠ .cvtRnF16x2F32) :
    Assumptions.approx.localRule L g t op = none ∧
      Assumptions.mulBf16x2.localRule L g t op = none ∧
      Assumptions.cvtBf16x2.localRule L g t op = none ∧
      Assumptions.cvtUe8m0.localRule L g t op = none ∧
      Assumptions.lg2Exact.localRule L g t op = none := by
  have hA : Assumptions.approx.localRule L g t op = none := by
    refine approxExact_localRule_none fun x hx => ?_
    rw [approxFormOfFloat ho] at hx
    cases hx
  refine ⟨hA, ?_, ?_, ?_, ?_⟩
  · cases op with
    | float i =>
      simp only [Assumptions.mulBf16x2]
      split
      · exfalso
        simp_all [FloatForm.ofOp]
      · rfl
    | _ => rfl
  · cases op with
    | cvt c =>
      simp only [FloatForm.ofOp] at ho
      split_ifs at ho <;> cases ho <;> simp_all
    | _ => rfl
  · cases op with
    | cvt c =>
      simp only [FloatForm.ofOp] at ho
      split_ifs at ho <;> cases ho <;> simp_all
    | _ => rfl
  · cases op with
    | float i =>
      simp only [Assumptions.lg2Exact]
      split
      · exfalso
        simp_all [FloatForm.ofOp]
      · rfl
    | _ => rfl

/-- The floating forms of the runs that `idealArith` reads. -/
abbrev w0Forms : List FloatForm :=
  [.add .f32, .mul .f32, .subRn .f32, .fma .f32, .max .f32, .setp .f32, .setpInf .f32, .neg .f32,
    .addRnF32x2, .fmaRnF32x2, .mulF32x2]

/-- **The ideal readings at a pc of the runs.** -/
theorem w0Ideal {t : TState} {f : FloatForm} (hf : f ∈ w0Forms) (hp : w0Pc t.pc = true) :
    IdealAt Assumptions.all f L g t ∧ V5.Step.DeclineAt Assumptions.all f L g t := by
  have hs : f ∈ ([.add .f32, .mul .f32, .subRn .f32, .fma .f32, .max .f32, .setp .f32,
      .setpInf .f32, .neg .f32, .addRnF32x2, .fmaRnF32x2, .mulF32x2] : List FloatForm) := hf
  have hc : f ≠ .cvtF32F16 ∧ f ≠ .cvtRnF16x2F32 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun op ho e he => ?_, fun op ho he => ?_⟩
  · rw [execLocalA_w0 hp]
    obtain ⟨-, -, -, -, -⟩ := kernel_none (L := L) (g := g) (t := t) ho hc
    have hi : Assumptions.idealArith.localRule L g t op = some e := by
      simp only [Assumptions.idealArith, Assumption.idealReal, ho, hs, ↓reduceIte, he]
    rw [hi]
    rfl
  · rw [execLocalA_w0 hp]
    obtain ⟨ha, hm, hb, hu, hl⟩ := kernel_none (L := L) (g := g) (t := t) ho hc
    have hi : Assumptions.idealArith.localRule L g t op = none := by
      simp only [Assumptions.idealArith, Assumption.idealReal, ho, hs, ↓reduceIte, he]
    rw [hi, ha, hm, hb, hu, hl]
    rfl

/-- **The approximate readings at a pc of the runs.** -/
theorem w0Approx {t : TState} {f : ApproxForm} (hf : f = .ex2 .f32 ∨ f = .div .f32)
    (hp : w0Pc t.pc = true) :
    V5.Step.ApproxAt Assumptions.all f L g t ∧ V5.Step.ApproxDeclineAt Assumptions.all f L g t := by
  have key (op : Op) (ho : ApproxForm.ofOp op = some f) :
      execLocalA Assumptions.all L g t op = (execApproxExact t op).getD (execLocal L g t op) := by
    rw [execLocalA_w0 hp]
    have hi : Assumptions.idealArith.localRule L g t op = none :=
      idealReal_localRule_none fun f' hf' => by rw [floatFormOfApprox ho] at hf'; cases hf'
    have ha : Assumptions.approx.localRule L g t op = execApproxExact t op :=
      approxExact_localRule_of ho (by rcases hf with rfl | rfl <;> decide)
    cases op with
    | float i =>
      have hm : Assumptions.mulBf16x2.localRule L g t (.float i) = none := by
        simp only [Assumptions.mulBf16x2]
        split
        · exfalso
          rcases hf with rfl | rfl <;> simp_all [ApproxForm.ofOp]
        · rfl
      have hl : Assumptions.lg2Exact.localRule L g t (.float i) = none := by
        simp only [Assumptions.lg2Exact]
        split
        · exfalso
          rcases hf with rfl | rfl <;> simp_all [ApproxForm.ofOp]
        · rfl
      rw [hi, ha, hm, show Assumptions.cvtBf16x2.localRule L g t (.float i) = none from rfl,
        show Assumptions.cvtUe8m0.localRule L g t (.float i) = none from rfl, hl]
      cases execApproxExact t (.float i) <;> rfl
    | _ => cases ho
  exact ⟨fun op ho e he => by rw [key op ho, he]; rfl, fun op ho he => by rw [key op ho, he]; rfl⟩

/-! ### The kernel's two readings -/

/-- What `lg2.approx.ftz.f32` writes: the exact base-2 logarithm of a positive finite operand,
else Core's table value. -/
@[expose]
def lg2E : List Value → Exec Value
  | [v] => match (valFloat .f32 v).toOption with
    | some x => if 0 < x then .ok (.float .f32 (Real.log x / Real.log 2))
      else coreFloat (lg2I true) [v]
    | none => coreFloat (lg2I true) [v]
  | _ => .error .noRule

/-- `lg2.approx.ftz.f32 d, a`. -/
@[expose]
def lg2Op (d : Nat) (s : List Nat) : Op := fOp (lg2I true) d [.reg (s.getD 0 0)]

theorem rule_lg2 {d a : Nat} (pc : Nat) (hp : w0Pc pc = true) :
    ∀ t : TState, t.pc = pc →
      (WindowStep.fn (lg2Op d [a]) d [a] lg2E).Rule Assumptions.all L g t := by
  intro t ht W hW
  have h := hW a (by simp)
  rw [execLocalA_w0 (ht ▸ hp)]
  have hi : Assumptions.idealArith.localRule L g t (lg2Op d [a]) = none :=
    idealReal_localRule_none fun f hf => by simp [lg2Op, fOp, FloatForm.ofOp] at hf
  have ha : Assumptions.approx.localRule L g t (lg2Op d [a]) = none :=
    approxExact_localRule_none fun f hf => by simp [lg2Op, fOp, ApproxForm.ofOp] at hf
  have hv : Assumptions.f32ValueOf L g t (.reg a) = (valFloat .f32 (W a)).toOption := by
    simp [Assumptions.f32ValueOf, readValue, readReg, h, pure, Except.pure]
  rw [hi, ha, show Assumptions.mulBf16x2.localRule L g t (lg2Op d [a]) = none from rfl,
    show Assumptions.cvtBf16x2.localRule L g t (lg2Op d [a]) = none from rfl,
    show Assumptions.cvtUe8m0.localRule L g t (lg2Op d [a]) = none from rfl]
  have hc := execLocal_lg2_core (L := L) (g := g) (fz := true) (d := d) (OpndIs.reg h)
  simp only [Assumptions.lg2Exact, lg2Op, fOp, List.getD_cons_zero, hv, List.map_cons,
    List.map_nil, lg2E]
  rcases (valFloat .f32 (W a)).toOption with _ | x
  · exact hc
  · by_cases hx : 0 < x
    · simp [hx, pure, Except.pure, Except.map]
    · simpa [hx] using hc

/-- What `cvt.rn.bf16x2.f32` writes: two finite `f32` numbers as their exact `bf16` values (the
second source's in the low half), else Core's conversion. -/
@[expose]
def bfE : List Value → Exec Value
  | [va, vb] => match (valFloat .f32 va).toOption, (valFloat .f32 vb).toOption with
    | some x, some y => .ok (Assumptions.bf16Pair y x)
    | _, _ => PTX.V5.Step.coreBf2 va vb
  | _ => .error .noRule

/-- `cvt.rn.bf16x2.f32 d, a, b`. -/
@[expose]
def bfOp (d : Nat) (s : List Nat) : Op :=
  .cvt (PTX.V5.Step.bf2Instr d (s.getD 0 0) (s.getD 1 0))

theorem rule_bf {d a b : Nat} (pc : Nat) (hp : w0Pc pc = true) :
    ∀ t : TState, t.pc = pc →
      (WindowStep.fn (bfOp d [a, b]) d [a, b] bfE).Rule Assumptions.all L g t := by
  intro t ht W hW
  have ha := hW a (by simp)
  have hb := hW b (by simp)
  rw [execLocalA_w0 (ht ▸ hp)]
  have hi : Assumptions.idealArith.localRule L g t (bfOp d [a, b]) = none :=
    idealReal_localRule_none fun f hf => by
      simp [bfOp, FloatForm.ofOp, CvtInstr.widenF16?, CvtInstr.packF16?] at hf
  have hva : Assumptions.f32ValueOf L g t (.reg a) = (valFloat .f32 (W a)).toOption := by
    simp [Assumptions.f32ValueOf, readValue, readReg, ha, pure, Except.pure]
  have hvb : Assumptions.f32ValueOf L g t (.reg b) = (valFloat .f32 (W b)).toOption := by
    simp [Assumptions.f32ValueOf, readValue, readReg, hb, pure, Except.pure]
  rw [hi, show Assumptions.approx.localRule L g t (bfOp d [a, b]) = none from rfl,
    show Assumptions.mulBf16x2.localRule L g t (bfOp d [a, b]) = none from rfl,
    show Assumptions.cvtUe8m0.localRule L g t (bfOp d [a, b]) = none from rfl,
    show Assumptions.lg2Exact.localRule L g t (bfOp d [a, b]) = none from rfl]
  have hc := PTX.V5.Step.execLocal_bf2 (L := L) (g := g) (d := d) ha hb
  simp only [Assumptions.cvtBf16x2, bfOp, PTX.V5.Step.bf2Instr, List.getD_cons_zero,
    List.getD_cons_succ,
    hva, hvb, List.map_cons, List.map_nil, bfE]
  rcases (valFloat .f32 (W a)).toOption with _ | x <;>
    rcases (valFloat .f32 (W b)).toOption with _ | y
  all_goals first | rfl | exact hc

/-! ### Rules of the items, by pc -/

theorem rule_maxF {d : Nat} {a b : Opnd} (pc : Nat) (hp : w0Pc pc = true)
    (hq : [a, b].all fPlain = true) : ∀ t : TState, t.pc = pc →
    (WindowStep.fn (fOp maxFI d [a, b]) d (regsOf [a, b]) (fF maxFL [a, b])).Rule
      Assumptions.all L g t :=
  fun _ ht => have h := w0Ideal (by decide) (ht ▸ hp); item_maxF_rule h.1 h.2 hq

theorem rule_add2N {d a b : Nat} (pc : Nat) (hp : w0Pc pc = true) : ∀ t : TState, t.pc = pc →
    (WindowStep.fn (fOp add2NI d [.reg a, .reg b]) d (regsOf [.reg a, .reg b])
      (fF add2NL [.reg a, .reg b])).Rule Assumptions.all L g t := by
  intro t ht W hW
  rw [fF_map]
  have ha := hW a (by simp [regsOf, regOf])
  have hb := hW b (by simp [regsOf, regOf])
  have h := w0Ideal (L := L) (g := g) (f := .addRnF32x2) (by decide) (ht ▸ hp)
  have hi := V5.Step.execIdeal_add2 (L := L) (g := g)
    (f := { add2NI with dsts := [some d], srcs := [.reg a, .reg b] }) rfl rfl rfl rfl ha hb
  have hc := execLocal_add2N_core (L := L) (g := g) (d := d) ha hb
  change execLocalA Assumptions.all L g t (fOp add2NI d [.reg a, .reg b]) =
    (add2NE (W a) (W b)).map (fun v => PTX.next (setReg t d v))
  unfold add2NE
  exact V5.Step.execLocalA_idealOr (by rfl) h.1 h.2 hi hc

theorem rule_mul2N {d a b : Nat} (pc : Nat) (hp : w0Pc pc = true) : ∀ t : TState, t.pc = pc →
    (WindowStep.fn (fOp mul2NI d [.reg a, .reg b]) d (regsOf [.reg a, .reg b])
      (fF mul2NL [.reg a, .reg b])).Rule Assumptions.all L g t := by
  intro t ht W hW
  rw [fF_map]
  have ha := hW a (by simp [regsOf, regOf])
  have hb := hW b (by simp [regsOf, regOf])
  have h := w0Ideal (L := L) (g := g) (f := .mulF32x2) (by decide) (ht ▸ hp)
  have hi := V5.Step.execIdeal_mul2 (L := L) (g := g)
    (f := { mul2NI with dsts := [some d], srcs := [.reg a, .reg b] }) rfl rfl rfl rfl ha hb
  have hc := execLocal_mul2N_core (L := L) (g := g) (d := d) ha hb
  change execLocalA Assumptions.all L g t (fOp mul2NI d [.reg a, .reg b]) =
    (floatE mul2NI [W a, W b]).map (fun v => PTX.next (setReg t d v))
  rw [show V5.Step.idealPair mulEReal (W a) (W b) = idealVal mul2NI [W a, W b] from rfl] at hi
  have hex := V5.Step.execLocalA_idealOr (by rfl) h.1 h.2 hi hc
  unfold floatE
  cases hv : idealVal mul2NI [W a, W b] with
  | none => simpa only [fOp, V5.Step.idealOr, hv, Option.getD_none] using hex
  | some _ => simpa only [fOp, V5.Step.idealOr, hv, Option.getD_some] using hex

theorem rule_mulF {fz : Bool} {d : Nat} {a b : Opnd} (pc : Nat) (hp : w0Pc pc = true)
    (hq : [a, b].all fPlain = true) : ∀ t : TState, t.pc = pc →
    (WindowStep.fn (fOp (mulI fz) d [a, b]) d (regsOf [a, b]) (fF (mulL fz) [a, b])).Rule
      Assumptions.all L g t :=
  fun _ ht => have h := w0Ideal (by decide) (ht ▸ hp); item_mul_rule h.1 h.2 hq

theorem rule_fmaF {rnd : FloatRound} {fz : Bool} {d : Nat} {a b c : Opnd} (pc : Nat)
    (hp : w0Pc pc = true) (hq : [a, b, c].all fPlain = true) : ∀ t : TState, t.pc = pc →
    (WindowStep.fn (fOp (fmaI rnd fz) d [a, b, c]) d (regsOf [a, b, c])
      (fF (floatE (fmaI rnd fz)) [a, b, c])).Rule Assumptions.all L g t :=
  fun _ ht => have h := w0Ideal (by decide) (ht ▸ hp); item_fma_rule h.1 h.2 hq

theorem rule_negF {fz : Bool} {d : Nat} {a : Opnd} (pc : Nat) (hp : w0Pc pc = true)
    (hq : [a].all fPlain = true) : ∀ t : TState, t.pc = pc →
    (WindowStep.fn (fOp (negI fz) d [a]) d (regsOf [a]) (fF (negL fz) [a])).Rule
      Assumptions.all L g t :=
  fun _ ht => have h := w0Ideal (by decide) (ht ▸ hp); item_neg_rule h.1 h.2 hq

theorem rule_divF {fz : Bool} {d : Nat} {a b : Opnd} (pc : Nat) (hp : w0Pc pc = true)
    (hq : [a, b].all fPlain = true) : ∀ t : TState, t.pc = pc →
    (WindowStep.fn (fOp (divI fz) d [a, b]) d (regsOf [a, b]) (fF (approxE (divI fz)) [a, b])).Rule
      Assumptions.all L g t :=
  fun _ ht => have h := w0Approx (.inr rfl) (ht ▸ hp); item_div_rule h.1 h.2 hq

theorem rule_w0 {it : RegisterOp} (pc : Nat) (hp : w0Pc pc = true)
    (hk : (match it with
      | .fma2 .. | .sub .. | .add .. | .setp .. => true
      | _ => false) = true := by exact rfl) :
    ∀ t : TState, t.pc = pc → (WindowStep.base it).Rule Assumptions.all L g t := by
  intro t ht
  cases it <;> simp at hk
  all_goals first
    | exact w0Ideal (by decide) (ht ▸ hp)
    | (show IdealAt _ (setpForm _) _ _ _ ∧ V5.Step.DeclineAt _ (setpForm _) _ _ _
       unfold setpForm
       split <;> exact w0Ideal (by decide) (ht ▸ hp))

theorem rule_w0ex2 {fz : Bool} {d a : Nat} (pc : Nat) (hp : w0Pc pc = true) :
    ∀ t : TState, t.pc = pc → (WindowStep.base (.ex2 fz d a)).Rule Assumptions.all L g t :=
  fun _ ht => w0Approx (.inl rfl) (ht ▸ hp)

/-- No assumption reads an integer, move or integer conversion at a pc of the runs. -/
theorem noRuleW0 {op : Op} (pc : Nat) (hp : w0Pc pc = true)
    (hk : (match op with
      | .int _ | .move _ => true
      | .cvt c => match c.dst with | .int .. => true | _ => false
      | _ => false) = true := by exact rfl) : NoLocalRule Assumptions.all L g pc op := by
  intro t ht a ha
  obtain ⟨hpar, hsh⟩ := w0_pcRules (L := L) (g := g) (op := op) (ht ▸ hp)
  have hf : ∀ f, FloatForm.ofOp op = some f → False := by
    intro f hf
    cases op <;> simp at hk
    all_goals first
      | (simp [FloatForm.ofOp] at hf; done)
      | (rename_i c
         cases hd : c.dst <;> simp [hd] at hk
         simp [FloatForm.ofOp, CvtInstr.widenF16?, CvtInstr.packF16?, hd] at hf)
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact idealReal_localRule_none fun f h => (hf f h).elim
  · exact approxExact_localRule_none fun f h => by
      cases op <;> simp at hk <;> simp [ApproxForm.ofOp] at h
  rotate_left 5
  · exact hpar
  rotate_left 1
  · exact hsh
  all_goals (cases op <;> simp at hk)
  all_goals first
    | rfl
    | (rename_i c
       cases hd : c.dst <;> simp [hd] at hk
       simp [Assumptions.cvtBf16x2, Assumptions.cvtUe8m0, hd])

/-! ### Core instructions in the mask and output windows -/

theorem rule_coreSetp {d : Nat} {cmp : Cmp} {ty : DType} {sat : Bool} {a b : Opnd}
    (pc : Nat) (hp : w0Pc pc = true)
    (hc : Ok2 (.int ⟨.setp cmp none, ty, sat, [some d], [a, b]⟩) .threadInt a b = true) :
    ∀ s : TState, s.pc = pc → (WindowStep.fn (.int ⟨.setp cmp none, ty, sat, [some d], [a, b]⟩) d
      (regsOf [a, b]) (coreF (.int ⟨.setp cmp none, ty, sat, [some d], [a, b]⟩)
        (regsOf [a, b]))).Rule Assumptions.all L g s := by
  simp only [Ok2, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hr, ha⟩, hb⟩ := hc
  refine item_core_of (w0SegFree pc) (noRuleW0 pc hp) fun t W hW => ?_
  simp only [execLocal, hr, execInt, coreW, readBits_oBits ha (reg_of_mem (by simp) hW),
    readBits_oBits hb (reg_of_mem (by simp) hW)]
  cases oBits W ty.width a <;> cases oBits W ty.width b <;> rfl

theorem rule_coreShr {d : Nat} {ty : DType} {sat : Bool} {a b : Opnd}
    (pc : Nat) (hp : w0Pc pc = true)
    (hc : Ok2 (.int ⟨.shr, ty, sat, [some d], [a, b]⟩) .threadInt a b = true) :
    ∀ s : TState, s.pc = pc → (WindowStep.fn (.int ⟨.shr, ty, sat, [some d], [a, b]⟩) d
      (regsOf [a, b]) (coreF (.int ⟨.shr, ty, sat, [some d], [a, b]⟩)
        (regsOf [a, b]))).Rule Assumptions.all L g s := by
  simp only [Ok2, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hr, ha⟩, hb⟩ := hc
  refine item_core_of (w0SegFree pc) (noRuleW0 pc hp) fun t W hW => ?_
  simp only [execLocal, hr, execInt, coreW, readBits_oBits ha (reg_of_mem (by simp) hW),
    readBits_oBits hb (reg_of_mem (by simp) hW)]
  cases sat <;> cases oBits W ty.width a <;> cases oBits W 32 b <;> wg0_core_close

theorem rule_coreAnd {d : Nat} {ty : DType} {sat : Bool} {a b : Opnd}
    (pc : Nat) (hp : w0Pc pc = true)
    (hc : Ok2 (.int ⟨.and, ty, sat, [some d], [a, b]⟩) .threadInt a b = true) :
    ∀ s : TState, s.pc = pc → (WindowStep.fn (.int ⟨.and, ty, sat, [some d], [a, b]⟩) d
      (regsOf [a, b]) (coreF (.int ⟨.and, ty, sat, [some d], [a, b]⟩)
        (regsOf [a, b]))).Rule Assumptions.all L g s := by
  simp only [Ok2, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hr, ha⟩, hb⟩ := hc
  refine item_core_of (w0SegFree pc) (noRuleW0 pc hp) fun t W hW => ?_
  have hWa := reg_of_mem (by simp) hW (o := a)
  have hWb := reg_of_mem (by simp) hW (o := b)
  simp only [execLocal, hr, execInt, coreW, logicW, readBits_oBits ha hWa,
    readBits_oBits hb hWb, readPred_oPred ha hWa, readPred_oPred hb hWb]
  cases sat <;> by_cases hw : ty.width = 1 <;> simp only [hw, ↓reduceIte] <;>
    (try cases oPred W a) <;> (try cases oPred W b) <;> (try cases oBits W ty.width a) <;>
    (try cases oBits W ty.width b) <;> rfl

set_option linter.unusedSimpArgs false in
theorem rule_coreSelp {d p : Nat} {ty : DType} {sat : Bool} {a b : Opnd}
    (pc : Nat) (hp : w0Pc pc = true)
    (hc : Ok2 (.int ⟨.selp, ty, sat, [some d], [a, b, .reg p]⟩) .threadMove a b = true) :
    ∀ s : TState, s.pc = pc → (WindowStep.fn (.int ⟨.selp, ty, sat, [some d], [a, b, .reg p]⟩) d
      (regsOf [a, b, .reg p]) (coreF (.int ⟨.selp, ty, sat, [some d], [a, b, .reg p]⟩)
        (regsOf [a, b, .reg p]))).Rule Assumptions.all L g s := by
  simp only [Ok2, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hr, ha⟩, hb⟩ := hc
  refine item_core_of (w0SegFree pc) (noRuleW0 pc hp) fun t W hW => ?_
  have hWa := reg_of_mem (by simp) hW (o := a)
  have hWb := reg_of_mem (by simp) hW (o := b)
  have hp := reg_of_mem (by simp) hW (o := .reg p) p rfl
  simp only [execLocal, hr, execMove, coreW, readReg, hp, bind, Except.bind, pure, Except.pure]
  cases hv : W p <;> try rfl
  rename_i pick
  cases pick
  · simp only [Bool.false_eq_true, ↓reduceIte, readValue_oVal hb hWb]
    cases oVal W ty.width b with
    | error => rfl
    | ok v =>
      by_cases hb' : v.bytes = ty.width / 8 <;> simp [hb', throw, throwThe,
        MonadExceptOf.throw, Except.map, pure, Except.pure]
  · simp only [↓reduceIte, readValue_oVal ha hWa]
    cases oVal W ty.width a with
    | error => rfl
    | ok v =>
      by_cases ha' : v.bytes = ty.width / 8 <;> simp [ha', throw, throwThe,
        MonadExceptOf.throw, Except.map, pure, Except.pure]

theorem rule_coreMov {d : Nat} {ty : DType} {a : Opnd}
    (pc : Nat) (hp : w0Pc pc = true)
    (hc : ((Op.move ⟨.scalar, ty, [some d], [a]⟩).rule == some .threadMove &&
      plainB a) = true) :
    ∀ s : TState, s.pc = pc →
      (WindowStep.fn (.move ⟨.scalar, ty, [some d], [a]⟩) d (regsOf [a])
        (coreF (.move ⟨.scalar, ty, [some d], [a]⟩) (regsOf [a]))).Rule
        Assumptions.all L g s := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hr, ha⟩ := hc
  refine item_core_of (w0SegFree pc) (noRuleW0 pc hp) fun t W hW => ?_
  have hWa := reg_of_mem (by simp) hW (o := a)
  simp only [execLocal, hr, execMove, coreW, readValue_oVal ha hWa, readPred_oPred ha hWa]
  by_cases hp : ty = .pred <;> simp only [hp, ↓reduceIte]
  · cases oPred W a <;> rfl
  · cases oVal W ty.width a with
    | error => rfl
    | ok v =>
      by_cases hb : v.bytes = ty.width / 8 <;> simp [hb, throw, throwThe, MonadExceptOf.throw,
        Except.map, bind, Except.bind, pure, Except.pure]

theorem rule_corePack {d : Nat} {ty : DType} {a b : Opnd}
    (pc : Nat) (hp : 394 ≤ pc ∧ pc < 477)
    (hc : Ok2 (.move ⟨.pack, ty, [some d], [a, b]⟩) .threadMove a b = true) :
    ∀ s : TState, s.pc = pc →
      (WindowStep.fn (.move ⟨.pack, ty, [some d], [a, b]⟩) d (regsOf [a, b])
        (coreF (.move ⟨.pack, ty, [some d], [a, b]⟩) (regsOf [a, b]))).Rule
        Assumptions.all L g s := by
  simp only [Ok2, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hr, ha⟩, hb⟩ := hc
  refine item_core_of (w0SegFree pc) (noRuleMove pc rfl hp) fun t W hW => ?_
  simp only [execLocal, hr, execMove, coreW, readValue_oVal ha (reg_of_mem (by simp) hW),
    readValue_oVal hb (reg_of_mem (by simp) hW)]
  cases oVal W (ty.width / 2) a with
  | error => rfl
  | ok x =>
    cases oVal W (ty.width / 2) b with
    | error => rfl
    | ok y =>
      by_cases hb : x.bytes = ty.width / 16 ∧ y.bytes = ty.width / 16 <;> simp [hb, throw,
        throwThe, MonadExceptOf.throw, Except.map, bind, Except.bind, pure, Except.pure]

theorem rule_coreCvtInt {dw sw : Nat} {dk sk : IType} {c : CvtInstr} {a : Opnd}
    (pc : Nat) (hp : w0Pc pc = true) (op : Op) (hop : op = .cvt c)
    (hd : c.dst = .int dk dw) (hsrc : c.src = .int sk sw) (hs : c.srcs = [a])
    (hc : ((Op.cvt c).rule == some .threadCvt && plainB a) = true) :
    ∀ s : TState, s.pc = pc → (WindowStep.fn op c.d (regsOf [a])
      (coreF op (regsOf [a]))).Rule Assumptions.all L g s := by
  subst op
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hr, ha⟩ := hc
  refine item_core_of (w0SegFree pc) (noRuleW0 pc hp (by simp [hd])) fun t W hW => ?_
  have hWa := reg_of_mem (by simp) hW (o := a)
  simp only [execLocal, hr, execCvt, coreW, cvtW, hs, hd, hsrc, readValue_oVal ha hWa,
    readBits_oBits ha hWa]
  cases oVal W sw a <;> cases oBits W sw a <;> wg0_core_close

/-- No assumption reads a move or a selection of a run. -/
theorem rule_move {it : RegisterOp} (pc : Nat) (hp : w0Pc pc = true)
    (hk : (match it with
      | .mov .. | .movImm .. | .pack .. | .unpack .. | .selp .. => true
      | _ => false) = true := by exact rfl) :
    ∀ t : TState, t.pc = pc → (WindowStep.base it).Rule Assumptions.all L g t := by
  intro t ht
  cases it <;> simp at hk <;> exact noRuleW0 pc hp rfl t ht

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end
