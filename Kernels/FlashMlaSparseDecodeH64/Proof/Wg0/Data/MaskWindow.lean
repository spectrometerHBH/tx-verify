-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.CodeCert
import Lemmas.V5.Step.OutRun
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.LocalRules
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Mathlib.Tactic.FinCases
public import Tactics.KernelRfl
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0

section

section

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof PTX.V5.Cert

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- Straight-line path corresponding to a window's value model. -/
@[expose]
def windowPath (pc : Nat) : List WindowStep → List (Nat × Instr)
  | [] => []
  | item :: rest => (pc, ⟨none, item.op⟩) :: windowPath (pc + 1) rest

/-- A contiguous part of a certified path retains its code certificate. -/
theorem checkCodeSubpath {path : List (Nat × Instr)} (h : checkCodeTable K path)
    (skip count : Nat) : checkCodeTable K ((path.drop skip).take count) := by
  unfold checkCodeTable at h ⊢
  simpa only [List.map_take, List.map_drop] using
    congrArg (fun xs => (xs.drop skip).take count) h

theorem lookup_holds {R : Nat → Option Value} :
    ∀ {F : List (Nat × Value)}, Holds R F → ∀ {r : Nat} {v : Value}, F.lookup r = some v →
      R r = some v
  | [], _, _, _, h => by simp [List.lookup] at h
  | (q, w) :: F, hH, r, v, h => by
    by_cases e : r = q
    · subst e
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact hH.1
    · have hb : (r == q) = false := by simpa using e
      simp only [List.lookup, hb] at h
      exact lookup_holds hH.2 h

private theorem lookup_some : ∀ {F : List (Nat × Value)} {r : Nat}, r ∈ F.map Prod.fst →
    ∃ v, F.lookup r = some v
  | [], _, h => by simp at h
  | (q, w) :: F, r, h => by
    by_cases e : r = q
    · exact ⟨w, by simp [List.lookup, e]⟩
    · obtain ⟨v, hv⟩ := lookup_some (F := F) (r := r) (by simpa [e] using h)
      have hb : (r == q) = false := by simpa using e
      exact ⟨v, by simp only [List.lookup, hb, hv]⟩

/-- Facts by `lookupD` for listed registers hold where the listed facts hold. -/
theorem holds_lookupD {R : Nat → Option Value} {F : List (Nat × Value)}
    (h : Holds R F) {live : List Nat}
    (hl : live.all (fun r => (F.map Prod.fst).contains r) = true) :
    Holds R (factsFrom live (lookupD F)) := by
  refine holds_of_pointwise fun r hr => ?_
  have hk : r ∈ F.map Prod.fst := by simpa using List.all_eq_true.mp hl r hr
  obtain ⟨v, hv⟩ := lookup_some hk
  rw [show lookupD F r = v by simp [lookupD, hv]]
  exact lookup_holds h hv

theorem lookupD_factsFrom {live : List Nat} {V : Nat → Value} {r : Nat} (h : r ∈ live) :
    lookupD (factsFrom live V) r = V r := by
  induction live with
  | nil => cases h
  | cons q live ih =>
    by_cases e : r = q
    · subst e; simp [lookupD, factsFrom]
    · have hm : r ∈ live := (List.mem_cons.mp h).resolve_left e
      have hb : (r == q) = false := by simpa using e
      have := ih hm
      simp only [lookupD, factsFrom, List.map_cons, List.lookup, hb] at this ⊢
      exact this

private theorem foldl_setReg_regs (t : TState) : ∀ (l : List (Nat × Value)),
    (l.foldl (fun t p => setReg t p.1 p.2) t).regs =
        l.foldl (fun (R : Nat → Option Value) (p : Nat × Value) =>
          Function.update R p.1 (some p.2)) t.regs
  | [] => rfl
  | p :: l => by
    simp only [List.foldl_cons]
    rw [foldl_setReg_regs (setReg t p.1 p.2) l]
    rfl

private theorem foldl_setReg_skel (t : TState) : ∀ (l : List (Nat × Value)),
    (l.foldl (fun t p => setReg t p.1 p.2) t).pc = t.pc ∧
      (l.foldl (fun t p => setReg t p.1 p.2) t).sub = t.sub ∧
      (l.foldl (fun t p => setReg t p.1 p.2) t).acc = t.acc ∧
      (l.foldl (fun t p => setReg t p.1 p.2) t).fault = t.fault
  | [] => ⟨rfl, rfl, rfl, rfl⟩
  | p :: l => by
    simp only [List.foldl_cons]
    exact foldl_setReg_skel (setReg t p.1 p.2) l

private theorem foldl_update_some {R : Nat → Option Value} {V : Nat → Value} {r : Nat} :
    ∀ (l : List (Nat × Value)), R r = some (V r) →
        (l.foldl (fun (R : Nat → Option Value) (p : Nat × Value) =>
          Function.update R p.1 (some p.2)) R) r =
        some ((l.foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V) r)
  | [], h => h
  | p :: l, h => by
    simp only [List.foldl_cons]
    refine foldl_update_some l ?_
    by_cases hr : r = p.1
    · subst hr; simp
    · simp [Function.update_of_ne hr, h]

private theorem foldl_update_mem {R : Nat → Option Value} {V : Nat → Value} {r : Nat} :
    ∀ (l : List (Nat × Value)), r ∈ l.map Prod.fst →

        (l.foldl (fun (R : Nat → Option Value) (p : Nat × Value) =>
          Function.update R p.1 (some p.2)) R) r =
        some ((l.foldl (fun (V : Nat → Value) (p : Nat × Value) => Function.update V p.1 p.2) V) r)
  | [], h => by simp at h
  | p :: l, h => by
    simp only [List.foldl_cons]
    by_cases hl : r ∈ l.map Prod.fst
    · exact foldl_update_mem l hl
    · have hr : r = p.1 := by simpa [hl] using h
      subst hr
      refine foldl_update_some l ?_
      simp

private theorem windowOutcome (items : List WindowStep) (V : Nat → Value)
    (dom : List Nat) (t : TState) (hf : t.fault = none)
    (hd : ∀ r ∈ dom, t.regs r = some (V r))
    (hr : windowReads dom items = true) (hq : windowReq V items = true)
    (hl : windowLocal items = true)
    (hR : WindowRules A L g t.pc items) :
    let path := windowPath t.pc items
    (windowCond V items → ∃ u,
      execPath A L g path t = some u ∧ u.pc = t.pc + items.length ∧
        u.sub = t.sub ∧ u.acc = t.acc ∧ u.fault = none ∧
        ∀ r ∈ windowWrites items ++ dom, u.regs r = some (windowValues V items r)) ∧
    (¬ windowCond V items → ∃ f, execPathOutcome A L g path t = some (.ub f)) := by
  induction items generalizing V dom t with
  | nil =>
    exact ⟨fun _ => ⟨t, rfl, rfl, rfl, rfl, hf, hd⟩, fun h => absurd trivial h⟩
  | cons item rest ih =>
    simp only [windowReads, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hr
    simp only [windowReq, Bool.and_eq_true] at hq
    simp only [windowLocal, Bool.and_eq_true] at hl
    simp only [WindowRules] at hR
    have he := item.exec hR.1.1 (hR.1.2 t rfl) (fun r hm => hd r (hr.1 r hm)) hq.1
    have hlocal : item.op.isLocal = true := hl.1
    by_cases hc : item.cond V
    · let s := item.post V t
      have hs := he.1 hc
      obtain ⟨hp, hsub, hacc, hf'⟩ := foldl_setReg_skel t (item.vals V)
      have hpc : s.pc = t.pc + 1 := by simp [s, WindowStep.post, PTX.next, hp]
      have hsf : s.fault = none := by simp [s, WindowStep.post, PTX.next, hf', hf]
      have hregs : ∀ r ∈ item.writes ++ dom, s.regs r = some (item.upd V r) := by
        intro r hm
        change ((item.vals V).foldl (fun u p => setReg u p.1 p.2) t).regs r = _
        rw [foldl_setReg_regs]
        rcases List.mem_append.mp hm with hw | hw
        · exact foldl_update_mem _ (by rw [WindowStep.vals_keys]; exact hw)
        · exact foldl_update_some _ (hd r hw)
      have next := ih (item.upd V) (item.writes ++ dom) s hsf hregs hr.2 hq.2 hl.2
        (hpc.symm ▸ hR.2)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨u, hu, hup, hus, hua, huf, hur⟩ := next.1 h.2
        refine ⟨u, ?_, ?_, ?_, ?_, huf, ?_⟩
        · exact execPath_step rfl (execInstr_unguarded hf hlocal hs) (hpc ▸ hu)
        · rw [hup, hpc, List.length_cons]
          omega
        · simpa [s, WindowStep.post, PTX.next, hsub] using hus
        · simpa [s, WindowStep.post, PTX.next, hacc] using hua
        · intro r hm
          apply hur
          simpa only [windowWrites, List.flatMap_cons, List.append_assoc,
            List.mem_append, or_left_comm] using hm
      · obtain ⟨f, hfault⟩ := next.2 (fun h' => h ⟨hc, h'⟩)
        refine ⟨f, ?_⟩
        rw [windowPath, PTX.V5.Step.execPathOutcome_local rfl hf hlocal, hs, ← hpc]
        exact hfault
    · refine ⟨fun h => absurd h.1 hc, fun _ => ?_⟩
      obtain ⟨f, herror⟩ := he.2 hc
      refine ⟨f, ?_⟩
      rw [windowPath, PTX.V5.Step.execPathOutcome_local rfl hf hlocal, herror]

private theorem windowPath_length (pc : Nat) (items : List WindowStep) :
    (windowPath pc items).length = items.length := by
  induction items generalizing pc with
  | nil => rfl
  | cons item rest ih => simp [windowPath, ih]

/-- Adapt a V5 path outcome to the framed window interface used by existing callers. -/
theorem certifiedWindow {pc : Nat} {F G : List (Nat × Value)} {items : List WindowStep}
    (hc : checkCodeTable K (windowPath pc items)) (hR : WindowRules A L g pc items)
    (hl : windowLocal items = true) (hr : windowReads (F.map Prod.fst) items = true)
    (hq : windowReq (lookupD F) items = true)
    (hcov : (G.map Prod.fst).all (fun r => (windowWrites items).contains r ||
      (F.map Prod.fst).contains r) = true)
    (hG : factsFrom (G.map Prod.fst) (windowValues (lookupD F) items) = G) :
    SegD K A L g items.length pc F (pc + items.length) G (windowCond (lookupD F) items) := by
  intro t ht
  obtain ⟨hp, hs, ha, hf, hF⟩ := ht
  have hd := holds_lookupD hF (live := F.map Prod.fst)
    (List.all_eq_true.mpr fun r hm => by simpa using hm)
  have hrun := windowOutcome items (lookupD F) (F.map Prod.fst) t hf
    (fun r hm => holds_mem hd (mem_factsFrom hm)) hr hq hl (hp.symm ▸ hR)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, hup, hus, hua, huf, hur⟩ := hrun.1 h
    refine ⟨u, ?_, hup.trans (congrArg (· + items.length) hp), hus.trans hs, hua.trans ha,
      huf, ?_⟩
    · rw [← windowPath_length pc items]
      exact runPath_generic hc (hp ▸ hu)
    · rw [← hG]
      apply holds_of_pointwise
      intro r hm
      apply hur
      simpa [List.mem_append] using List.all_eq_true.mp hcov r hm
  · obtain ⟨f, herror⟩ := hrun.2 h
    exact PTX.V5.Step.outcome_dead hc (hp ▸ herror)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

-- domain: consistent
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof PTX.V5.Cert

noncomputable section

namespace PeerSum

/-- A peer load is followed by two packed adds. The first seven stages also
pack the first two words for the following stage. -/
abbrev start (k : Fin 8) : Nat := 478 + 5 * k.val

abbrev head (k : Fin 8) : Nat := 3145 + 4 * k.val

abbrev word (c : Nat) : Nat := 1009 + c + c / 8

abbrev out (j : Nat) : Nat :=
  [3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 3276, 3280, 3284, 3288,
    3292, 3296, 3300, 3304].getD j 0

/-- The words packed for the current add and for the next stage. -/
abbrev source (k : Fin 8) (i : Nat) : Nat := word (4 * k.val + 2 + i)

@[expose]
def addItem (d a b : Nat) : WindowStep :=
  let srcs := [Opnd.reg a, .reg b]
  .fn (fOp add2NI d srcs) d [a, b] (fF add2NL srcs)

@[expose]
def items (k : Fin 8) : List WindowStep :=
  [addItem (out (2 * k.val)) (head k) (head k + 1),
    .base (.pack (head k + 2) (source k 0) (source k 1)),
    addItem (out (2 * k.val + 1)) (head k + 2) (head k + 3)] ++
    if k.val < 7 then [.base (.pack (head k + 4) (source k 2) (source k 3))] else []

@[expose]
def inputs (k : Fin 8) (V : Nat → Value) : List (Nat × Value) :=
  let words := if k.val < 7 then [source k 0, source k 1, source k 2, source k 3]
    else [source k 0, source k 1]
  factsFrom (words ++ [head k, head k + 1, head k + 3]) V

/-- The first add uses the pair packed before the peer load. -/
@[expose]
def firstAdd (k : Fin 8) (V : Nat → Value) : Exec Value :=
  fF add2NL [.reg (head k), .reg (head k + 1)] [V (head k), V (head k + 1)]

/-- The second add uses the first pair packed after the peer load. -/
@[expose]
def secondAdd (k : Fin 8) (V : Nat → Value) : Exec Value :=
  fF add2NL [.reg (head k + 2), .reg (head k + 3)]
    [joinValue (V (source k 0)) (V (source k 1)), V (head k + 3)]

@[expose]
def outputs (k : Fin 8) (V : Nat → Value) : List (Nat × Value) :=
  [(head k + 2, joinValue (V (source k 0)) (V (source k 1)))] ++
    (if k.val < 7 then [(head k + 4, joinValue (V (source k 2)) (V (source k 3)))] else []) ++
    [(out (2 * k.val), okVal (.bits 32 0) (firstAdd k V)),
      (out (2 * k.val + 1), okVal (.bits 32 0) (secondAdd k V))]

theorem outputRegs (k : Fin 8) (V : Nat → Value) :
    (outputs k V).map Prod.fst =
      [head k + 2] ++ (if k.val < 7 then [head k + 4] else []) ++
      [out (2 * k.val), out (2 * k.val + 1)] := by
  by_cases h : k.val < 7 <;> simp [outputs, h]

@[expose]
def condition (k : Fin 8) (V : Nat → Value) : Prop :=
  windowCond (lookupD (inputs k V)) (items k)

private theorem rules (k : Fin 8) {L : Launch} {g : Nat} :
    WindowRules Assumptions.all L g (start k) (items k) := by
  have active (i : Nat) (hi : i < 4) : w0Pc (start k + i) = true := by
    simp [start, w0Pc, paramAdds]
    omega
  have h0 : w0Pc (start k) = true := by simpa using active 0 (by decide)
  simp only [items, List.cons_append, List.nil_append, WindowRules]
  refine ⟨⟨w0SegFree _, rule_add2N _ h0⟩,
    ⟨w0SegFree _, rule_move _ (active 1 (by decide))⟩,
    ⟨w0SegFree _, rule_add2N _ (by simpa [Nat.add_assoc] using active 2 (by decide))⟩, ?_⟩
  split
  · exact ⟨⟨w0SegFree _, rule_move _ (by simpa [Nat.add_assoc] using active 3 (by decide))⟩,
      trivial⟩
  · exact trivial

private theorem code (k : Fin 8) : checkCodeTable kernel (windowPath (start k) (items k)) := by
  fin_cases k
  · exact Paths0.path_entry_76_ok
  · exact Paths0.path_entry_77_ok
  · exact Paths0.path_entry_78_ok
  · exact Paths0.path_entry_79_ok
  · exact Paths0.path_entry_80_ok
  · exact Paths0.path_entry_81_ok
  · exact Paths0.path_entry_82_ok
  · exact checkCodeSubpath Paths1.path_entry_83_ok 0 3

/-- The eight peer sums use the same local execution proof and their own certified paths. -/
theorem run (k : Fin 8) (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g (items k).length (start k) (inputs k V)
      (start k + (items k).length) (outputs k V) (condition k V) := by
  refine certifiedWindow (items := items k) (code k) (rules k) ?_ ?_ ?_ ?_ ?_
  all_goals fin_cases k <;> kernel_rfl

end PeerSum
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen
open PTX PTX.Proof PTX.Assumption PTX.V5.Cert

noncomputable section

/-! ## `mask`: pcs 290–393 -/

@[expose]
def mask_op290 : Op :=
  (Paths0.path_entry_66[0]'(by decide)).2.op
@[expose]
def mask_op291 : Op :=
  (Paths0.path_entry_66[1]'(by decide)).2.op
@[expose]
def mask_op292 : Op :=
  (Paths0.path_entry_66[2]'(by decide)).2.op
@[expose]
def mask_op294 : Op :=
  (Paths0.path_entry_66[4]'(by decide)).2.op
@[expose]
def mask_op295 : Op :=
  (Paths0.path_entry_66[5]'(by decide)).2.op
@[expose]
def mask_op296 : Op :=
  (Paths0.path_entry_66[6]'(by decide)).2.op
@[expose]
def mask_op298 : Op :=
  (Paths0.path_entry_66[8]'(by decide)).2.op
@[expose]
def mask_op300 : Op :=
  (Paths0.path_entry_66[10]'(by decide)).2.op
@[expose]
def mask_op301 : Op :=
  (Paths0.path_entry_66[11]'(by decide)).2.op
@[expose]
def mask_op302 : Op :=
  (Paths0.path_entry_66[12]'(by decide)).2.op
@[expose]
def mask_op303 : Op :=
  (Paths0.path_entry_66[13]'(by decide)).2.op
@[expose]
def mask_op304 : Op :=
  (Paths0.path_entry_66[14]'(by decide)).2.op
@[expose]
def mask_op305 : Op :=
  (Paths0.path_entry_66[15]'(by decide)).2.op
@[expose]
def mask_op306 : Op :=
  (Paths0.path_entry_66[16]'(by decide)).2.op
@[expose]
def mask_op307 : Op :=
  (Paths0.path_entry_66[17]'(by decide)).2.op
@[expose]
def mask_op308 : Op :=
  (Paths0.path_entry_66[18]'(by decide)).2.op
@[expose]
def mask_op309 : Op :=
  (Paths0.path_entry_66[19]'(by decide)).2.op
@[expose]
def mask_op310 : Op :=
  (Paths0.path_entry_66[20]'(by decide)).2.op
@[expose]
def mask_op311 : Op :=
  (Paths0.path_entry_66[21]'(by decide)).2.op
@[expose]
def mask_op312 : Op :=
  (Paths0.path_entry_66[22]'(by decide)).2.op
@[expose]
def mask_op313 : Op :=
  (Paths0.path_entry_66[23]'(by decide)).2.op
@[expose]
def mask_op314 : Op :=
  (Paths0.path_entry_66[24]'(by decide)).2.op
@[expose]
def mask_op315 : Op :=
  (Paths0.path_entry_66[25]'(by decide)).2.op
@[expose]
def mask_op316 : Op :=
  (Paths0.path_entry_66[26]'(by decide)).2.op
@[expose]
def mask_op317 : Op :=
  (Paths0.path_entry_66[27]'(by decide)).2.op
@[expose]
def mask_op318 : Op :=
  (Paths0.path_entry_66[28]'(by decide)).2.op
@[expose]
def mask_op319 : Op :=
  (Paths0.path_entry_66[29]'(by decide)).2.op
@[expose]
def mask_op320 : Op :=
  (Paths0.path_entry_66[30]'(by decide)).2.op
@[expose]
def mask_op321 : Op :=
  (Paths0.path_entry_66[31]'(by decide)).2.op
@[expose]
def mask_op322 : Op :=
  (Paths0.path_entry_66[32]'(by decide)).2.op
@[expose]
def mask_op323 : Op :=
  (Paths0.path_entry_66[33]'(by decide)).2.op
@[expose]
def mask_op324 : Op :=
  (Paths0.path_entry_66[34]'(by decide)).2.op
@[expose]
def mask_op325 : Op :=
  (Paths0.path_entry_66[35]'(by decide)).2.op
@[expose]
def mask_op326 : Op :=
  (Paths0.path_entry_66[36]'(by decide)).2.op
@[expose]
def mask_op327 : Op :=
  (Paths0.path_entry_66[37]'(by decide)).2.op
@[expose]
def mask_op328 : Op :=
  (Paths0.path_entry_66[38]'(by decide)).2.op
@[expose]
def mask_op329 : Op :=
  (Paths0.path_entry_66[39]'(by decide)).2.op
@[expose]
def mask_op330 : Op :=
  (Paths0.path_entry_66[40]'(by decide)).2.op
@[expose]
def mask_op331 : Op :=
  (Paths0.path_entry_66[41]'(by decide)).2.op
@[expose]
def mask_op332 : Op :=
  (Paths0.path_entry_66[42]'(by decide)).2.op
@[expose]
def mask_op333 : Op :=
  (Paths0.path_entry_66[43]'(by decide)).2.op
@[expose]
def mask_op334 : Op :=
  (Paths0.path_entry_66[44]'(by decide)).2.op
@[expose]
def mask_op335 : Op :=
  (Paths0.path_entry_66[45]'(by decide)).2.op
@[expose]
def mask_op336 : Op :=
  (Paths0.path_entry_66[46]'(by decide)).2.op
@[expose]
def mask_op337 : Op :=
  (Paths0.path_entry_66[47]'(by decide)).2.op
@[expose]
def mask_op338 : Op :=
  (Paths0.path_entry_66[48]'(by decide)).2.op
@[expose]
def mask_op339 : Op :=
  (Paths0.path_entry_66[49]'(by decide)).2.op
@[expose]
def mask_op340 : Op :=
  (Paths0.path_entry_66[50]'(by decide)).2.op
@[expose]
def mask_op341 : Op :=
  (Paths0.path_entry_66[51]'(by decide)).2.op
@[expose]
def mask_op342 : Op :=
  (Paths0.path_entry_66[52]'(by decide)).2.op
@[expose]
def mask_op343 : Op :=
  (Paths0.path_entry_66[53]'(by decide)).2.op
@[expose]
def mask_op344 : Op :=
  (Paths0.path_entry_66[54]'(by decide)).2.op
@[expose]
def mask_op345 : Op :=
  (Paths0.path_entry_66[55]'(by decide)).2.op
@[expose]
def mask_op346 : Op :=
  (Paths0.path_entry_66[56]'(by decide)).2.op
@[expose]
def mask_op347 : Op :=
  (Paths0.path_entry_66[57]'(by decide)).2.op
@[expose]
def mask_op348 : Op :=
  (Paths0.path_entry_66[58]'(by decide)).2.op
@[expose]
def mask_op349 : Op :=
  (Paths0.path_entry_66[59]'(by decide)).2.op
@[expose]
def mask_op350 : Op :=
  (Paths0.path_entry_66[60]'(by decide)).2.op
@[expose]
def mask_op351 : Op :=
  (Paths0.path_entry_66[61]'(by decide)).2.op
@[expose]
def mask_op352 : Op :=
  (Paths0.path_entry_66[62]'(by decide)).2.op
@[expose]
def mask_op353 : Op :=
  (Paths0.path_entry_66[63]'(by decide)).2.op
@[expose]
def mask_op354 : Op :=
  (Paths0.path_entry_66[64]'(by decide)).2.op
@[expose]
def mask_op355 : Op :=
  (Paths0.path_entry_66[65]'(by decide)).2.op
@[expose]
def mask_op356 : Op :=
  (Paths0.path_entry_66[66]'(by decide)).2.op
@[expose]
def mask_op357 : Op :=
  (Paths0.path_entry_66[67]'(by decide)).2.op
@[expose]
def mask_op358 : Op :=
  (Paths0.path_entry_66[68]'(by decide)).2.op
@[expose]
def mask_op359 : Op :=
  (Paths0.path_entry_66[69]'(by decide)).2.op
@[expose]
def mask_op360 : Op :=
  (Paths0.path_entry_66[70]'(by decide)).2.op
@[expose]
def mask_op361 : Op :=
  (Paths0.path_entry_66[71]'(by decide)).2.op
@[expose]
def mask_op362 : Op :=
  (Paths0.path_entry_66[72]'(by decide)).2.op
@[expose]
def mask_op363 : Op :=
  (Paths0.path_entry_66[73]'(by decide)).2.op
@[expose]
def mask_op364 : Op :=
  (Paths0.path_entry_66[74]'(by decide)).2.op
@[expose]
def mask_op365 : Op :=
  (Paths0.path_entry_66[75]'(by decide)).2.op
@[expose]
def mask_op366 : Op :=
  (Paths0.path_entry_66[76]'(by decide)).2.op
@[expose]
def mask_op367 : Op :=
  (Paths0.path_entry_66[77]'(by decide)).2.op
@[expose]
def mask_op368 : Op :=
  (Paths0.path_entry_66[78]'(by decide)).2.op
@[expose]
def mask_op369 : Op :=
  (Paths0.path_entry_66[79]'(by decide)).2.op
@[expose]
def mask_op370 : Op :=
  (Paths0.path_entry_66[80]'(by decide)).2.op
@[expose]
def mask_op371 : Op :=
  (Paths0.path_entry_66[81]'(by decide)).2.op
@[expose]
def mask_op372 : Op :=
  (Paths0.path_entry_66[82]'(by decide)).2.op
@[expose]
def mask_op373 : Op :=
  (Paths0.path_entry_66[83]'(by decide)).2.op
@[expose]
def mask_op374 : Op :=
  (Paths0.path_entry_66[84]'(by decide)).2.op
@[expose]
def mask_op375 : Op :=
  (Paths0.path_entry_66[85]'(by decide)).2.op
@[expose]
def mask_op376 : Op :=
  (Paths0.path_entry_66[86]'(by decide)).2.op
@[expose]
def mask_op377 : Op :=
  (Paths0.path_entry_66[87]'(by decide)).2.op
@[expose]
def mask_op378 : Op :=
  (Paths0.path_entry_66[88]'(by decide)).2.op
@[expose]
def mask_op379 : Op :=
  (Paths0.path_entry_66[89]'(by decide)).2.op
@[expose]
def mask_op380 : Op :=
  (Paths0.path_entry_66[90]'(by decide)).2.op
@[expose]
def mask_op381 : Op :=
  (Paths0.path_entry_66[91]'(by decide)).2.op
@[expose]
def mask_op382 : Op :=
  (Paths0.path_entry_66[92]'(by decide)).2.op
@[expose]
def mask_op383 : Op :=
  (Paths0.path_entry_66[93]'(by decide)).2.op
@[expose]
def mask_op384 : Op :=
  (Paths0.path_entry_66[94]'(by decide)).2.op
@[expose]
def mask_op385 : Op :=
  (Paths0.path_entry_66[95]'(by decide)).2.op
@[expose]
def mask_op386 : Op :=
  (Paths0.path_entry_66[96]'(by decide)).2.op
@[expose]
def mask_op387 : Op :=
  (Paths0.path_entry_66[97]'(by decide)).2.op
@[expose]
def mask_op388 : Op :=
  (Paths0.path_entry_66[98]'(by decide)).2.op
@[expose]
def mask_op389 : Op :=
  (Paths0.path_entry_66[99]'(by decide)).2.op
@[expose]
def mask_op390 : Op :=
  (Paths0.path_entry_66[100]'(by decide)).2.op
@[expose]
def mask_op391 : Op :=
  (Paths0.path_entry_66[101]'(by decide)).2.op
@[expose]
def mask_op392 : Op :=
  (Paths0.path_entry_66[102]'(by decide)).2.op
@[expose]
def mask_op393 : Op :=
  (Paths0.path_entry_66[103]'(by decide)).2.op
@[expose]
def mask_v290 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op290 [1002] [V 1002])
@[expose]
def mask_v291 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op291 [1002] [V 1002])
@[expose]
def mask_v292 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op292 [1002] [V 1002])
@[expose]
def mask_v293 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (
      ((fun vs => bfeW .s 32 (.reg 1002) (.imm (8)) (.imm (8)) (lk [1002] vs)))
      [V 1002])
@[expose]
def mask_v294 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op294 [1004] [mask_v293 V])
@[expose]
def mask_v295 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op295 [1003] [mask_v292 V])
@[expose]
def mask_v296 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op296 [1002] [V 1002])
@[expose]
def mask_v297 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (
      ((fun vs => bfeW .s 32 (.reg 1002) (.imm (16)) (.imm (8)) (lk [1002] vs)))
      [V 1002])
@[expose]
def mask_v298 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op298 [1006] [mask_v297 V])
@[expose]
def mask_v299 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) ((fun vs => sinkW 32 false 1002 (lk [1002] vs)) [V 1002])
@[expose]
def mask_v300 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op300 [1002] [V 1002])
@[expose]
def mask_v301 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op301 [1007] [mask_v300 V])
@[expose]
def mask_v302 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op302 [1002] [V 1002])
@[expose]
def mask_v303 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op303 [1008] [mask_v302 V])
@[expose]
def mask_v304 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op304 [2918, 77] [V 2918, mask_v303 V])
@[expose]
def mask_v305 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op305 [156] [mask_v291 V])
@[expose]
def mask_v306 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op306 [162] [mask_v305 V])
@[expose]
def mask_v307 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op307 [2919, 78] [V 2919, mask_v306 V])
@[expose]
def mask_v308 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op308 [156] [mask_v291 V])
@[expose]
def mask_v309 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op309 [163] [mask_v308 V])
@[expose]
def mask_v310 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op310 [2920, 79] [V 2920, mask_v309 V])
@[expose]
def mask_v311 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op311 [156] [mask_v291 V])
@[expose]
def mask_v312 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op312 [164] [mask_v311 V])
@[expose]
def mask_v313 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op313 [2921, 80] [V 2921, mask_v312 V])
@[expose]
def mask_v314 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op314 [156] [mask_v291 V])
@[expose]
def mask_v315 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op315 [165] [mask_v314 V])
@[expose]
def mask_v316 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op316 [2922, 81] [V 2922, mask_v315 V])
@[expose]
def mask_v317 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op317 [156] [mask_v291 V])
@[expose]
def mask_v318 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op318 [166] [mask_v317 V])
@[expose]
def mask_v319 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op319 [2923, 82] [V 2923, mask_v318 V])
@[expose]
def mask_v320 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op320 [156] [mask_v291 V])
@[expose]
def mask_v321 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op321 [167] [mask_v320 V])
@[expose]
def mask_v322 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op322 [2924, 83] [V 2924, mask_v321 V])
@[expose]
def mask_v323 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op323 [155] [mask_v290 V])
@[expose]
def mask_v324 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op324 [2925, 84] [V 2925, mask_v323 V])
@[expose]
def mask_v325 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op325 [1003] [mask_v292 V])
@[expose]
def mask_v326 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op326 [1017] [mask_v325 V])
@[expose]
def mask_v327 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op327 [2926, 85] [V 2926, mask_v326 V])
@[expose]
def mask_v328 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op328 [158] [mask_v295 V])
@[expose]
def mask_v329 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op329 [168] [mask_v328 V])
@[expose]
def mask_v330 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op330 [2927, 86] [V 2927, mask_v329 V])
@[expose]
def mask_v331 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op331 [158] [mask_v295 V])
@[expose]
def mask_v332 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op332 [169] [mask_v331 V])
@[expose]
def mask_v333 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op333 [2928, 87] [V 2928, mask_v332 V])
@[expose]
def mask_v334 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op334 [158] [mask_v295 V])
@[expose]
def mask_v335 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op335 [170] [mask_v334 V])
@[expose]
def mask_v336 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op336 [2929, 88] [V 2929, mask_v335 V])
@[expose]
def mask_v337 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op337 [158] [mask_v295 V])
@[expose]
def mask_v338 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op338 [171] [mask_v337 V])
@[expose]
def mask_v339 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op339 [2930, 89] [V 2930, mask_v338 V])
@[expose]
def mask_v340 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op340 [158] [mask_v295 V])
@[expose]
def mask_v341 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op341 [172] [mask_v340 V])
@[expose]
def mask_v342 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op342 [2931, 90] [V 2931, mask_v341 V])
@[expose]
def mask_v343 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op343 [158] [mask_v295 V])
@[expose]
def mask_v344 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op344 [173] [mask_v343 V])
@[expose]
def mask_v345 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op345 [2932, 91] [V 2932, mask_v344 V])
@[expose]
def mask_v346 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op346 [157] [mask_v294 V])
@[expose]
def mask_v347 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op347 [2933, 92] [V 2933, mask_v346 V])
@[expose]
def mask_v348 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op348 [1005] [mask_v296 V])
@[expose]
def mask_v349 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op349 [1026] [mask_v348 V])
@[expose]
def mask_v350 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op350 [2934, 93] [V 2934, mask_v349 V])
@[expose]
def mask_v351 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op351 [160] [mask_v299 V])
@[expose]
def mask_v352 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op352 [174] [mask_v351 V])
@[expose]
def mask_v353 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op353 [2935, 94] [V 2935, mask_v352 V])
@[expose]
def mask_v354 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op354 [160] [mask_v299 V])
@[expose]
def mask_v355 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op355 [175] [mask_v354 V])
@[expose]
def mask_v356 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op356 [2936, 95] [V 2936, mask_v355 V])
@[expose]
def mask_v357 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op357 [160] [mask_v299 V])
@[expose]
def mask_v358 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op358 [176] [mask_v357 V])
@[expose]
def mask_v359 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op359 [2937, 96] [V 2937, mask_v358 V])
@[expose]
def mask_v360 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op360 [160] [mask_v299 V])
@[expose]
def mask_v361 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op361 [177] [mask_v360 V])
@[expose]
def mask_v362 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op362 [2938, 97] [V 2938, mask_v361 V])
@[expose]
def mask_v363 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op363 [160] [mask_v299 V])
@[expose]
def mask_v364 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op364 [178] [mask_v363 V])
@[expose]
def mask_v365 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op365 [2939, 98] [V 2939, mask_v364 V])
@[expose]
def mask_v366 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op366 [160] [mask_v299 V])
@[expose]
def mask_v367 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op367 [179] [mask_v366 V])
@[expose]
def mask_v368 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op368 [2940, 99] [V 2940, mask_v367 V])
@[expose]
def mask_v369 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op369 [159] [mask_v298 V])
@[expose]
def mask_v370 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op370 [2941, 100] [V 2941, mask_v369 V])
@[expose]
def mask_v371 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op371 [1007] [mask_v300 V])
@[expose]
def mask_v372 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op372 [1035] [mask_v371 V])
@[expose]
def mask_v373 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op373 [2942, 101] [V 2942, mask_v372 V])
@[expose]
def mask_v374 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op374 [161] [mask_v301 V])
@[expose]
def mask_v375 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op375 [180] [mask_v374 V])
@[expose]
def mask_v376 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op376 [2943, 102] [V 2943, mask_v375 V])
@[expose]
def mask_v377 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op377 [161] [mask_v301 V])
@[expose]
def mask_v378 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op378 [181] [mask_v377 V])
@[expose]
def mask_v379 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op379 [2944, 103] [V 2944, mask_v378 V])
@[expose]
def mask_v380 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op380 [161] [mask_v301 V])
@[expose]
def mask_v381 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op381 [182] [mask_v380 V])
@[expose]
def mask_v382 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op382 [2945, 104] [V 2945, mask_v381 V])
@[expose]
def mask_v383 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op383 [161] [mask_v301 V])
@[expose]
def mask_v384 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op384 [183] [mask_v383 V])
@[expose]
def mask_v385 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op385 [2946, 105] [V 2946, mask_v384 V])
@[expose]
def mask_v386 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op386 [161] [mask_v301 V])
@[expose]
def mask_v387 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op387 [184] [mask_v386 V])
@[expose]
def mask_v388 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op388 [2947, 106] [V 2947, mask_v387 V])
@[expose]
def mask_v389 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op389 [161] [mask_v301 V])
@[expose]
def mask_v390 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op390 [185] [mask_v389 V])
@[expose]
def mask_v391 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op391 [2948, 107] [V 2948, mask_v390 V])
@[expose]
def mask_v392 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op392 [1002] [V 1002])
@[expose]
def mask_v393 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF mask_op393 [2949, 108] [V 2949, mask_v392 V])

/-- The facts at pc 290. -/
@[expose]
def mask_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1002, V 1002),
  (2918, V 2918),
  (2919, V 2919),
  (2920, V 2920),
  (2921, V 2921),
  (2922, V 2922),
  (2923, V 2923),
  (2924, V 2924),
  (2925, V 2925),
  (2926, V 2926),
  (2927, V 2927),
  (2928, V 2928),
  (2929, V 2929),
  (2930, V 2930),
  (2931, V 2931),
  (2932, V 2932),
  (2933, V 2933),
  (2934, V 2934),
  (2935, V 2935),
  (2936, V 2936),
  (2937, V 2937),
  (2938, V 2938),
  (2939, V 2939),
  (2940, V 2940),
  (2941, V 2941),
  (2942, V 2942),
  (2943, V 2943),
  (2944, V 2944),
  (2945, V 2945),
  (2946, V 2946),
  (2947, V 2947),
  (2948, V 2948),
  (2949, V 2949)
]

/-- The facts at pc 322. -/
@[expose]
def mask_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (83, mask_v321 V),
  (155, mask_v290 V),
  (157, mask_v294 V),
  (158, mask_v295 V),
  (159, mask_v298 V),
  (160, mask_v299 V),
  (161, mask_v301 V),
  (1002, V 1002),
  (1003, mask_v292 V),
  (1005, mask_v296 V),
  (1007, mask_v300 V),
  (1009, mask_v304 V),
  (1010, mask_v307 V),
  (1011, mask_v310 V),
  (1012, mask_v313 V),
  (1013, mask_v316 V),
  (1014, mask_v319 V),
  (2924, V 2924),
  (2925, V 2925),
  (2926, V 2926),
  (2927, V 2927),
  (2928, V 2928),
  (2929, V 2929),
  (2930, V 2930),
  (2931, V 2931),
  (2932, V 2932),
  (2933, V 2933),
  (2934, V 2934),
  (2935, V 2935),
  (2936, V 2936),
  (2937, V 2937),
  (2938, V 2938),
  (2939, V 2939),
  (2940, V 2940),
  (2941, V 2941),
  (2942, V 2942),
  (2943, V 2943),
  (2944, V 2944),
  (2945, V 2945),
  (2946, V 2946),
  (2947, V 2947),
  (2948, V 2948),
  (2949, V 2949)
]

/-- The facts at pc 354. -/
@[expose]
def mask_facts2 (V : Nat → Value) : List (Nat × Value) := [
  (159, mask_v298 V),
  (160, mask_v299 V),
  (161, mask_v301 V),
  (1002, V 1002),
  (1007, mask_v300 V),
  (1009, mask_v304 V),
  (1010, mask_v307 V),
  (1011, mask_v310 V),
  (1012, mask_v313 V),
  (1013, mask_v316 V),
  (1014, mask_v319 V),
  (1015, mask_v322 V),
  (1016, mask_v324 V),
  (1018, mask_v327 V),
  (1019, mask_v330 V),
  (1020, mask_v333 V),
  (1021, mask_v336 V),
  (1022, mask_v339 V),
  (1023, mask_v342 V),
  (1024, mask_v345 V),
  (1025, mask_v347 V),
  (1027, mask_v350 V),
  (1028, mask_v353 V),
  (2936, V 2936),
  (2937, V 2937),
  (2938, V 2938),
  (2939, V 2939),
  (2940, V 2940),
  (2941, V 2941),
  (2942, V 2942),
  (2943, V 2943),
  (2944, V 2944),
  (2945, V 2945),
  (2946, V 2946),
  (2947, V 2947),
  (2948, V 2948),
  (2949, V 2949)
]

/-- The facts at pc 386. -/
@[expose]
def mask_facts3 (V : Nat → Value) : List (Nat × Value) := [
  (161, mask_v301 V),
  (1002, V 1002),
  (1009, mask_v304 V),
  (1010, mask_v307 V),
  (1011, mask_v310 V),
  (1012, mask_v313 V),
  (1013, mask_v316 V),
  (1014, mask_v319 V),
  (1015, mask_v322 V),
  (1016, mask_v324 V),
  (1018, mask_v327 V),
  (1019, mask_v330 V),
  (1020, mask_v333 V),
  (1021, mask_v336 V),
  (1022, mask_v339 V),
  (1023, mask_v342 V),
  (1024, mask_v345 V),
  (1025, mask_v347 V),
  (1027, mask_v350 V),
  (1028, mask_v353 V),
  (1029, mask_v356 V),
  (1030, mask_v359 V),
  (1031, mask_v362 V),
  (1032, mask_v365 V),
  (1033, mask_v368 V),
  (1034, mask_v370 V),
  (1036, mask_v373 V),
  (1037, mask_v376 V),
  (1038, mask_v379 V),
  (1039, mask_v382 V),
  (1040, mask_v385 V),
  (2947, V 2947),
  (2948, V 2948),
  (2949, V 2949)
]

/-- The facts at pc 394. -/
@[expose]
def mask_facts4 (V : Nat → Value) : List (Nat × Value) := [
  (1009, mask_v304 V),
  (1010, mask_v307 V),
  (1011, mask_v310 V),
  (1012, mask_v313 V),
  (1013, mask_v316 V),
  (1014, mask_v319 V),
  (1015, mask_v322 V),
  (1016, mask_v324 V),
  (1018, mask_v327 V),
  (1019, mask_v330 V),
  (1020, mask_v333 V),
  (1021, mask_v336 V),
  (1022, mask_v339 V),
  (1023, mask_v342 V),
  (1024, mask_v345 V),
  (1025, mask_v347 V),
  (1027, mask_v350 V),
  (1028, mask_v353 V),
  (1029, mask_v356 V),
  (1030, mask_v359 V),
  (1031, mask_v362 V),
  (1032, mask_v365 V),
  (1033, mask_v368 V),
  (1034, mask_v370 V),
  (1036, mask_v373 V),
  (1037, mask_v376 V),
  (1038, mask_v379 V),
  (1039, mask_v382 V),
  (1040, mask_v385 V),
  (1041, mask_v388 V),
  (1042, mask_v391 V),
  (1043, mask_v393 V)
]

@[expose]
def mask_items0 : List WindowStep := [
  .fn mask_op290 155 [1002] (coreF mask_op290 [1002]),
  .fn mask_op291 156 [1002] (coreF mask_op291 [1002]),
  .fn mask_op292 1003 [1002] (coreF mask_op292 [1002]),
  .fn ((bfeOp .s 32 1004 (.reg 1002) (.imm (8)) (.imm (8)))) 1004 [1002]
      ((fun vs => bfeW .s 32 (.reg 1002) (.imm (8)) (.imm (8)) (lk [1002] vs))),
  .fn mask_op294 157 [1004] (coreF mask_op294 [1004]),
  .fn mask_op295 158 [1003] (coreF mask_op295 [1003]),
  .fn mask_op296 1005 [1002] (coreF mask_op296 [1002]),
  .fn ((bfeOp .s 32 1006 (.reg 1002) (.imm (16)) (.imm (8)))) 1006 [1002]
      ((fun vs => bfeW .s 32 (.reg 1002) (.imm (16)) (.imm (8)) (lk [1002] vs))),
  .fn mask_op298 159 [1006] (coreF mask_op298 [1006]),
  .fn (sinkOp 32 false 160 1002) 160 [1002] (fun vs => sinkW 32 false 1002 (lk [1002] vs)),
  .fn mask_op300 1007 [1002] (coreF mask_op300 [1002]),
  .fn mask_op301 161 [1007] (coreF mask_op301 [1007]),
  .fn mask_op302 1008 [1002] (coreF mask_op302 [1002]),
  .fn mask_op303 77 [1008] (coreF mask_op303 [1008]),
  .fn mask_op304 1009 [2918, 77] (coreF mask_op304 [2918, 77]),
  .fn mask_op305 162 [156] (coreF mask_op305 [156]),
  .fn mask_op306 78 [162] (coreF mask_op306 [162]),
  .fn mask_op307 1010 [2919, 78] (coreF mask_op307 [2919, 78]),
  .fn mask_op308 163 [156] (coreF mask_op308 [156]),
  .fn mask_op309 79 [163] (coreF mask_op309 [163]),
  .fn mask_op310 1011 [2920, 79] (coreF mask_op310 [2920, 79]),
  .fn mask_op311 164 [156] (coreF mask_op311 [156]),
  .fn mask_op312 80 [164] (coreF mask_op312 [164]),
  .fn mask_op313 1012 [2921, 80] (coreF mask_op313 [2921, 80]),
  .fn mask_op314 165 [156] (coreF mask_op314 [156]),
  .fn mask_op315 81 [165] (coreF mask_op315 [165]),
  .fn mask_op316 1013 [2922, 81] (coreF mask_op316 [2922, 81]),
  .fn mask_op317 166 [156] (coreF mask_op317 [156]),
  .fn mask_op318 82 [166] (coreF mask_op318 [166]),
  .fn mask_op319 1014 [2923, 82] (coreF mask_op319 [2923, 82]),
  .fn mask_op320 167 [156] (coreF mask_op320 [156]),
  .fn mask_op321 83 [167] (coreF mask_op321 [167])
]

theorem mask_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 32 290 (mask_facts0 V) 322
      (mask_facts1 V) (windowCond (lookupD (mask_facts0 V)) mask_items0) :=
  certifiedWindow (items := mask_items0)
    (checkCodeSubpath Paths0.path_entry_66_ok 0 32)
    ⟨⟨w0SegFree 290, rule_coreCvtInt 290 rfl mask_op290 rfl rfl rfl rfl rfl⟩,
     ⟨w0SegFree 291, rule_coreCvtInt 291 rfl mask_op291 rfl rfl rfl rfl rfl⟩,
     ⟨w0SegFree 292, rule_coreShr 292 rfl rfl⟩,
     ⟨w0SegFree 293, item_core_bfe
         (w0SegFree 293)
         (noRuleW0 293 rfl) rfl rfl⟩,
     ⟨w0SegFree 294, rule_coreCvtInt 294 rfl mask_op294 rfl rfl rfl rfl rfl⟩,
     ⟨w0SegFree 295, rule_coreCvtInt 295 rfl mask_op295 rfl rfl rfl rfl rfl⟩,
     ⟨w0SegFree 296, rule_coreShr 296 rfl rfl⟩,
     ⟨w0SegFree 297, item_core_bfe
         (w0SegFree 297)
         (noRuleW0 297 rfl) rfl rfl⟩,
     ⟨w0SegFree 298, rule_coreCvtInt 298 rfl mask_op298 rfl rfl rfl rfl rfl⟩,
     ⟨w0SegFree 299, item_core_sink
         (w0SegFree 299)
         (noRuleW0 299 rfl) rfl⟩,
     ⟨w0SegFree 300, rule_coreShr 300 rfl rfl⟩,
     ⟨w0SegFree 301, rule_coreCvtInt 301 rfl mask_op301 rfl rfl rfl rfl rfl⟩,
     ⟨w0SegFree 302, rule_coreAnd 302 rfl rfl⟩,
     ⟨w0SegFree 303, rule_coreSetp 303 rfl rfl⟩,
     ⟨w0SegFree 304, rule_coreSelp 304 rfl rfl⟩,
     ⟨w0SegFree 305, rule_coreAnd 305 rfl rfl⟩,
     ⟨w0SegFree 306, rule_coreSetp 306 rfl rfl⟩,
     ⟨w0SegFree 307, rule_coreSelp 307 rfl rfl⟩,
     ⟨w0SegFree 308, rule_coreAnd 308 rfl rfl⟩,
     ⟨w0SegFree 309, rule_coreSetp 309 rfl rfl⟩,
     ⟨w0SegFree 310, rule_coreSelp 310 rfl rfl⟩,
     ⟨w0SegFree 311, rule_coreAnd 311 rfl rfl⟩,
     ⟨w0SegFree 312, rule_coreSetp 312 rfl rfl⟩,
     ⟨w0SegFree 313, rule_coreSelp 313 rfl rfl⟩,
     ⟨w0SegFree 314, rule_coreAnd 314 rfl rfl⟩,
     ⟨w0SegFree 315, rule_coreSetp 315 rfl rfl⟩,
     ⟨w0SegFree 316, rule_coreSelp 316 rfl rfl⟩,
     ⟨w0SegFree 317, rule_coreAnd 317 rfl rfl⟩,
     ⟨w0SegFree 318, rule_coreSetp 318 rfl rfl⟩,
     ⟨w0SegFree 319, rule_coreSelp 319 rfl rfl⟩,
     ⟨w0SegFree 320, rule_coreAnd 320 rfl rfl⟩,
     ⟨w0SegFree 321, rule_coreSetp 321 rfl rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def mask_items1 : List WindowStep := [
  .fn mask_op322 1015 [2924, 83] (coreF mask_op322 [2924, 83]),
  .fn mask_op323 84 [155] (coreF mask_op323 [155]),
  .fn mask_op324 1016 [2925, 84] (coreF mask_op324 [2925, 84]),
  .fn mask_op325 1017 [1003] (coreF mask_op325 [1003]),
  .fn mask_op326 85 [1017] (coreF mask_op326 [1017]),
  .fn mask_op327 1018 [2926, 85] (coreF mask_op327 [2926, 85]),
  .fn mask_op328 168 [158] (coreF mask_op328 [158]),
  .fn mask_op329 86 [168] (coreF mask_op329 [168]),
  .fn mask_op330 1019 [2927, 86] (coreF mask_op330 [2927, 86]),
  .fn mask_op331 169 [158] (coreF mask_op331 [158]),
  .fn mask_op332 87 [169] (coreF mask_op332 [169]),
  .fn mask_op333 1020 [2928, 87] (coreF mask_op333 [2928, 87]),
  .fn mask_op334 170 [158] (coreF mask_op334 [158]),
  .fn mask_op335 88 [170] (coreF mask_op335 [170]),
  .fn mask_op336 1021 [2929, 88] (coreF mask_op336 [2929, 88]),
  .fn mask_op337 171 [158] (coreF mask_op337 [158]),
  .fn mask_op338 89 [171] (coreF mask_op338 [171]),
  .fn mask_op339 1022 [2930, 89] (coreF mask_op339 [2930, 89]),
  .fn mask_op340 172 [158] (coreF mask_op340 [158]),
  .fn mask_op341 90 [172] (coreF mask_op341 [172]),
  .fn mask_op342 1023 [2931, 90] (coreF mask_op342 [2931, 90]),
  .fn mask_op343 173 [158] (coreF mask_op343 [158]),
  .fn mask_op344 91 [173] (coreF mask_op344 [173]),
  .fn mask_op345 1024 [2932, 91] (coreF mask_op345 [2932, 91]),
  .fn mask_op346 92 [157] (coreF mask_op346 [157]),
  .fn mask_op347 1025 [2933, 92] (coreF mask_op347 [2933, 92]),
  .fn mask_op348 1026 [1005] (coreF mask_op348 [1005]),
  .fn mask_op349 93 [1026] (coreF mask_op349 [1026]),
  .fn mask_op350 1027 [2934, 93] (coreF mask_op350 [2934, 93]),
  .fn mask_op351 174 [160] (coreF mask_op351 [160]),
  .fn mask_op352 94 [174] (coreF mask_op352 [174]),
  .fn mask_op353 1028 [2935, 94] (coreF mask_op353 [2935, 94])
]

theorem mask_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 32 322 (mask_facts1 V) 354
      (mask_facts2 V) (windowCond (lookupD (mask_facts1 V)) mask_items1) :=
  certifiedWindow (items := mask_items1)
    (checkCodeSubpath Paths0.path_entry_66_ok 32 32)
    ⟨⟨w0SegFree 322, rule_coreSelp 322 rfl rfl⟩,
     ⟨w0SegFree 323, rule_coreSetp 323 rfl rfl⟩,
     ⟨w0SegFree 324, rule_coreSelp 324 rfl rfl⟩,
     ⟨w0SegFree 325, rule_coreAnd 325 rfl rfl⟩,
     ⟨w0SegFree 326, rule_coreSetp 326 rfl rfl⟩,
     ⟨w0SegFree 327, rule_coreSelp 327 rfl rfl⟩,
     ⟨w0SegFree 328, rule_coreAnd 328 rfl rfl⟩,
     ⟨w0SegFree 329, rule_coreSetp 329 rfl rfl⟩,
     ⟨w0SegFree 330, rule_coreSelp 330 rfl rfl⟩,
     ⟨w0SegFree 331, rule_coreAnd 331 rfl rfl⟩,
     ⟨w0SegFree 332, rule_coreSetp 332 rfl rfl⟩,
     ⟨w0SegFree 333, rule_coreSelp 333 rfl rfl⟩,
     ⟨w0SegFree 334, rule_coreAnd 334 rfl rfl⟩,
     ⟨w0SegFree 335, rule_coreSetp 335 rfl rfl⟩,
     ⟨w0SegFree 336, rule_coreSelp 336 rfl rfl⟩,
     ⟨w0SegFree 337, rule_coreAnd 337 rfl rfl⟩,
     ⟨w0SegFree 338, rule_coreSetp 338 rfl rfl⟩,
     ⟨w0SegFree 339, rule_coreSelp 339 rfl rfl⟩,
     ⟨w0SegFree 340, rule_coreAnd 340 rfl rfl⟩,
     ⟨w0SegFree 341, rule_coreSetp 341 rfl rfl⟩,
     ⟨w0SegFree 342, rule_coreSelp 342 rfl rfl⟩,
     ⟨w0SegFree 343, rule_coreAnd 343 rfl rfl⟩,
     ⟨w0SegFree 344, rule_coreSetp 344 rfl rfl⟩,
     ⟨w0SegFree 345, rule_coreSelp 345 rfl rfl⟩,
     ⟨w0SegFree 346, rule_coreSetp 346 rfl rfl⟩,
     ⟨w0SegFree 347, rule_coreSelp 347 rfl rfl⟩,
     ⟨w0SegFree 348, rule_coreAnd 348 rfl rfl⟩,
     ⟨w0SegFree 349, rule_coreSetp 349 rfl rfl⟩,
     ⟨w0SegFree 350, rule_coreSelp 350 rfl rfl⟩,
     ⟨w0SegFree 351, rule_coreAnd 351 rfl rfl⟩,
     ⟨w0SegFree 352, rule_coreSetp 352 rfl rfl⟩,
     ⟨w0SegFree 353, rule_coreSelp 353 rfl rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def mask_items2 : List WindowStep := [
  .fn mask_op354 175 [160] (coreF mask_op354 [160]),
  .fn mask_op355 95 [175] (coreF mask_op355 [175]),
  .fn mask_op356 1029 [2936, 95] (coreF mask_op356 [2936, 95]),
  .fn mask_op357 176 [160] (coreF mask_op357 [160]),
  .fn mask_op358 96 [176] (coreF mask_op358 [176]),
  .fn mask_op359 1030 [2937, 96] (coreF mask_op359 [2937, 96]),
  .fn mask_op360 177 [160] (coreF mask_op360 [160]),
  .fn mask_op361 97 [177] (coreF mask_op361 [177]),
  .fn mask_op362 1031 [2938, 97] (coreF mask_op362 [2938, 97]),
  .fn mask_op363 178 [160] (coreF mask_op363 [160]),
  .fn mask_op364 98 [178] (coreF mask_op364 [178]),
  .fn mask_op365 1032 [2939, 98] (coreF mask_op365 [2939, 98]),
  .fn mask_op366 179 [160] (coreF mask_op366 [160]),
  .fn mask_op367 99 [179] (coreF mask_op367 [179]),
  .fn mask_op368 1033 [2940, 99] (coreF mask_op368 [2940, 99]),
  .fn mask_op369 100 [159] (coreF mask_op369 [159]),
  .fn mask_op370 1034 [2941, 100] (coreF mask_op370 [2941, 100]),
  .fn mask_op371 1035 [1007] (coreF mask_op371 [1007]),
  .fn mask_op372 101 [1035] (coreF mask_op372 [1035]),
  .fn mask_op373 1036 [2942, 101] (coreF mask_op373 [2942, 101]),
  .fn mask_op374 180 [161] (coreF mask_op374 [161]),
  .fn mask_op375 102 [180] (coreF mask_op375 [180]),
  .fn mask_op376 1037 [2943, 102] (coreF mask_op376 [2943, 102]),
  .fn mask_op377 181 [161] (coreF mask_op377 [161]),
  .fn mask_op378 103 [181] (coreF mask_op378 [181]),
  .fn mask_op379 1038 [2944, 103] (coreF mask_op379 [2944, 103]),
  .fn mask_op380 182 [161] (coreF mask_op380 [161]),
  .fn mask_op381 104 [182] (coreF mask_op381 [182]),
  .fn mask_op382 1039 [2945, 104] (coreF mask_op382 [2945, 104]),
  .fn mask_op383 183 [161] (coreF mask_op383 [161]),
  .fn mask_op384 105 [183] (coreF mask_op384 [183]),
  .fn mask_op385 1040 [2946, 105] (coreF mask_op385 [2946, 105])
]

theorem mask_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 32 354 (mask_facts2 V) 386
      (mask_facts3 V) (windowCond (lookupD (mask_facts2 V)) mask_items2) :=
  certifiedWindow (items := mask_items2)
    (checkCodeSubpath Paths0.path_entry_66_ok 64 32)
    ⟨⟨w0SegFree 354, rule_coreAnd 354 rfl rfl⟩,
     ⟨w0SegFree 355, rule_coreSetp 355 rfl rfl⟩,
     ⟨w0SegFree 356, rule_coreSelp 356 rfl rfl⟩,
     ⟨w0SegFree 357, rule_coreAnd 357 rfl rfl⟩,
     ⟨w0SegFree 358, rule_coreSetp 358 rfl rfl⟩,
     ⟨w0SegFree 359, rule_coreSelp 359 rfl rfl⟩,
     ⟨w0SegFree 360, rule_coreAnd 360 rfl rfl⟩,
     ⟨w0SegFree 361, rule_coreSetp 361 rfl rfl⟩,
     ⟨w0SegFree 362, rule_coreSelp 362 rfl rfl⟩,
     ⟨w0SegFree 363, rule_coreAnd 363 rfl rfl⟩,
     ⟨w0SegFree 364, rule_coreSetp 364 rfl rfl⟩,
     ⟨w0SegFree 365, rule_coreSelp 365 rfl rfl⟩,
     ⟨w0SegFree 366, rule_coreAnd 366 rfl rfl⟩,
     ⟨w0SegFree 367, rule_coreSetp 367 rfl rfl⟩,
     ⟨w0SegFree 368, rule_coreSelp 368 rfl rfl⟩,
     ⟨w0SegFree 369, rule_coreSetp 369 rfl rfl⟩,
     ⟨w0SegFree 370, rule_coreSelp 370 rfl rfl⟩,
     ⟨w0SegFree 371, rule_coreAnd 371 rfl rfl⟩,
     ⟨w0SegFree 372, rule_coreSetp 372 rfl rfl⟩,
     ⟨w0SegFree 373, rule_coreSelp 373 rfl rfl⟩,
     ⟨w0SegFree 374, rule_coreAnd 374 rfl rfl⟩,
     ⟨w0SegFree 375, rule_coreSetp 375 rfl rfl⟩,
     ⟨w0SegFree 376, rule_coreSelp 376 rfl rfl⟩,
     ⟨w0SegFree 377, rule_coreAnd 377 rfl rfl⟩,
     ⟨w0SegFree 378, rule_coreSetp 378 rfl rfl⟩,
     ⟨w0SegFree 379, rule_coreSelp 379 rfl rfl⟩,
     ⟨w0SegFree 380, rule_coreAnd 380 rfl rfl⟩,
     ⟨w0SegFree 381, rule_coreSetp 381 rfl rfl⟩,
     ⟨w0SegFree 382, rule_coreSelp 382 rfl rfl⟩,
     ⟨w0SegFree 383, rule_coreAnd 383 rfl rfl⟩,
     ⟨w0SegFree 384, rule_coreSetp 384 rfl rfl⟩,
     ⟨w0SegFree 385, rule_coreSelp 385 rfl rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def mask_items3 : List WindowStep := [
  .fn mask_op386 184 [161] (coreF mask_op386 [161]),
  .fn mask_op387 106 [184] (coreF mask_op387 [184]),
  .fn mask_op388 1041 [2947, 106] (coreF mask_op388 [2947, 106]),
  .fn mask_op389 185 [161] (coreF mask_op389 [161]),
  .fn mask_op390 107 [185] (coreF mask_op390 [185]),
  .fn mask_op391 1042 [2948, 107] (coreF mask_op391 [2948, 107]),
  .fn mask_op392 108 [1002] (coreF mask_op392 [1002]),
  .fn mask_op393 1043 [2949, 108] (coreF mask_op393 [2949, 108])
]

theorem mask_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 8 386 (mask_facts3 V) 394
      (mask_facts4 V) (windowCond (lookupD (mask_facts3 V)) mask_items3) :=
  certifiedWindow (items := mask_items3)
    (checkCodeSubpath Paths0.path_entry_66_ok 96 8)
    ⟨⟨w0SegFree 386, rule_coreAnd 386 rfl rfl⟩,
     ⟨w0SegFree 387, rule_coreSetp 387 rfl rfl⟩,
     ⟨w0SegFree 388, rule_coreSelp 388 rfl rfl⟩,
     ⟨w0SegFree 389, rule_coreAnd 389 rfl rfl⟩,
     ⟨w0SegFree 390, rule_coreSetp 390 rfl rfl⟩,
     ⟨w0SegFree 391, rule_coreSelp 391 rfl rfl⟩,
     ⟨w0SegFree 392, rule_coreSetp 392 rfl rfl⟩,
     ⟨w0SegFree 393, rule_coreSelp 393 rfl rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-- The condition of `mask`: each piece's outcomes are no fault. -/
@[expose]
def mask_cond (V : Nat → Value) : Prop :=
  (((windowCond (lookupD (mask_facts0 V)) mask_items0) ∧
    (windowCond (lookupD (mask_facts1 V)) mask_items1)) ∧
      (windowCond (lookupD (mask_facts2 V)) mask_items2)) ∧
    (windowCond (lookupD (mask_facts3 V)) mask_items3)

theorem mask_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 104 290 (mask_facts0 V) 394
      (mask_facts4 V) (mask_cond V) :=
  (((mask_piece0 L g V).comp (mask_piece1 L g V)).comp (mask_piece2 L g V)).comp (mask_piece3 L g V)

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

end

end

section

-- domain: consistent
public section

/-! # Core's value of the valid-mask chain's integer instructions

The mask chain (pcs 290–393) turns the mask word `n` (a 32-bit word,
"reads as") into the masked high-half score words. Each instruction's value (`coreF` of its
decoded form, with `okVal`) on the values the chain has: the halfwords and shifted words of `n`
(`w0m_v291`, ...), the sign bytes (`cvt.s8`, `bfe.s32`, `sinkW`), the single-bit tests (`and`,
`setp`) and the selects. The bit lemmas turn the tests into `Nat.testBit` of `n`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

set_option linter.unusedSimpArgs false

/-- `cvt.u16.u32`. -/
@[expose]
def w0mCvtU16 (dd a : Nat) : Op :=
  .cvt { dst := .int .u 16, src := .int .u 32, d := dd, srcs := [.reg a] }

/-- `cvt.s8.s32` with a 16-bit sign extension. -/
@[expose]
def w0mCvtS8 (dd a : Nat) : Op :=
  .cvt { dst := .int .s 8, src := .int .s 32, d := dd, ext := MemExt.sign 16, srcs := [.reg a] }

/-- The 16-bit sign extension of a byte. -/
@[expose]
def w0mSx (z : Nat) : Nat := if z < 128 then z else z + 65280

theorem w0m_cvt_u16 {dd a y : Nat} :
    coreF (w0mCvtU16 dd a) [a] [.bits 32 (BitVec.ofNat 64 y)] =
      .ok (.bits 16 (BitVec.ofNat 64 (y % 65536))) := by
  simp [w0mCvtU16, coreF, coreW, lk, cvtW, oVal, oBits, truncBits, DType.width, pure,
    Except.pure, bind, Except.bind]

theorem w0m_cvt_s8 {dd a y : Nat} :
    coreF (w0mCvtS8 dd a) [a] [.bits 32 (BitVec.ofNat 64 y)] =
      .ok (.bits 16 (BitVec.ofNat 64 (w0mSx (y % 256)))) := by
  simp [w0mCvtS8, w0mSx, coreF, coreW, lk, cvtW, oVal, oBits, truncBits, DType.width, pure,
    Except.pure, bind, Except.bind, MemExt.extendBits, cvtIntBits, intOf, intBits, intSat,
    toSigned]
  congr 1
  split_ifs <;> omega

theorem w0m_shr {dd a y kn : Nat} {k : Int} (hkn : k = (kn : Int)) (hy : y < 2 ^ 32)
    (hk : kn < 32) :
    coreF (.int ⟨.shr, .int .u 32, false, [some dd], [.reg a, .imm k]⟩) [a]
      [.bits 32 (BitVec.ofNat 64 y)] = .ok (.bits 32 (BitVec.ofNat 64 (y / 2 ^ kn))) := by
  subst hkn
  simp [coreF, coreW, lk, oBits, truncBits, DType.width, DType.kind?, pure, Except.pure, bind,
    Except.bind]
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
    Nat.mod_eq_of_lt (by omega : y < 4294967296), Nat.mod_eq_of_lt (by omega : kn < 4294967296)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hd : y / 2 ^ kn ≤ y := Nat.div_le_self _ _
  rw [Nat.mod_eq_of_lt (by omega : y < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : kn < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : y / 2 ^ kn < 18446744073709551616)]

theorem w0m_bitsFrom_congr {w : Nat} {f g : Nat → Bool} (h : ∀ i < w, f i = g i) :
    bitsFrom w f = bitsFrom w g := by
  unfold bitsFrom
  have : ∀ l : List Nat, (∀ j ∈ l, f j = g j) →
      l.foldr (fun j acc => if f j then acc + 2 ^ j else acc) 0 =
        l.foldr (fun j acc => if g j then acc + 2 ^ j else acc) 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl
      simp only [List.foldr_cons]
      rw [ih (fun j hj => hl j (List.mem_cons_of_mem a hj)), hl a List.mem_cons_self]
  exact this _ fun j hj => h j (List.mem_range.mp hj)

set_option maxRecDepth 100000 in
theorem w0m_bitsFrom_byte : ∀ b < 256,
    bitsFrom 32 (fun i => if i < 8 then b.testBit i else b.testBit 7) =
      if b < 128 then b else b + 4294967040 := by
  decide

/-- `bfe.s32 d, a, p, 8`: the sign-extended byte at bit `p`. -/
theorem w0m_bfe {a y p : Nat} (hy : y < 2 ^ 32) (hp : p + 8 ≤ 32) :
    bfeW .s 32 (.reg a) (.imm (p : Int)) (.imm 8) (lk [a] [.bits 32 (BitVec.ofNat 64 y)]) =
      .ok (.bits 32 (BitVec.ofNat 64 (if y / 2 ^ p % 256 < 128 then y / 2 ^ p % 256
        else y / 2 ^ p % 256 + 4294967040))) := by
  simp [bfeW, lk, oBits, truncBits, DType.width, pure, Except.pure, bind, Except.bind, bfeBits]
  rw [Nat.mod_eq_of_lt (by omega : p < 256), Nat.mod_eq_of_lt (by omega : y < 4294967296)]
  have hb : y / 2 ^ p % 256 < 256 := Nat.mod_lt _ (by norm_num)
  rw [← w0m_bitsFrom_byte _ hb]
  congr 1
  apply w0m_bitsFrom_congr
  intro i hi
  rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  have hp' : p % 256 = p := by omega
  by_cases h8 : i < 8
  · have hc : p + i ≤ 31 := by omega
    simp [h8, hp', hc, show i + p = p + i by omega]
    rw [Nat.mod_eq_of_lt (by omega : y < 18446744073709551616)]
  · simp [h8, hp']
    rw [Nat.mod_eq_of_lt (by omega : y < 18446744073709551616),
      show min (p + 7) 31 = 7 + p by omega]

theorem w0m_and_imm {dd a w y kn : Nat} {k : Int} (hkn : k = (kn : Int)) (hw : w = 16 ∨ w = 32)
    (hy : y < 2 ^ w) (hk : kn < 2 ^ w) :
    coreF (.int ⟨.and, .int .b w, false, [some dd], [.reg a, .imm k]⟩) [a]
      [.bits w (BitVec.ofNat 64 y)] = .ok (.bits w (BitVec.ofNat 64 (y &&& kn))) := by
  subst hkn
  rcases hw with rfl | rfl
  · simp [coreF, coreW, lk, logicW, oBits, truncBits, DType.width, pure, Except.pure, bind,
      Except.bind]
    rw [Nat.mod_eq_of_lt (by omega : y < 65536), Nat.mod_eq_of_lt (by omega : kn < 65536)]
  · simp [coreF, coreW, lk, logicW, oBits, truncBits, DType.width, pure, Except.pure, bind,
      Except.bind]
    rw [Nat.mod_eq_of_lt (by omega : y < 4294967296),
      Nat.mod_eq_of_lt (by omega : kn < 4294967296)]

theorem w0m_setp_eq0 {dd a w y : Nat} (hw : w = 16 ∨ w = 32) (hy : y < 2 ^ w) :
    coreF (.int ⟨.setp .eq none, .int .b w, false, [some dd], [.reg a, .imm 0]⟩) [a]
      [.bits w (BitVec.ofNat 64 y)] = .ok (.pred (decide (y = 0))) := by
  rcases hw with rfl | rfl <;>
  · simp [coreF, coreW, lk, oBits, truncBits, DType.width, pure, Except.pure, bind, Except.bind,
      PTX.compare, DType.kind?]
    omega

theorem w0m_setp_ne0 {dd a y : Nat} (hy : y < 2 ^ 32) :
    coreF (.int ⟨.setp .ne none, .int .b 32, false, [some dd], [.reg a, .imm 0]⟩) [a]
      [.bits 32 (BitVec.ofNat 64 y)] = .ok (.pred (decide (y ≠ 0))) := by
  simp [coreF, coreW, lk, oBits, truncBits, DType.width, pure, Except.pure, bind, Except.bind,
    PTX.compare, DType.kind?]
  omega

theorem w0m_setp_gt16 {dd a y : Nat} (hy : y < 2 ^ 16) :
    coreF (.int ⟨.setp .gt none, .int .s 16, false, [some dd], [.reg a, .imm (-1)]⟩) [a]
      [.bits 16 (BitVec.ofNat 64 y)] = .ok (.pred (decide (y < 2 ^ 15))) := by
  simp [coreF, coreW, lk, oBits, truncBits, DType.width, pure, Except.pure, bind, Except.bind,
    PTX.compare, DType.kind?, toSigned]
  split_ifs <;> omega

theorem w0m_setp_gt32 {dd a y : Nat} (hy : y < 2 ^ 32) :
    coreF (.int ⟨.setp .gt none, .int .s 32, false, [some dd], [.reg a, .imm (-1)]⟩) [a]
      [.bits 32 (BitVec.ofNat 64 y)] = .ok (.pred (decide (y < 2 ^ 31))) := by
  simp [coreF, coreW, lk, oBits, truncBits, DType.width, pure, Except.pure, bind, Except.bind,
    PTX.compare, DType.kind?, toSigned]
  split_ifs <;> omega

theorem w0m_selp_hi {dd a p : Nat} (hap : a ≠ p) (v : Value) (hv : v.bytes = 4) (q : Bool) :
    coreF (.int ⟨.selp, .int .b 32, false, [some dd], [.reg a, .imm (-8388608), .reg p]⟩) [a, p]
      [v, .pred q] = .ok (if q then v else w0NegInf) := by
  have e : (p == a) = false := by simpa using hap.symm
  cases q <;> simp [coreF, coreW, lk, oVal, oBits, List.lookup, e, hv, truncBits, DType.width,
    Value.bytes, w0NegInf, pure, Except.pure, bind, Except.bind]

theorem w0m_selp_lo {dd a p : Nat} (hap : a ≠ p) (v : Value) (hv : v.bytes = 4) (q : Bool) :
    coreF (.int ⟨.selp, .int .b 32, false, [some dd], [.imm (-8388608), .reg a, .reg p]⟩) [a, p]
      [v, .pred q] = .ok (if q then w0NegInf else v) := by
  have e : (p == a) = false := by simpa using hap.symm
  cases q <;> simp [coreF, coreW, lk, oVal, oBits, List.lookup, e, hv, truncBits, DType.width,
    Value.bytes, w0NegInf, pure, Except.pure, bind, Except.bind]

/-! ### The bit tests -/

theorem w0m_and_pow (y b : Nat) : y &&& 2 ^ b = 0 ↔ ¬ y.testBit b = true := by
  constructor
  · intro h hb
    have := congrArg (fun z => z.testBit b) h
    simp [Nat.testBit_and, hb] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : b = i
    · subst hi; simp [h]
    · simp [hi]

theorem w0m_bitA {y k n : Nat} (hy : y = n / 2 ^ k) : y &&& 1 ≠ 0 ↔ n.testBit k = true := by
  subst hy
  have h := w0m_and_pow (n / 2 ^ k) 0
  simp only [pow_zero, Nat.testBit_div_two_pow, Nat.zero_add] at h
  rw [Ne, h]; simp

theorem w0m_bitB {y k b n : Nat} (hy : y = n / 2 ^ k % 65536) (hb : b < 16) :
    y &&& 2 ^ b = 0 ↔ ¬ n.testBit (k + b) = true := by
  subst hy
  rw [w0m_and_pow, show (65536 : Nat) = 2 ^ 16 by norm_num, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.add_comm b k]
  simp [hb]

theorem w0m_bitC {k n : Nat} :
    w0mSx (n / 2 ^ k % 256) < 2 ^ 15 ↔ ¬ n.testBit (k + 7) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  simp only [w0mSx, decide_eq_true_eq]
  split_ifs <;> omega

theorem w0m_bitD {n : Nat} (hn : n < 2 ^ 32) : n < 2 ^ 31 ↔ ¬ n.testBit 31 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  omega

theorem w0m_sel {c : Prop} [Decidable c] {d : Bool} (h : c ↔ d = true) (x y : Value) :
    (if decide c = true then x else y) = if d = true then x else y := by
  simp [h]

theorem w0m_sel' {c : Prop} [Decidable c] {d : Bool} (h : c ↔ ¬ d = true) (x y : Value) :
    (if decide c = true then x else y) = if d = true then y else x := by
  by_cases hd : d = true <;> simp [h, hd]

/-! ### The four kinds of columns

A column of the mask chain tests one bit of the word: the lowest bit of a byte (`and.b32`,
`setp.ne`, `selp`), bits 1-6 (`and.b16`, `setp.eq`, `selp`), the top bit of a byte (`cvt.s8`,
`setp.gt.s16`) and bit 31 (`setp.gt.s32`). -/

theorem w0m_okVal (d : Value) (x : Value) : okVal d (.ok x) = x := rfl

theorem w0m_ok_sel_hi {d3 a p : Nat} (hap : a ≠ p) (v : Value) (hv : v.bytes = 4) (q : Bool) :
    okVal (.bits 32 0) (coreF (.int ⟨.selp, .int .b 32, false, [some d3],
      [.reg a, .imm (-8388608), .reg p]⟩) [a, p] [v, .pred q]) =
      if q then v else w0NegInf := by
  rw [w0m_selp_hi hap v hv q]; rfl

theorem w0m_ok_sel_lo {d3 a p : Nat} (hap : a ≠ p) (v : Value) (hv : v.bytes = 4) (q : Bool) :
    okVal (.bits 32 0) (coreF (.int ⟨.selp, .int .b 32, false, [some d3],
      [.imm (-8388608), .reg a, .reg p]⟩) [a, p] [v, .pred q]) =
      if q then w0NegInf else v := by
  rw [w0m_selp_lo hap v hv q]; rfl

theorem w0m_colA {d1 d2 d3 a1 a2 a p n : Nat} {src v : Value} (hn : n < 2 ^ 32) {k : Nat}
    (hs : src = .bits 32 (BitVec.ofNat 64 (n / 2 ^ k))) (hap : a ≠ p) (hv : v.bytes = 4) :
    okVal (.bits 32 0) (coreF (.int ⟨.selp, .int .b 32, false, [some d3],
      [.reg a, .imm (-8388608), .reg p]⟩) [a, p] [v,
      okVal (.bits 32 0) (coreF (.int ⟨.setp .ne none, .int .b 32, false, [some d2],
        [.reg a2, .imm 0]⟩) [a2] [okVal (.bits 32 0) (coreF (.int ⟨.and, .int .b 32, false,
        [some d1], [.reg a1, .imm 1]⟩) [a1] [src])])]) =
      if n.testBit k = true then v else w0NegInf := by
  have hy : n / 2 ^ k < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hn
  subst hs
  rw [w0m_and_imm (k := 1) (kn := 1) rfl (by simp) hy (by norm_num)]
  simp only [w0m_okVal]
  rw [w0m_setp_ne0 (lt_of_le_of_lt Nat.and_le_right (by norm_num))]
  simp only [w0m_okVal]
  rw [w0m_ok_sel_hi hap v hv]
  exact w0m_sel (w0m_bitA rfl) _ _

theorem w0m_colB {d1 d2 d3 a1 a2 a p n : Nat} {src v : Value} {k b : Nat}
    {km : Int} (hkm : km = ((2 ^ b : Nat) : Int)) (hb : b < 16)
    (hs : src = .bits 16 (BitVec.ofNat 64 (n / 2 ^ k % 65536))) (hap : a ≠ p)
    (hv : v.bytes = 4) :
    okVal (.bits 32 0) (coreF (.int ⟨.selp, .int .b 32, false, [some d3],
      [.imm (-8388608), .reg a, .reg p]⟩) [a, p] [v,
      okVal (.bits 32 0) (coreF (.int ⟨.setp .eq none, .int .b 16, false, [some d2],
        [.reg a2, .imm 0]⟩) [a2] [okVal (.bits 32 0) (coreF (.int ⟨.and, .int .b 16, false,
        [some d1], [.reg a1, .imm km]⟩) [a1] [src])])]) =
      if n.testBit (k + b) = true then v else w0NegInf := by
  have hy : n / 2 ^ k % 65536 < 2 ^ 16 := by omega
  subst hs
  rw [w0m_and_imm hkm (by simp) hy (Nat.pow_lt_pow_right (by norm_num) hb)]
  simp only [w0m_okVal]
  rw [w0m_setp_eq0 (by simp) (lt_of_le_of_lt Nat.and_le_left hy)]
  simp only [w0m_okVal]
  rw [w0m_ok_sel_lo hap v hv]
  exact w0m_sel' (w0m_bitB rfl hb) _ _

theorem w0m_colC {d2 d3 a2 a p n : Nat} {src v : Value} {k : Nat}
    (hs : src = .bits 16 (BitVec.ofNat 64 (w0mSx (n / 2 ^ k % 256)))) (hap : a ≠ p)
    (hv : v.bytes = 4) :
    okVal (.bits 32 0) (coreF (.int ⟨.selp, .int .b 32, false, [some d3],
      [.imm (-8388608), .reg a, .reg p]⟩) [a, p] [v,
      okVal (.bits 32 0) (coreF (.int ⟨.setp .gt none, .int .s 16, false, [some d2],
        [.reg a2, .imm (-1)]⟩) [a2] [src])]) =
      if n.testBit (k + 7) = true then v else w0NegInf := by
  subst hs
  rw [w0m_setp_gt16 (by unfold w0mSx; split_ifs <;> omega)]
  simp only [w0m_okVal]
  rw [w0m_ok_sel_lo hap v hv]
  exact w0m_sel' w0m_bitC _ _

theorem w0m_colD {d2 d3 a2 a p n : Nat} {src v : Value} (hn : n < 2 ^ 32)
    (hs : src = .bits 32 (BitVec.ofNat 64 n)) (hap : a ≠ p) (hv : v.bytes = 4) :
    okVal (.bits 32 0) (coreF (.int ⟨.selp, .int .b 32, false, [some d3],
      [.imm (-8388608), .reg a, .reg p]⟩) [a, p] [v,
      okVal (.bits 32 0) (coreF (.int ⟨.setp .gt none, .int .s 32, false, [some d2],
        [.reg a2, .imm (-1)]⟩) [a2] [src])]) =
      if n.testBit 31 = true then v else w0NegInf := by
  subst hs
  rw [w0m_setp_gt32 hn]
  simp only [w0m_okVal]
  rw [w0m_ok_sel_lo hap v hv]
  exact w0m_sel' (w0m_bitD hn) _ _

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end
