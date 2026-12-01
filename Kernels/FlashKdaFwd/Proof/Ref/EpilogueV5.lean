-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Cert.Paths7
import Kernels.FlashKdaFwd.Proof.Cert.Regs
import Kernels.FlashKdaFwd.Proof.Ref.EpilogueTransitions
import Lemmas.V5.Step.Combinators
import Tactics.KernelRfl

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
open PTX PTX.Kernels.FlashKdaFwd.Proof.Thread PTX.V5.Cert
open PTX.Flow.Arith32

variable {L : Launch} {g : Nat} {d0 : D}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

private theorem advance {s s' : Site} {ins : Instr}
    (hcode : kernel.code[s.pc]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : ins.guard = none)
    (htmpl : ∀ t, V5.Step.tmplCont (eventTmpl Assumptions.all L g t ins.op) = some (PTX.next t))
    (hpc : s.pc + 1 = s'.pc) (hsub : s.sub = s'.sub) (hacc : s.acc = s'.acc)
    (hlive : live s'.pc = live s.pc)
    (hnext : ∀ e, Thread.next L g ⟨s, w, p, x⟩ e = some (some ⟨s', w, p, x⟩)) :
    (siteMachine (codeFrom L g d0)).StepAt ⟨s, w, p, x⟩ := by
  refine V5.Step.stepAt_advance (C := siteMachine (codeFrom L g d0))
    (path := []) (d' := ⟨s', w, p, x⟩) hcode hloc ?_ rfl (fun {t} _ _ => htmpl t) ?_
  · rw [hguard]
    trivial
  · intro t e hat _ _
    obtain ⟨hp, hs, ha, hf, hr⟩ := hat
    refine ⟨hnext e, PTX.next t, rfl, ⟨?_, hs.trans hsub, ha.trans hacc, hf, ?_⟩, trivial⟩
    · exact (congrArg (· + 1) hp).trans hpc
    · change PTX.Proof.Holds t.regs (facts ⟨s', w, p, x⟩)
      have he : facts ⟨s', w, p, x⟩ = facts ⟨s, w, p, x⟩ :=
        congrArg (fun regs => regs.map fun r => (r, valueOf ⟨s', w, p, x⟩ r)) hlive
      rwa [he]

/-- The final proxy fence publishes the shared stores before the CTA barrier. -/
theorem fence_step :
    (siteMachine (codeFrom L g d0)).StepAt ⟨.fenceProxy 3, w, p, x⟩ :=
  advance (s' := .bar 8) Shard7.code_fence_6 rfl rfl (fun _ => rfl)
    rfl rfl rfl (by kernel_rfl) (fun _ => rfl)

private abbrev mapParamReg : Nat := 2260
private abbrev mapParam : Value := .ptr 64 false (.param (paramName 9)) 0
private abbrev beforeStoreWarp : Nat := 81
private abbrev nonLeader : Nat := 78
private abbrev skipFinalStore : Nat := 82

private def entryRegs (L : Launch) (g : Nat) (R : Nat → Option Value) : Nat → Option Value :=
  let stride := r32 (paramBits L 13)
  let cx := sreg ((L.ctaidOf (g / L.block)).get .x)
  let cy := sreg ((L.ctaidOf (g / L.block)).get .y)
  let base := sreg L.sharedBase
  let writes : List (Nat × Value) :=
    [(2055, .bits 32 (i32 0)), (2054, .bits 32 (addi base 32768)), (2089, .bits 32 base),
      (Regs.reg_bulkCopy_244_addr, .ptr 64 true (.param (paramName 9)) 0),
      (2056, .bits 32 (mad32 stride cx cy)),
      (2088, .bits 32 cy), (2087, .bits 32 cx), (2095, .bits 32 stride)]
  writes.foldr (fun (r, v) R' => Function.update R' r (some v)) R

private theorem exec_entry {L : Launch} {g : Nat} (hL : Launched L)
    (R : Nat → Option Value) (cf : Option Bool) :
    let R' := toRegsOver [(mapParamReg, mapParam)] R
    execPath Assumptions.all L g Paths7.path_bar_8_fall_to_bulkCopy_244
      ⟨Paths7.pc_path_bar_8_fall_to_bulkCopy_244, R', cf, 0, [], none⟩ =
      some ⟨Shard7.pc_bulkCopy_244, entryRegs L g R', cf, 0, [], none⟩ := by
  dsimp only
  let R' := toRegsOver [(mapParamReg, mapParam)] R
  refine execPath_step (t1 := ⟨3779, Function.update R' 2095
    (some (.bits 32 (r32 (paramBits L 13)))), cf, 0, [], none⟩) rfl ?_ ?_
  · refine execInstr_unguarded rfl rfl ?_
    change (match L.params (paramName 13) with
      | some v => Except.ok (⟨3779, Function.update R' 2095 (some (.bits 32 (r32 v))),
          cf, 0, [], none⟩ : TState)
      | none => Except.error Fault.badParam) = _
    rw [hL.p13]
  · rfl

private def branchRegs (b₁ b₂ : Bool) (R : Nat → Option Value) : Nat → Option Value :=
  toRegsOver [(beforeStoreWarp, .pred b₁), (nonLeader, .pred b₂)] R

private theorem exec_branch (L : Launch) (g : Nat) (R : Nat → Option Value)
    (cf : Option Bool) (b₁ b₂ : Bool) :
    let R' := branchRegs b₁ b₂ R
    execPath Assumptions.all L g Paths7.path_bar_8_branch
      ⟨Shard7.pc_bar_8 + 1, R', cf, 0, [], none⟩ =
      some ⟨if b₁ || b₂ then Shard7.pc_bar_9 else Paths7.pc_path_bar_8_fall_to_bulkCopy_244,
        Function.update R' skipFinalStore (some (.pred (b₁ || b₂))), cf, 0, [], none⟩ := by
  cases b₁ <;> cases b₂ <;> rfl

/-- The epilogue barrier branches to the final store sequence for its issuing thread. -/
theorem store_barrier_step (hL : Launched L) :
    (siteMachine (codeFrom L g d0)).StepAt ⟨.bar 8, w, p, x⟩ := by
  let d : D := ⟨.bar 8, w, p, x⟩
  refine V5.Step.stepAt_of_event_path (C := siteMachine (codeFrom L g d0)) (d := d)
    (M := fun t => .bar 0 (PTX.next t) none .sync) Shard7.code_bar_8 rfl trivial
    (fun _ _ => rfl) ?_
  intro t e u ht _ hf
  have hu : u = PTX.next t := Option.some.inj hf.2
  subst u
  obtain ⟨hp, hs, ha, hgood, hr⟩ := ht
  have hstate : PTX.next t = ⟨(Shard7.pc_bar_8 + 1), t.regs, t.cf, 0, [], none⟩ := by
    have h : t = ⟨Shard7.pc_bar_8, t.regs, t.cf, 0, [], none⟩ := by
      cases t
      congr
    exact congrArg PTX.next h
  have h81 : t.regs beforeStoreWarp = some (.pred (p beforeStoreWarp)) :=
    PTX.Proof.holds_lookup hr rfl
  have h78 : t.regs nonLeader = some (.pred (p nonLeader)) := PTX.Proof.holds_lookup hr rfl
  have hsource : branchRegs (p beforeStoreWarp) (p nonLeader) t.regs = t.regs :=
    toRegsOver_eq_of_holds ⟨h81, h78, trivial⟩
  have hbranch := exec_branch L g t.regs t.cf (p beforeStoreWarp) (p nonLeader)
  dsimp only at hbranch
  rw [hsource, ← hstate] at hbranch
  cases hpick : (p beforeStoreWarp || p nonLeader) with
  | true =>
    let t' : TState :=
      ⟨Shard7.pc_bar_9, Function.update t.regs skipFinalStore (some (.pred true)),
        t.cf, 0, [], none⟩
    refine V5.Step.Post.lands (d' := (⟨.bar 9, w, p, x⟩ : D)) ?_ Paths7.path_bar_8_branch_ok
      ⟨t', ?_, ⟨rfl, rfl, rfl, rfl, ?_⟩, trivial⟩
    · change some (some (after_bar_8 L g d)) = _
      simp only [after_bar_8, d, hpick, ↓reduceIte]
    · simpa only [hpick, ↓reduceIte] using hbranch
    · exact trivial
  | false =>
    let d' := tail_3778 L g d
    let R := Function.update t.regs skipFinalStore (some (.pred false))
    have hptr : t.regs mapParamReg = some (mapParam) :=
      PTX.Proof.holds_lookup hr rfl
    have hptr' : R mapParamReg = some (mapParam) := hptr
    have hsource' : toRegsOver [(mapParamReg, mapParam)] R = R :=
      toRegsOver_eq_of_holds ⟨hptr', trivial⟩
    have hent := exec_entry (g := g) hL R t.cf
    dsimp only at hent
    rw [hsource'] at hent
    refine V5.Step.Post.lands (d' := d') ?_
      (V5.Step.checkCodeTable_append Paths7.path_bar_8_branch_ok
        Paths7.path_bar_8_fall_to_bulkCopy_244_ok)
      ⟨⟨Shard7.pc_bulkCopy_244, entryRegs L g R, t.cf, 0, [], none⟩, ?_,
        ⟨rfl, rfl, rfl, rfl, ?_⟩, trivial⟩
    · change some (some (after_bar_8 L g d)) = _
      simp only [after_bar_8, d, hpick, Bool.false_eq_true, ↓reduceIte, d']
    · rw [execPath_append, hbranch, hpick]
      exact hent
    · change PTX.Proof.Holds (entryRegs L g R) (facts d')
      change PTX.Proof.Holds _ ((live d'.site.pc).map fun r => (r, valueOf d' r))
      have hl : live d'.site.pc = [2054, 2055, 2056, 2089, Regs.reg_bulkCopy_244_addr] := by
        kernel_rfl
      rw [hl]
      simp only [List.map_cons, List.map_nil, PTX.Proof.holds_cons, PTX.Proof.holds_nil, and_true]
      repeat' constructor

private theorem store_site {ins : Instr} {d d' : D} {path : List (Nat × Instr)}
    {map : Opnd} {coords : List Opnd} {src : Nat} {off : Int}
    (hcode : kernel.code[d.site.pc]? = some ins)
    (hop : ins.op = .cpTensorStore map coords src off none .tile none)
    (hguard : ins.guard = none) (hpath : checkCodeTable kernel path)
    (hnext : ∀ e, Thread.next L g d e = some (some d'))
    (hland : ∀ t, (codeFrom L g d0).AtD d t →
      V5.Step.Lands (siteMachine (codeFrom L g d0)) path d' (PTX.next t)) :
    (siteMachine (codeFrom L g d0)).StepAt d := by
  refine V5.Step.stepAt_next (C := siteMachine (codeFrom L g d0)) (d' := d') hcode
    (by rw [hop]; rfl) (by rw [hguard]; trivial) hpath ?_ ?_
  · intro t e u _ _ hf
    rw [hop] at hf
    cases hs : tensorStoreSpec L g t map coords src off none .tile none with
    | error f =>
      simp only [eventTmpl, tensorStoreTmpl, hs, bind, Except.bind, ofExec, Fires] at hf
      cases hf.2
    | ok result =>
      rcases result with ⟨a, s⟩
      simp only [eventTmpl, tensorStoreTmpl, hs, bind, Except.bind, ofExec,
        pure, Except.pure, Fires] at hf
      exact Option.some.inj hf.2
  · intro t e ht _ _
    exact ⟨hnext e, hland t ht⟩

private theorem lands_store_path {d d' : D} {path : List (Nat × Instr)}
    {writeRegs : (Nat → Option Value) → (Nat → Option Value)}
    (hd : d.site.sub = 0) (ha : d.site.acc = [])
    (hd' : d'.site.sub = 0) (ha' : d'.site.acc = [])
    (hbase : (facts d).lookup 2089 = some (.bits 32 (w 2089)))
    (heval : ∀ (R : Nat → Option Value) (cf : Option Bool),
      let R' := toRegsOver [(2089, .bits 32 (w 2089))] R
      execPath Assumptions.all L g path ⟨d.site.pc + 1, R', cf, 0, [], none⟩ =
        some ⟨d'.site.pc, writeRegs R', cf, 0, [], none⟩)
    (hframe : ∀ R, PTX.Proof.Holds R (facts d) → PTX.Proof.Holds (writeRegs R) (facts d'))
    (t : TState) (hat : (codeFrom L g d0).AtD d t) :
    V5.Step.Lands (siteMachine (codeFrom L g d0)) path d' (PTX.next t) := by
  obtain ⟨hp, hs, hc, hf, hr⟩ := hat
  have hbase' := PTX.Proof.holds_lookup hr hbase
  have hregs : toRegsOver [(2089, .bits 32 (w 2089))] t.regs = t.regs :=
    toRegsOver_eq_of_holds ⟨hbase', trivial⟩
  refine ⟨⟨d'.site.pc, writeRegs t.regs, t.cf, 0, [], none⟩, ?_,
    ⟨rfl, hd'.symm, ha'.symm, rfl, hframe t.regs hr⟩, trivial⟩
  have hstate : t = ⟨d.site.pc, t.regs, t.cf, 0, [], none⟩ := by
    cases t with
    | mk pc regs cf sub acc fault =>
      change pc = d.site.pc at hp
      change sub = d.site.sub at hs
      change acc = d.site.acc at hc
      change fault = none at hf
      rw [hd] at hs
      rw [ha] at hc
      subst pc sub acc fault
      rfl
  rw [show PTX.next t = ⟨d.site.pc + 1, t.regs, t.cf, 0, [], none⟩ from
    congrArg PTX.next hstate]
  simpa only [hregs] using heval t.regs t.cf

-- After each issue the path writes the next shared address and tensor coordinate.
local macro "store_pair " code:term:max path:term:max successor:term:max w:ident
    dst:num offset:num coord:num column:num keys:term : tactic => `(tactic| (
  refine store_site (d' := $successor) $code rfl rfl $path (fun _ => rfl) ?_
  refine lands_store_path (w := $w)
    (writeRegs := fun R =>
      Function.update (Function.update R $dst (some (.bits 32 (addi ($w 2089) $offset))))
        $coord (some (.bits 32 (i32 $column)))) rfl rfl rfl rfl rfl (fun _ _ => rfl) ?_
  intro R hr
  change PTX.Proof.Holds _ ((live ($successor).site.pc).map fun r => (r, valueOf $successor r))
  rw [show live ($successor).site.pc = $keys from by kernel_rfl]
  simp only [List.map_cons, List.map_nil, PTX.Proof.holds_cons, PTX.Proof.holds_nil, and_true]
  repeat' constructor
  all_goals refine PTX.Proof.holds_lookup hr ?_ <;> rfl))

/-- Each of the sixteen epilogue tensor stores reaches the next issue or the bulk commit. -/
theorem tensor_store_step (j : Fin 16) :
    (siteMachine (codeFrom L g d0)).StepAt
      ⟨.tensorCopy ⟨242 + j.val, by omega⟩, w, p, x⟩ := by
  fin_cases j
  · store_pair Shard7.code_bulkCopy_244
      Paths7.path_bulkCopy_244_to_bulkCopy_245_ok
      (after_tensorCopy_242 L g ⟨.tensorCopy 242, w, p, x⟩) w
      2057 36864 2058 8 [2055, 2056, 2057, 2058, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_245
      Paths7.path_bulkCopy_245_to_bulkCopy_246_ok
      (after_tensorCopy_243 L g ⟨.tensorCopy 243, w, p, x⟩) w
      2059 40960 2060 16 [2055, 2056, 2059, 2060, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_246
      Paths7.path_bulkCopy_246_to_bulkCopy_247_ok
      (after_tensorCopy_244 L g ⟨.tensorCopy 244, w, p, x⟩) w
      2061 45056 2062 24 [2055, 2056, 2061, 2062, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_247
      Paths7.path_bulkCopy_247_to_bulkCopy_248_ok
      (after_tensorCopy_245 L g ⟨.tensorCopy 245, w, p, x⟩) w
      2063 49152 2064 32 [2055, 2056, 2063, 2064, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_248
      Paths7.path_bulkCopy_248_to_bulkCopy_249_ok
      (after_tensorCopy_246 L g ⟨.tensorCopy 246, w, p, x⟩) w
      2065 53248 2066 40 [2055, 2056, 2065, 2066, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_249
      Paths7.path_bulkCopy_249_to_bulkCopy_250_ok
      (after_tensorCopy_247 L g ⟨.tensorCopy 247, w, p, x⟩) w
      2067 57344 2068 48 [2055, 2056, 2067, 2068, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_250
      Paths7.path_bulkCopy_250_to_bulkCopy_251_ok
      (after_tensorCopy_248 L g ⟨.tensorCopy 248, w, p, x⟩) w
      2069 61440 2070 56 [2055, 2056, 2069, 2070, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_251
      Paths7.path_bulkCopy_251_to_bulkCopy_252_ok
      (after_tensorCopy_249 L g ⟨.tensorCopy 249, w, p, x⟩) w
      2071 65536 2072 64 [2055, 2056, 2071, 2072, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_252
      Paths7.path_bulkCopy_252_to_bulkCopy_253_ok
      (after_tensorCopy_250 L g ⟨.tensorCopy 250, w, p, x⟩) w
      2073 69632 2074 72 [2055, 2056, 2073, 2074, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_253
      Paths7.path_bulkCopy_253_to_bulkCopy_254_ok
      (after_tensorCopy_251 L g ⟨.tensorCopy 251, w, p, x⟩) w
      2075 73728 2076 80 [2055, 2056, 2075, 2076, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_254
      Paths7.path_bulkCopy_254_to_bulkCopy_255_ok
      (after_tensorCopy_252 L g ⟨.tensorCopy 252, w, p, x⟩) w
      2077 77824 2078 88 [2055, 2056, 2077, 2078, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_255
      Paths7.path_bulkCopy_255_to_bulkCopy_256_ok
      (after_tensorCopy_253 L g ⟨.tensorCopy 253, w, p, x⟩) w
      2079 81920 2080 96 [2055, 2056, 2079, 2080, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_256
      Paths7.path_bulkCopy_256_to_bulkCopy_257_ok
      (after_tensorCopy_254 L g ⟨.tensorCopy 254, w, p, x⟩) w
      2081 86016 2082 104 [2055, 2056, 2081, 2082, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_257
      Paths7.path_bulkCopy_257_to_bulkCopy_258_ok
      (after_tensorCopy_255 L g ⟨.tensorCopy 255, w, p, x⟩) w
      2083 90112 2084 112 [2055, 2056, 2083, 2084, 2089, 3410]
  · store_pair Shard7.code_bulkCopy_258
      Paths7.path_bulkCopy_258_to_bulkCopy_259_ok
      (after_tensorCopy_256 L g ⟨.tensorCopy 256, w, p, x⟩) w
      2085 94208 2086 120 [2055, 2056, 2085, 2086, 3410]
  · refine store_site (d' := ⟨.bulkCommit 1, w, p, x⟩) (path := [])
      Shard7.code_bulkCopy_259 rfl rfl rfl (fun _ => rfl) ?_
    intro t hat
    obtain ⟨hp, hs, ha, hf, _⟩ := hat
    refine ⟨PTX.next t, rfl, ⟨congrArg (· + 1) hp, hs, ha, hf, ?_⟩, trivial⟩
    change PTX.Proof.Holds t.regs (facts ⟨.bulkCommit 1, w, p, x⟩)
    exact trivial

/-- The last bulk commit immediately reaches its wait. -/
theorem bulk_commit_step :
    (siteMachine (codeFrom L g d0)).StepAt ⟨.bulkCommit 1, w, p, x⟩ :=
  advance (s' := .bulkWait 1) Shard7.code_bulkCopy_260 rfl rfl (fun _ => rfl)
    rfl rfl rfl (by kernel_rfl) (fun _ => rfl)

/-- The final bulk wait advances to the CTA barrier. -/
theorem bulk_wait_step :
    (siteMachine (codeFrom L g d0)).StepAt ⟨.bulkWait 1, w, p, x⟩ :=
  advance (s' := .bar 9) Shard7.code_bulkCopy_261 rfl rfl (fun _ => rfl)
    rfl rfl rfl (by kernel_rfl) (fun _ => rfl)

/-- The last CTA barrier advances to the return. -/
theorem final_bar_step :
    (siteMachine (codeFrom L g d0)).StepAt ⟨.bar 9, w, p, x⟩ :=
  advance (s' := .exit 0) Shard7.code_bar_9 rfl rfl (fun _ => rfl)
    rfl rfl rfl (by kernel_rfl) (fun _ => rfl)

/-- The return at the end of the epilogue terminates the thread. -/
theorem exit_step (L : Launch) (g : Nat) (d0 : D) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    (siteMachine (codeFrom L g d0)).StepAt ⟨.exit 0, w, p, x⟩ :=
  V5.Step.stepAt_exit (C := siteMachine (codeFrom L g d0)) Shard7.code_exit_0
    (.inl rfl) trivial

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
