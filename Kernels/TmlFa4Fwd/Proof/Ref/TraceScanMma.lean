-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMmaIssue
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMmaRef
import Kernels.TmlFa4Fwd.Proof.Ref.MmaV5
import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
import Lemmas.V5.Domain.WarpUniform

public section

/-! # The MMA warp's collective schedule (`Ref/TraceScanMma.lean`)

The closed-form collective schedule of the MMA warp (warp 12) for `Ref/TraceSched.lean`:

* `mmaColl p L g n` / `mmaTotal p L g`: the startup's three shuffles, the Q-descriptor broadcast
  (`Mma.Site.bcast`, ordinal 3), the scheduler's first pass (`passColl … false`), and, if the
  first pass picks a tile (`picks`), the pipeline's broadcasts (`Mma.Site.sh k`, `pipeColl`) and
  the second pass (`passColl … true`). The pipeline has `nLoop` loop rounds, from the tile's K/V
  blocks (`mmaBlocks`: `Mma.blocks` at the reference choice of the first pass and the tile's
  used-K length);
* `mmaColl_warp`, `mmaColl_start`, `three_le_mmaTotal` (for `TraceScan.schedOf`);
* `barRow`: the MMA warp's CTA-barrier events after the startup's are `bar.sync 2, 416`;
* `pi`: the MMA warp's scan steps are the output warp's (`sim_*`), so its scan's reference values
  are `TraceScan.Fits` of `pi d`, shifted by `off` (the Q broadcast, the pipeline's broadcasts);
  `MFits` adds the pipeline's tile (`blocks_eq`) and `sh_op` its broadcasts' operands;
* `inv` (by `Thread.lift`): `MFits` and the pipeline's reference invariant `TraceMma.Ref`
  (`ref_step`, its broadcasts' operands from the schedule: `recv_bcast`, `recv_sh`), and from it
  **`roleLedger`**, `keepsAtR` and **`mmaRecv`** (the `MmaRecv` premise of `TraceMma.mmaFacts`,
  CR-WP3-3), for the launch's cu_q words (`InputWords`) and used-K words (`UsedKWords`);
* the polls' rounds (`PQ`, carried by `inv`: `pollRound` at a poll's position from the place and
  stage 0's P-full polls), and from them **`pollRow`** (the closed form `pollR`) and
  **`pollOrd`** (a lane in an earlier round of a loop poll has made fewer shuffles). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceScanMma
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX.Kernels.TmlFa4Fwd.Proof.TraceMma (shapeDestructR)

noncomputable section

/-! ## The closed forms -/

section Defs
variable (p : Params) (L : Launch)

/-- The first pass's reference choice of CTA `c`: its round, ballot and chosen request. -/
abbrev endR1 (c : Nat) : Nat := endR p c false
abbrev bal1 (c : Nat) : BitVec 64 := balv p c false (endR1 p c)
abbrev chosen1 (c : Nat) : BitVec 64 := chosenV p c false (endR1 p c) (bal1 p c)

/-- The MMA warp's scheduler state at the chosen request (the fields its blocks read). -/
@[expose] def schedAt (c : Nat) : Mma.SchedD :=
  { tot := T p false (endR1 p c), gx := gxv p c false (endR1 p c),
    cur := curv p c false (endR1 p c), bal := bal1 p c, pv := pvv p false (endR1 p c) (bal1 p c),
    nt := ntv p false (endR1 p c) (bal1 p c), c0 := qv p (chosen1 p c),
    c1 := qv p (addi (chosen1 p c) 1) }

/-- The MMA warp's words at the chosen tile: the scheduler state and the used-K length. -/
@[expose] def vAt (c : Nat) : Mma.V := { sc := schedAt p c, ukw := Mma.ukv p (chosen1 p c) }

/-- The tile's K/V blocks, as the MMA warp computes them (a signed 32-bit word). -/
@[expose] def mmaBlocks (g : Nat) : Int := Mma.Bs p L g (vAt p (g / L.block))

/-- The pipeline's loop rounds: all blocks but the last, none with fewer than two blocks. -/
@[expose] def nLoop (g : Nat) : Nat :=
  if mmaBlocks p L g < 2 then 0 else (mmaBlocks p L g - 1).toNat

/-- The pipeline's broadcasts: three before the loop, six per loop round, five in the tail. -/
@[expose] def pipeLen (g : Nat) : Nat := 3 + 6 * nLoop p L g + 5

/-- The ring slot word of K/V ring use `n`. -/
abbrev slotW (n : Nat) : BitVec 64 := Mma.iw (n % 3)

/-- The operand of the pipeline's broadcast `o`. -/
@[expose] def pipeOp (g o : Nat) : BitVec 64 :=
  if o < 3 then
    [Mma.shSrc L {} 0, i32 0, i32 128].getD o 0
  else if o - 3 < 6 * nLoop p L g then
    let r := (o - 3) / 6
    [i32 64, Mma.slotDesc L (slotW (2 * r + 1)) 67108864, i32 256,
      Mma.slotDesc L (slotW (2 * r + 2)) 65536, i32 192, i32 384].getD ((o - 3) % 6) 0
  else
    let r := nLoop p L g
    [i32 64, Mma.slotDesc L (slotW (2 * r + 1)) 67108864, i32 256, i32 192,
      i32 384].getD (o - 3 - 6 * nLoop p L g) 0

/-- **The MMA warp's collective schedule.** -/
@[expose] def mmaColl (g n : Nat) : Coll :=
  let c := g / L.block
  let n1 := 4 + passLen p c false
  if n < 3 then .shfl (Thread.vOf L g n)
  else if n = 3 then .shfl (.bits 32 (TraceMma.qx L))
  else if n < n1 then passColl p c false (laneOf L g) (n - 4)
  else if n - n1 < pipeLen p L g then .shfl (.bits 32 (pipeOp p L g (n - n1)))
  else passColl p c true (laneOf L g) (n - n1 - pipeLen p L g)

/-- The MMA warp's collectives before it exits. -/
@[expose] def mmaTotal (g : Nat) : Nat :=
  4 + passLen p (g / L.block) false +
    if picks p (g / L.block) then pipeLen p L g + passLen p (g / L.block) true else 0

end Defs

variable {p : Params} {L : Launch} {g : Nat}

theorem mmaBlocks_warp {g h : Nat} (hc : g / L.block = h / L.block) :
    mmaBlocks p L g = mmaBlocks p L h := by
  unfold mmaBlocks Mma.Bs Mma.blocks Mma.coords Mma.ctaW
  rw [hc]

theorem pipeLen_warp {g h : Nat} (hc : g / L.block = h / L.block) :
    pipeLen p L g = pipeLen p L h := by
  unfold pipeLen nLoop; rw [mmaBlocks_warp hc]

/-- **The MMA warp's schedule is uniform on a warp.** -/
theorem mmaColl_warp {g h : Nat} (hw : SameWarp L g h) :
    mmaTotal p L g = mmaTotal p L h ∧
      ∀ n, (mmaColl p L g n).isShfl = (mmaColl p L h n).isShfl := by
  have hc : g / L.block = h / L.block := hw.1.2.2
  have hl := pipeLen_warp (p := p) hc
  refine ⟨by simp only [mmaTotal, hc, hl], fun n => ?_⟩
  unfold mmaColl
  simp only [hc, hl]
  split_ifs
  all_goals first
    | simp only [Coll.isShfl]; done
    | exact passColl_isShfl _ _ _ _

/-- The MMA warp's first three collectives are the startup's shuffles. -/
theorem mmaColl_start {j : Nat} (hj : j < 3) : mmaColl p L g j = .shfl (Thread.vOf L g j) := by
  simp [mmaColl, hj]

theorem three_le_mmaTotal : 3 ≤ mmaTotal p L g := by unfold mmaTotal; omega

/-! ## The MMA warp's barriers -/

section Bar
variable {m : Mem0} {X : Execution}
open Thread

/-- The startup part's hand-off state is never a resting state. -/
private theorem not_enter {g k : Nat} (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inl .enter⟩))) : False := by
  have := lift (R := roleCtl p L) (i := .mma) (fun d _ => d ≠ .inl .enter)
    (fun _ _ _ _ _ _ => by simp [SiteMachine.enter, Mma.S, Mma.Start.exit])
    (fun k d e d' _ _ _ hn => by
      rcases d with s | ⟨u, d⟩
      · change ((Mma.S p L g).next s e).map _ = _ at hn
        cases s <;> simp only [Mma.S, Option.map_some, Option.map_none, reduceCtorEq,
          Option.some.injEq] at hn <;> subst hn <;>
          (try split) <;> simp [SiteMachine.enter, Mma.Start.exit]
      · change (Mma.succ p L g d e).map _ = _ at hn
        rcases hx : Mma.succ p L g d e with _ | _ | d1 <;> rw [hx] at hn <;>
          simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hn
        subst hn; simp) k _ hk hσ
  exact this rfl

/-- **A CTA-barrier event of the MMA warp's role is `bar.sync 2, 416`.** -/
theorem mma_bar_kind (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} {d : (roleCtl p L g .mma).D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, d⟩))) {pc id : Nat}
    {cnt : Option Nat} {md : BarMode} (he : X.get (g, k) = some ⟨pc, .bar id cnt md⟩) :
    id = 2 ∧ cnt = some 416 ∧ md = .sync := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he (fun f h => by cases h) hσ
  rcases d with s | ⟨u, d⟩
  · have hx : s.exit = none := by
      cases s
      · rfl
      · rfl
      · rfl
      · exact (not_enter hk.le hσ).elim
    rcases TraceMma.start_event hp hat hc hf hx with ⟨-, _, h⟩ | ⟨-, h⟩ | ⟨-, _, h⟩ <;>
      simp at h
  · have hev := Mma.shape hp hat hc hf
    cases hs : d.site <;> simp [Mma.Ev, hs] at hev <;> simp_all

/-- **The MMA warp's barrier schedule**: after the startup's `bar.sync 0`, every CTA-barrier
event of the MMA role is `bar.sync 2, 416`. -/
theorem barRow (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {S : CollSched L} {B : Nat → Nat → Nat → Kind}
    (hB : ∀ c n, 1 ≤ n → B c 12 n = .bar 2 (some 416) .sync) : Facts.BarRow p L X S B .mma := by
  intro g k e hg hq _ he hb
  obtain ⟨hr, d, hσ⟩ := hq
  have hw : Thread.warp L g = 12 := by
    unfold Role.ofWarp at hr; split_ifs at hr; omega
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp [Iface.isBarEv] at hb
  rename_i id cnt md
  obtain ⟨rfl, rfl, rfl⟩ := mma_bar_kind hp hX hσ he
  obtain ⟨j, hj, pc0, hj0⟩ := bar0_before hp hX he hσ
  have h1 : 1 ≤ (Iface.pre X g k).countP Iface.isBarEv := by
    refine Nat.succ_le_of_lt (List.countP_pos_iff.mpr
      ⟨⟨pc0, .bar Iface.barStart none .sync⟩, ?_, rfl⟩)
    exact List.mem_iff_getElem?.mpr ⟨j, by
      change ((X.tr g).take k)[j]? = _
      rw [List.getElem?_take]; simp only [hj, ↓reduceIte]; exact hj0⟩
  rw [hw, hB _ _ h1]

end Bar

/-! ## The MMA warp's scan against the output warp's -/

/-- The output warp's site a site of the MMA warp's scan corresponds to. -/
@[expose] def piS : Mma.Site → Epilogue.Site
  | .word k => .word k
  | .down k => .down k
  | .up k j => .up k j
  | .total k => .total k
  | .vote l => .vote l
  | .pre l => .pre l
  | .tiles l => .tiles l
  | .q0 => .q0
  | .q1 => .q1
  | .relinq l | .bar2 l | .dealloc l | .exit l => .exit l
  | .bar1 | .ldAlloc | .bcast => .start
  | _ => .ready 0

/-- The output warp's state an MMA state corresponds to (its scheduler fields). -/
@[expose] def pi (d : Mma.D) : Epilogue.D :=
  { site := piS d.site, w := d.v.sc.w, dn := d.v.sc.dn, tl := d.v.sc.tl, u1 := d.v.sc.u1,
    u2 := d.v.sc.u2, u4 := d.v.sc.u4, u8 := d.v.sc.u8, u16 := d.v.sc.u16, tot := d.v.sc.tot,
    grp := d.v.sc.grp, acc := d.v.sc.acc, gx := d.v.sc.gx, cur := d.v.sc.cur, bal := d.v.sc.bal,
    pv := d.v.sc.pv, nt := d.v.sc.nt, c0 := d.v.sc.c0, c1 := d.v.sc.c1 }

@[simp] theorem pi_w (d : Mma.D) : (pi d).w = d.v.sc.w := rfl
@[simp] theorem pi_dn (d : Mma.D) : (pi d).dn = d.v.sc.dn := rfl
@[simp] theorem pi_tl (d : Mma.D) : (pi d).tl = d.v.sc.tl := rfl
@[simp] theorem pi_u1 (d : Mma.D) : (pi d).u1 = d.v.sc.u1 := rfl
@[simp] theorem pi_u2 (d : Mma.D) : (pi d).u2 = d.v.sc.u2 := rfl
@[simp] theorem pi_u4 (d : Mma.D) : (pi d).u4 = d.v.sc.u4 := rfl
@[simp] theorem pi_u8 (d : Mma.D) : (pi d).u8 = d.v.sc.u8 := rfl
@[simp] theorem pi_u16 (d : Mma.D) : (pi d).u16 = d.v.sc.u16 := rfl
@[simp] theorem pi_tot (d : Mma.D) : (pi d).tot = d.v.sc.tot := rfl
@[simp] theorem pi_grp (d : Mma.D) : (pi d).grp = d.v.sc.grp := rfl
@[simp] theorem pi_acc (d : Mma.D) : (pi d).acc = d.v.sc.acc := rfl
@[simp] theorem pi_gx (d : Mma.D) : (pi d).gx = d.v.sc.gx := rfl
@[simp] theorem pi_cur (d : Mma.D) : (pi d).cur = d.v.sc.cur := rfl
@[simp] theorem pi_bal (d : Mma.D) : (pi d).bal = d.v.sc.bal := rfl
@[simp] theorem pi_pv (d : Mma.D) : (pi d).pv = d.v.sc.pv := rfl
@[simp] theorem pi_nt (d : Mma.D) : (pi d).nt = d.v.sc.nt := rfl
@[simp] theorem pi_c0 (d : Mma.D) : (pi d).c0 = d.v.sc.c0 := rfl
@[simp] theorem pi_c1 (d : Mma.D) : (pi d).c1 = d.v.sc.c1 := rfl
@[simp] theorem pi_site (d : Mma.D) : (pi d).site = piS d.site := rfl


theorem scanLate_eq (k : Epilogue.Scan) : Mma.scanLate k = k.late := by cases k <;> rfl

theorem pi_scanExit (late : Bool) (d : Mma.D) (gx cur : BitVec 64) :
    pi (Mma.scanExit p late d gx cur) = Epilogue.scanExit p late (pi d) gx cur := by
  have hb : Mma.batchOf p late = Epilogue.batchOf p late := rfl
  unfold Mma.scanExit Epilogue.scanExit
  rw [hb]
  split_ifs <;> rfl

theorem pi_loopHead (late : Bool) (d : Mma.D) (grp acc : BitVec 64) :
    pi (Mma.loopHead p L g late d grp acc) = Epilogue.loopHead p L g late (pi d) grp acc := by
  have hb : Mma.batchOf p late = Epilogue.batchOf p late := rfl
  unfold Mma.loopHead Epilogue.loopHead
  rw [hb]
  split_ifs
  · exact pi_scanExit ..
  · cases late <;> rfl
  · cases late <;> rfl

theorem headsW_eq : Mma.headsW p = Epilogue.headsW p := rfl
theorem ctaW_eq : Mma.ctaW L g = Epilogue.ctaW L g := rfl
theorem batchOf_eq (l : Bool) : Mma.batchOf p l = Epilogue.batchOf p l := rfl
theorem paramW_eq (n : Nat) : Mma.paramW n = Epilogue.paramW n := rfl

theorem coords_div (d : Mma.D) :
    (Mma.coords p L g d.v.sc).n1 = (Epilogue.coords p L g (pi d)).n1 ∧
    (Mma.coords p L g d.v.sc).d1 = (Epilogue.coords p L g (pi d)).d1 ∧
    (Mma.coords p L g d.v.sc).n2 = (Epilogue.coords p L g (pi d)).n2 ∧
    (Mma.coords p L g d.v.sc).d2 = (Epilogue.coords p L g (pi d)).d2 := ⟨rfl, rfl, rfl, rfl⟩

theorem pi_afterTotal (k : Epilogue.Scan) (d : Mma.D) (x : BitVec 64) :
    pi (Mma.afterTotal p L g k d x) = Epilogue.afterTotal p L g k (pi d) x := by
  cases k <;> simp only [Mma.afterTotal, Epilogue.afterTotal] <;> rw [apply_ite pi] <;>
    refine if_congr Iff.rfl ?_ ?_ <;>
    first | (rw [pi_scanExit]; rfl) | (rw [pi_loopHead]; rfl)

theorem pi_afterTiles (d : Mma.D) (x : BitVec 64) :
    (Mma.afterTiles p L g d x).map pi = Epilogue.afterTiles p L g (pi d) x := by
  unfold Mma.afterTiles Epilogue.afterTiles
  dsimp only
  rw [apply_ite (Option.map pi)]
  refine if_congr Iff.rfl ?_ rfl
  rw [apply_ite (Option.map pi)]
  refine if_congr Iff.rfl ?_ rfl
  rw [Option.map_some, apply_ite pi]
  exact congrArg some (if_congr Iff.rfl rfl rfl)

theorem w32_map {x : Value} {f : BitVec 64 → Mma.D}
    {d' : Mma.D} (h : Mma.word32 x f = some (some d')) :
    Epilogue.word32 x (fun y => pi (f y)) = some (some (pi d')) := by
  unfold Mma.word32 at h; unfold Epilogue.word32
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · cases h

theorem sim_word {d d' : Mma.D} {e : Event} {k : Epilogue.Scan} (hs : d.site = .word k)
    (hn : Mma.succ p L g d e = some (some d')) :
    Epilogue.succ p L g (pi d) e = some (some (pi d')) := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
  simp only [Epilogue.succ, pi_site, piS]
  split at hn
  · rename_i h; simp only [h]; exact w32_map hn
  · cases hn

theorem sim_down {d d' : Mma.D} {e : Event} {k : Epilogue.Scan} (hs : d.site = .down k)
    (hn : Mma.succ p L g d e = some (some d')) :
    Epilogue.succ p L g (pi d) e = some (some (pi d')) := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
  simp only [Epilogue.succ, pi_site, piS]
  rw [← w32_map hn]
  congr 1

theorem sim_up {d d' : Mma.D} {e : Event} {k : Epilogue.Scan} {j : Fin 5} (hs : d.site = .up k j)
    (hn : Mma.succ p L g d e = some (some d')) :
    Epilogue.succ p L g (pi d) e = some (some (pi d')) := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
  simp only [Epilogue.succ, pi_site, piS]
  rw [← w32_map hn]
  congr 1; funext x
  fin_cases j <;> rfl

theorem sim_total {d d' : Mma.D} {e : Event} {k : Epilogue.Scan} (hs : d.site = .total k)
    (hn : Mma.succ p L g d e = some (some d')) :
    Epilogue.succ p L g (pi d) e = some (some (pi d')) := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
  simp only [Epilogue.succ, pi_site, piS]
  rw [← w32_map hn]
  congr 1; funext x
  exact (pi_afterTotal k _ x).symm

theorem sim_vote {d d' : Mma.D} {e : Event} {l : Bool} (hs : d.site = .vote l)
    (hn : Mma.succ p L g d e = some (some d')) :
    Epilogue.succ p L g (pi d) e = some (some (pi d')) := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq, Option.some.injEq] at hn
  subst hn
  simp only [Epilogue.succ, pi_site, piS, Option.some.injEq]
  rw [apply_ite pi]
  exact if_congr Iff.rfl rfl rfl

theorem sim_pre {d d' : Mma.D} {e : Event} {l : Bool} (hs : d.site = .pre l)
    (hn : Mma.succ p L g d e = some (some d')) :
    Epilogue.succ p L g (pi d) e = some (some (pi d')) := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
  simp only [Epilogue.succ, pi_site, piS]
  rw [← w32_map hn]
  congr 1; funext x
  cases l <;> rfl

theorem sim_tiles {d d' : Mma.D} {e : Event} {l : Bool} (hs : d.site = .tiles l)
    (hn : Mma.succ p L g d e = some (some d')) :
    Epilogue.succ p L g (pi d) e = some (some (pi d')) := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
  simp only [Epilogue.succ, pi_site, piS]
  rename_i md a b c r o
  obtain ⟨w, x, rfl⟩ : ∃ w x, r = .bits w x := by
    cases r <;> first | exact ⟨_, _, rfl⟩ | simp at hn
  by_cases hw : w = 32
  · subst hw
    cases l
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Option.some.injEq,
        exists_eq_right] at hn ⊢
      rw [← pi_afterTiles, hn]; rfl
    · simp only [↓reduceIte, Option.some.injEq] at hn ⊢
      subst hn; rfl
  · simp [hw] at hn


/-! ## The reference values of an MMA state -/

section Fits
variable (p L g)

/-- The collectives of an MMA state before its pass's: the startup's, the Q broadcast and, in the
pipeline, its broadcasts so far; in the second pass, all the pipeline's. -/
@[expose] def off (d : Mma.D) : Nat :=
  1 + if d.site.late then pipeLen p L g else if d.site.pipe then d.v.ps else 0

/-- **The reference values of an MMA state** at its shuffle and ballot counts: the startup's
counts before the scan, else the output warp's reference values of its scheduler state, shifted
by `off`, and in the pipeline the tile's used-K length. -/
@[expose] def MFits (d : Mma.D) (ns nv : Nat) : Prop :=
  if d.site.early then ns = 3 ∧ nv = 0
  else ∃ ns', ns = ns' + off p L g d ∧ TraceScan.Fits p L g (pi d) ns' nv ∧
    (d.site.pipe → d.v.ukw = Mma.ukv p (Mma.chosen d.v.sc))

/-- The offset of pass `late`'s collectives. -/
abbrev offL (late : Bool) : Nat := 1 + if late then pipeLen p L g else 0

end Fits

section Pos
variable {m : Mem0}

theorem offL_warp {h : Nat} {late : Bool} (hc : h / L.block = g / L.block) :
    offL p L h late = offL p L g late := by
  simp only [offL, pipeLen_warp (p := p) hc]

/-- **The MMA warp's collective at a pass position.** -/
theorem mmaColl_pass (hp : Pre p L m) {c n0 v0 h o : Nat} {late : Bool}
    (hP : PassStart p c late n0 v0) (hc : h / L.block = c) (ho : o < passLen p c late) :
    n0 + v0 + o + offL p L h late < mmaTotal p L h ∧
      mmaColl p L h (n0 + v0 + o + offL p L h late) = passColl p c late (laneOf L h) o := by
  obtain ⟨h1, h2⟩ := passStart_pos hp hP
  subst hc
  cases late
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
    refine ⟨by unfold mmaTotal; simp only [offL, Bool.false_eq_true, ↓reduceIte]; omega, ?_⟩
    simp only [mmaColl, offL, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> first | omega | (congr 1; omega)
  · simp only [↓reduceIte] at h1
    have hk := h2 rfl
    refine ⟨by unfold mmaTotal; simp only [offL, hk, ↓reduceIte]; omega, ?_⟩
    simp only [mmaColl, offL, ↓reduceIte]
    split_ifs <;> first | omega | (congr 1; omega)

/-- The collectives of a scan round's steps. -/
theorem mcolls_round (hp : Pre p L m) {c n0 v0 r j : Nat} {late : Bool}
    (hP : PassStart p c late n0 v0) (hR : Reached p c late r) (hj : j < 7) :
    ∀ h, h / L.block = c → n0 + v0 + (7 * r + j) + offL p L h late < mmaTotal p L h ∧
      mmaColl p L h (n0 + v0 + (7 * r + j) + offL p L h late) =
        roundColl p late r j (laneOf L h) := by
  intro h hc
  obtain ⟨h1, h2⟩ := passColl_round (l := laneOf L h) hp hR hj
  obtain ⟨h3, h4⟩ := mmaColl_pass hp hP hc h1
  exact ⟨h3, h4.trans h2⟩

end Pos


/-! ## What the events of the MMA warp's scan return -/

section Expect
variable {m : Mem0} {X : Execution} {S : CollSched L}

theorem wordAddr_eq {d : Mma.D} {k : Epilogue.Scan} (hs : d.site = .word k) :
    Mma.wordAddr p L g d.v.sc k = Epilogue.rdAddr p L g (pi d) := by
  obtain ⟨s, v⟩ := d
  simp only at hs; subst hs
  cases k <;> rfl

theorem reqAddr_q0 {d : Mma.D} (hs : d.site = .q0) :
    Mma.reqAddr p d.v d.site = Epilogue.rdAddr p L g (pi d) := by
  obtain ⟨s, v⟩ := d
  simp only at hs; subst hs; rfl

theorem reqAddr_q1 {d : Mma.D} (hs : d.site = .q1) :
    Mma.reqAddr p d.v d.site = Epilogue.rdAddr p L g (pi d) := by
  obtain ⟨s, v⟩ := d
  simp only at hs; subst hs; rfl

theorem partialAt_pi (d : Mma.D) (j : Nat) :
    Mma.partialAt L g d.v.sc j = Epilogue.partialAt L g (pi d) j := rfl

theorem prefixD_pi (d : Mma.D) : Mma.prefixD L g d.v.sc = Epilogue.prefixD L g (pi d) := rfl

theorem votePred_pi (d : Mma.D) : Mma.votePred p L g d.v.sc = Epilogue.votePred p L g (pi d) :=
  rfl

/-- The MMA warp follows `mmaColl`. -/
abbrev MmaSched (p : Params) (L : Launch) (S : CollSched L) : Prop :=
  Follows L S .mma (mmaColl p L) (mmaTotal p L)

/-- **What every event of the MMA warp's scan returns is what the reference says**, from the
schedule (`RecvBefore`) and the launch words (`InputWords`). -/
theorem mexpect (hp : Pre p L m) (hI : InputWords p X) (hS : MmaSched p L S)
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .mma) {k ns nv : Nat} {d : Mma.D}
    {e : Event} (he : X.get (g, k) = some e) (hF : TraceScan.Fits p L g (pi d) ns nv)
    (hn : colls X g k = ns + nv + offL p L g d.site.late) (hev : Mma.Ev p L g d e)
    (hrb : isColl e = true → RecvBefore L X S g (k + 1)) :
    Expect p L g (pi d) ns e := by
  have hb := batch_lt hp
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  have hoff : ∀ h, h / L.block = g / L.block → ∀ l, offL p L h l = offL p L g l :=
    fun h hc l => offL_warp hc
  obtain ⟨pc, kind⟩ := e
  cases hs : d.site with
  | word k' =>
    simp only [Mma.Ev, hs] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩ <;> subst hk <;> simp only [Expect, pi_site, hs, piS]
    intro r n0 v0 hP hR hns
    simp only [TraceScan.Fits, pi_site, hs, piS] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', -, hL, hrd⟩ := hF
    obtain ⟨rfl, -⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    have hidx := reqN_le hp hl hrd
    have hs' : (pi d).site = .word k' := by simp [hs, piS]
    rw [wordAddr_eq hs, rdAddr_eq hp hs' hR hL hrd] at he
    rw [req_W hp _ r hl]
    exact read_word hp hI hidx he
  | q0 | q1 =>
    obtain ⟨R, bal, hC⟩ : ∃ R bal, ChosenVals p (g / L.block) R bal (pi d) ns nv := by
      simp only [TraceScan.Fits, pi_site, hs, piS] at hF
      first | exact hF | (obtain ⟨R, bal, h, -⟩ := hF; exact ⟨R, bal, h⟩)
    obtain ⟨i, hi, hib⟩ := chosen_W hp hC
    simp only [Mma.Ev, hs] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩ <;> subst hk <;> simp only [Expect, pi_site, hs, piS]
    · first
        | (have haddr : (Mma.reqAddr p d.v d.site).toNat = p.cuQBase + 4 * i := by
            rw [reqAddr_q0 (L := L) (g := g) hs]
            simp only [Epilogue.rdAddr, pi_site, hs, piS, hi]
            exact addrS_toNat0 hp (by omega)
           rw [hs] at haddr
           rw [haddr] at he
           rw [hi]
           exact read_word hp hI (by omega) he)
        | (have haddr : (Mma.reqAddr p d.v d.site).toNat = p.cuQBase + 4 * (i + 1) := by
            rw [reqAddr_q1 (L := L) (g := g) hs]
            simp only [Epilogue.rdAddr, pi_site, hs, piS, hi]
            exact addrS_toNat4 hp hib
           rw [hs] at haddr
           rw [haddr] at he
           rw [hi, addi1_W (by omega)]
           exact read_word hp hI hib he)
  | down k' =>
    simp only [Mma.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, pi_site, hs, piS]
    intro r n0 v0 hP hR hns
    simp only [TraceScan.Fits, pi_site, hs, piS] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    simp only [hs, Mma.Site.late] at hn
    have hpos : colls X g k = n0 + v0 + (7 * r + 0) + offL p L g (Mma.scanLate k') := by omega
    have := recv_shfl hp hS hg hr (hrb rfl) he (f := fun l => .bits 32 (wv p k'.late r l))
      (fun h hc => by
        rw [hpos, scanLate_eq, ← hoff h hc]
        have := mcolls_round hp hP hR.1 (j := 0) (by decide) h hc
        simpa [roundColl] using this)
    rw [this, shflSource_down_one]
    simp only [dnv]
    split <;> split <;> first | rfl | omega
  | up k' j =>
    simp only [Mma.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, pi_site, hs, piS]
    intro r n0 v0 hP hR hns
    simp only [TraceScan.Fits, pi_site, hs, piS] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    simp only [hs, Mma.Site.late] at hn
    have hpos : colls X g k = n0 + v0 + (7 * r + (j.val + 1)) +
        offL p L g (Mma.scanLate k') := by omega
    have := recv_shfl hp hS hg hr (hrb rfl) he
      (f := fun l => .bits 32 (psum p k'.late r j.val l))
      (fun h hc => by
        rw [hpos, scanLate_eq, ← hoff h hc]
        have := mcolls_round hp hP hR.1 (j := j.val + 1) (by omega) h hc
        simpa [roundColl] using this)
    rw [this]
    have hj : 2 ^ j.val < 32 := by have := j.isLt; interval_cases (j.val) <;> decide
    rw [shflSource_up hj]
    simp only [upSrc]
    split <;> rfl
  | total k' =>
    simp only [Mma.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, pi_site, hs, piS]
    intro r n0 v0 hP hR hns
    simp only [TraceScan.Fits, pi_site, hs, piS] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    simp only [hs, Mma.Site.late] at hn
    have hpos : colls X g k = n0 + v0 + (7 * r + 6) + offL p L g (Mma.scanLate k') := by omega
    have := recv_shfl hp hS hg hr (hrb rfl) he (f := fun l => .bits 32 (psum p k'.late r 5 l))
      (fun h hc => by
        rw [hpos, scanLate_eq, ← hoff h hc]
        have := mcolls_round hp hP hR.1 (j := 6) (by omega) h hc
        simpa [roundColl] using this)
    rw [this, shflSource_idx31]
    rfl
  | vote late =>
    simp only [Mma.Ev, hs] at hev
    obtain ⟨bv, hk⟩ := hev
    subst hk
    simp only [Expect, pi_site, hs, piS]
    intro R n0 v0 hP hE hns
    simp only [TraceScan.Fits, pi_site, hs, piS] at hF
    obtain ⟨R', n0', v0', hP', hEV, hns', hnv', -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl := hE.unique hEV.1
    simp only [hs, Mma.Site.late] at hn
    have hpos : colls X g k = n0 + v0 + 7 * (R + 1) + offL p L g late := by omega
    exact recv_vote hp hS hg hr (hrb rfl) he (f := predv p (g / L.block) late R) (fun h hc => by
      rw [hpos, ← hoff h hc]
      obtain ⟨h1, h2⟩ := passColl_vote (l := laneOf L h) hp hE hEV.2.2.2.2
      obtain ⟨h3, h4⟩ := mmaColl_pass hp hP hc h1
      exact ⟨h3, h4.trans h2⟩)
  | pre late =>
    simp only [Mma.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, pi_site, hs, piS]
    intro R n0 v0 hP hE hns
    simp only [TraceScan.Fits, pi_site, hs, piS] at hF
    obtain ⟨R', n0', v0', hP', hEV, hns', hnv', -, hB, h0⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl := hE.unique hEV.1
    have hbal := hB.unique (balOf_balv _)
    rw [hbal] at h0
    simp only [hs, Mma.Site.late] at hn
    have hpos : colls X g k = n0 + v0 + (7 * (R + 1) + 1) + offL p L g late := by omega
    have := recv_shfl hp hS hg hr (hrb rfl) he (f := fun l => .bits 32 (psum p late R 5 l))
      (fun h hc => by
        rw [hpos, ← hoff h hc]
        obtain ⟨h1, h2⟩ := passColl_pre (l := laneOf L h) hp hE hEV.2.2.2.2 h0
        obtain ⟨h3, h4⟩ := mmaColl_pass hp hP hc h1
        exact ⟨h3, h4.trans h2⟩)
    rw [this, shflSource_idx31, truncBits_addi]
    rfl
  | tiles late =>
    simp only [Mma.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, pi_site, hs, piS]
    intro R n0 v0 hP hE
    simp only [TraceScan.Fits, pi_site, hs, piS] at hF
    obtain ⟨R', n0', v0', hP', hEV, hns', hnv', -, hB, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl := hE.unique hEV.1
    have hbal := hB.unique (balOf_balv _)
    rw [hbal] at hns'
    have hsel := selN_pos (balv p (g / L.block) late R)
    simp only [hs, Mma.Site.late] at hn
    have hpos : colls X g k = n0 + v0 + (7 * (R + 1) + selN (balv p (g / L.block) late R)) +
        offL p L g late := by omega
    have := recv_shfl hp hS hg hr (hrb rfl) he (f := fun l => .bits 32 (tlv p late R l))
      (fun h hc => by
        rw [hpos, ← hoff h hc]
        obtain ⟨h1, h2⟩ := passColl_tiles (l := laneOf L h) hp hE hEV.2.2.2.2
        obtain ⟨h3, h4⟩ := mmaColl_pass hp hP hc h1
        exact ⟨h3, h4.trans h2⟩)
    rw [this, shflSource_idx31, truncBits_popc]
    rfl
  | _ => simp only [Expect, pi_site, hs, piS]

end Expect

/-! ## Counting an MMA event's collectives -/

/-- The MMA warp's shuffle sites and its ballot sites. -/
@[expose] def mshS : Mma.Site → Bool
  | .bcast | .down _ | .up _ _ | .total _ | .pre _ | .tiles _ | .sh _ => true
  | _ => false

@[expose] def mvtS : Mma.Site → Bool
  | .vote _ => true
  | _ => false

/-- An event is a shuffle at a shuffle site and a ballot at a ballot site. -/
theorem mev_counts {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e) :
    sh e = (if mshS d.site then 1 else 0) ∧ vt e = (if mvtS d.site then 1 else 0) := by
  obtain ⟨pc, kind⟩ := e
  obtain ⟨s, v⟩ := d
  cases s <;> simp only [Mma.Ev] at hev <;> shape_destructR hev <;>
    first | exact ⟨rfl, rfl⟩ | (subst_vars; exact ⟨rfl, rfl⟩)

/-! ## The sites after a step -/

/-- A site of pass `l`'s scan or of its end. -/
@[expose] def InPass (l : Bool) (s : Mma.Site) : Prop :=
  s.late = l ∧ s.pipe = false ∧ s.early = false

theorem inPass_scanExit (l : Bool) (d : Mma.D) (gx cur : BitVec 64) :
    InPass l (Mma.scanExit p l d gx cur).site := by
  unfold Mma.scanExit; split <;> exact ⟨rfl, rfl, rfl⟩

theorem inPass_loopHead (l : Bool) (d : Mma.D) (grp acc : BitVec 64) :
    InPass l (Mma.loopHead p L g l d grp acc).site := by
  unfold Mma.loopHead
  split
  · exact inPass_scanExit ..
  split <;> cases l <;> exact ⟨rfl, rfl, rfl⟩

theorem inPass_afterTotal (k : Epilogue.Scan) (d : Mma.D) (x : BitVec 64) :
    InPass (Mma.scanLate k) (Mma.afterTotal p L g k d x).site := by
  cases k <;> simp only [Mma.afterTotal] <;> split <;>
    first | exact inPass_scanExit .. | exact inPass_loopHead ..

theorem w32_some {v : Value} {f : BitVec 64 → Mma.D} {d' : Mma.D}
    (h : Mma.word32 v f = some (some d')) : ∃ x, d' = f x := by
  unfold Mma.word32 at h
  split at h
  · simp only [Option.some.injEq] at h; exact ⟨_, h.symm⟩
  · cases h

theorem inPass_afterTiles {d a : Mma.D} {x : BitVec 64} (h : Mma.afterTiles p L g d x = some a) :
    InPass false a.site := by
  unfold Mma.afterTiles at h
  dsimp only at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; split <;> exact ⟨rfl, rfl, rfl⟩
    · cases h
  · cases h

/-- **A step from a site of a pass's scan or end stays in the pass** (the request reads
excepted: `uk` enters the pipeline). -/
theorem next_inPass {d d' : Mma.D} {e : Event} {l : Bool} (hs : InPass l d.site)
    (hu : d.site ≠ .uk) (hn : Mma.succ p L g d e = some (some d')) : InPass l d'.site := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  obtain ⟨h1, h2, h3⟩ := hs
  cases s <;> simp only [Mma.Site.late, Mma.Site.pipe, Mma.Site.early, reduceCtorEq] at h1 h2 h3
  case uk => exact absurd rfl hu
  case exit => simp [Mma.succ] at hn
  all_goals subst h1
  all_goals try (simp only [Mma.succ, Option.some.injEq] at hn; subst hn; exact ⟨rfl, rfl, rfl⟩)
  case word k =>
    cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
    split at hn
    · unfold Mma.word32 at hn
      split at hn
      · simp only [Option.some.injEq] at hn; subst hn; exact ⟨scanLate_eq k ▸ rfl, rfl, rfl⟩
      · cases hn
    · cases hn
  case down k | up k j | total k | pre l =>
    cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
    obtain ⟨x, rfl⟩ := w32_some hn
    first
      | exact inPass_afterTotal ..
      | exact ⟨rfl, rfl, rfl⟩
      | (fin_cases j <;> exact ⟨rfl, rfl, rfl⟩)
      | (cases l <;> exact ⟨rfl, rfl, rfl⟩)
  case q0 | q1 =>
    cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
    split at hn
    · obtain ⟨x, rfl⟩ := w32_some hn; exact ⟨rfl, rfl, rfl⟩
    · cases hn
  case vote l =>
    cases kd <;> simp only [Mma.succ, reduceCtorEq, Option.some.injEq] at hn
    subst hn
    split <;> exact ⟨rfl, rfl, rfl⟩
  case tiles l =>
    cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
    rename_i md a b c r o
    cases r <;> try (simp at hn)
    rename_i w x
    by_cases hw : w = 32
    · subst hw
      cases l
      · simp only [Bool.false_eq_true, ↓reduceIte] at hn
        obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hn
        cases he
        exact inPass_afterTiles ha
      · simp only [↓reduceIte, Option.some.injEq] at hn
        subst hn; exact ⟨rfl, rfl, rfl⟩
    · simp [hw] at hn


/-! ## The pipeline's steps -/

/-- A step inside the pipeline: it keeps the scheduler state and the used-K length, and counts a
broadcast. -/
@[expose] def PipeStep (d d' : Mma.D) : Prop :=
  d'.site.pipe = true ∧ d'.v.sc = d.v.sc ∧ d'.v.ukw = d.v.ukw ∧
    d'.v.ps = d.v.ps + if mshS d.site then 1 else 0

theorem pipeStep_same {d : Mma.D} {s : Mma.Site} (hs : s.pipe = true) (hm : mshS d.site = false) :
    PipeStep d { d with site := s } := ⟨hs, rfl, rfl, by simp [hm]⟩

theorem ceNext_step {d : Mma.D} {c : Fin 12} (hc : c ≠ 11) (hm : mshS d.site = false) :
    PipeStep d (Mma.ceNext p L g d c) := by
  fin_cases c
  all_goals simp only [Mma.ceNext]
  all_goals first
    | exact (hc rfl).elim
    | exact pipeStep_same rfl hm
    | (unfold Mma.enterLoop; split <;> exact ⟨rfl, rfl, rfl, by simp [hm]⟩)
    | (unfold Mma.loopEnd; split <;> exact ⟨rfl, rfl, rfl, by simp [hm]⟩)

/-- The pipeline's step: inside it, or the second pass's start after the last commit. -/
@[expose] def PipeNext (p : Params) (L : Launch) (g : Nat) (d d' : Mma.D) : Prop :=
  PipeStep d d' ∨ ((d.site = .ce 11 ∨ d.site = .cm 11) ∧ d' = Mma.passStart p L g true d)

theorem ceNext_next {d : Mma.D} {c : Fin 12} (hm : mshS d.site = false)
    (h11 : c = 11 → d.site = .ce 11 ∨ d.site = .cm 11) :
    PipeNext p L g d (Mma.ceNext p L g d c) := by
  by_cases hc : c = 11
  · subst hc; exact .inr ⟨h11 rfl, rfl⟩
  · exact .inl (ceNext_step hc hm)

theorem pipe_wt {d d' : Mma.D} {e : Event} {k : Fin 10} (hs : d.site = .wt k)
    (hn : Mma.succ p L g d e = some (some d')) : PipeNext p L g d d' := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq, Option.some.injEq] at hn
  subst hn
  rename_i ok _ _
  left
  cases ok
  · exact ⟨rfl, rfl, rfl, by simp [mshS]⟩
  · exact pipeStep_same (by fin_cases k <;> rfl) rfl

theorem pipe_mw {d d' : Mma.D} {e : Event} {b : Fin 4} {ld : Bool} (hs : d.site = .mw b ld)
    (hn : Mma.succ p L g d e = some (some d')) : PipeNext p L g d d' := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq, Option.some.injEq] at hn
  subst hn
  rename_i ok _ _
  left
  cases ok
  · exact ⟨rfl, rfl, rfl, by simp [mshS]⟩
  · cases ld
    · exact pipeStep_same (by fin_cases b <;> rfl) rfl
    · exact pipeStep_same rfl rfl

theorem pipe_sh {d d' : Mma.D} {e : Event} {k : Fin 14} (hs : d.site = .sh k)
    (hn : Mma.succ p L g d e = some (some d')) : PipeNext p L g d d' := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
  obtain ⟨x, rfl⟩ := w32_some hn
  left
  refine ⟨by fin_cases k <;> rfl, ?_, ?_, by simp [mshS]⟩ <;> fin_cases k <;> rfl

theorem pipe_eq {d d' : Mma.D} {e : Event} {b : Fin 4} (hs : d.site = .eq b)
    (hn : Mma.succ p L g d e = some (some d')) : PipeNext p L g d d' := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq, Option.some.injEq] at hn
  subst hn
  left
  refine ⟨?_, rfl, rfl, by simp [mshS]⟩
  split <;> fin_cases b <;> rfl

theorem pipe_ep {d d' : Mma.D} {e : Event} {b : Fin 4} (hs : d.site = .ep b)
    (hn : Mma.succ p L g d e = some (some d')) : PipeNext p L g d d' := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq, Option.some.injEq] at hn
  subst hn
  left
  refine pipeStep_same ?_ rfl
  split <;> rfl

theorem pipe_qk {d d' : Mma.D} {e : Event} {b : Fin 4} {j : Fin 8} (hs : d.site = .qk b j)
    (hn : Mma.succ p L g d e = some (some d')) : PipeNext p L g d d' := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  simp only [Mma.succ, Option.some.injEq] at hn
  subst hn
  left
  refine pipeStep_same ?_ rfl
  split <;> fin_cases b <;> rfl

theorem pipe_pv {d d' : Mma.D} {e : Event} {b : Fin 4} {j : Fin 8} (hs : d.site = .pv b j)
    (hn : Mma.succ p L g d e = some (some d')) : PipeNext p L g d d' := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  simp only [Mma.succ, Option.some.injEq] at hn
  subst hn
  left
  refine pipeStep_same ?_ rfl
  split
  · rfl
  split
  · fin_cases b <;> rfl
  · rfl

theorem pipe_ce {d d' : Mma.D} {e : Event} {c : Fin 12} (hs : d.site = .ce c)
    (hn : Mma.succ p L g d e = some (some d')) : PipeNext p L g d d' := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq, Option.some.injEq] at hn
  subst hn
  split
  · exact .inl (pipeStep_same rfl rfl)
  · exact ceNext_next rfl fun h => .inl (by rw [h])

theorem pipe_cm {d d' : Mma.D} {e : Event} {c : Fin 12} (hs : d.site = .cm c)
    (hn : Mma.succ p L g d e = some (some d')) : PipeNext p L g d d' := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  simp only [Mma.succ, Option.some.injEq] at hn
  subst hn
  exact ceNext_next rfl fun h => .inr (by rw [h])

/-- **The pipeline's steps.** -/
theorem pipe_next {d d' : Mma.D} {e : Event} (hs : d.site.pipe = true)
    (hn : Mma.succ p L g d e = some (some d')) : PipeNext p L g d d' := by
  cases h : d.site <;> rw [h] at hs <;> simp only [Mma.Site.pipe, reduceCtorEq] at hs
  case wt => exact pipe_wt h hn
  case sh => exact pipe_sh h hn
  case eq => exact pipe_eq h hn
  case qk => exact pipe_qk h hn
  case ep => exact pipe_ep h hn
  case pv => exact pipe_pv h hn
  case mw => exact pipe_mw h hn
  case ce => exact pipe_ce h hn
  case cm => exact pipe_cm h hn

/-! ## The pipeline's broadcasts against the closed form -/

section PipeForm
variable {m : Mem0}

/-- **The pipeline's blocks are the reference tile's**: a pipeline state holds the first pass's
choice and the tile's used-K length. -/
theorem blocks_eq (hp : Pre p L m) {d : Mma.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g (pi d) ns nv) (hs : piS d.site = .ready 0)
    (hu : d.v.ukw = Mma.ukv p (Mma.chosen d.v.sc)) :
    Mma.blocks p L g d.v = Mma.blocks p L g (vAt p (g / L.block)) ∧
      picks p (g / L.block) = true := by
  simp only [TraceScan.Fits, pi_site, hs] at hF
  obtain ⟨R, bal, ⟨⟨hPk, htot, hgx, hcur, hbal, hpv, hnt⟩, -, -⟩, hc0, hc1⟩ := hF
  obtain ⟨rfl, rfl, hk⟩ := picked_eq hp hPk
  simp only [pi_tot, pi_gx, pi_cur, pi_bal, pi_pv, pi_nt, pi_c0, pi_c1, Epilogue.chosen] at *
  have hch : Mma.chosen d.v.sc = chosen1 p (g / L.block) := by
    simp only [Mma.chosen, hbal, hgx, chosen1, chosenV]
  refine ⟨?_, hk⟩
  simp only [Mma.blocks, Mma.coords, hu, hch, htot, hcur, hpv, hnt, hc0, hc1]
  rfl

theorem shAt_tail (r : Nat) : Mma.shAt 84 r = 8 + 6 * r ∧ Mma.shAt 85 r = 8 + 6 * r := by
  simp [Mma.shAt, Mma.pq]; omega

theorem nLoop_tail {r : Nat} (h : (r : Int) + 1 = mmaBlocks p L g ∨ (r = 0 ∧ mmaBlocks p L g < 2)) :
    nLoop p L g = r := by
  unfold nLoop; split_ifs <;> omega

theorem nLoop_loop {r : Nat} (h : (r : Int) + 1 < mmaBlocks p L g) : r < nLoop p L g := by
  unfold nLoop; split_ifs <;> omega

/-- **The broadcasts of the pipeline are done at its end.** -/
theorem ps_end (hp : Pre p L m) {d : Mma.D} {n : Mma.Cnt → Nat} {ns nv : Nat}
    (hJ : TraceMma.Ref p L g d n) (hs : d.site = .ce 11 ∨ d.site = .cm 11)
    (hF : TraceScan.Fits p L g (pi d) ns nv) (hu : d.v.ukw = Mma.ukv p (Mma.chosen d.v.sc)) :
    d.v.ps = pipeLen p L g := by
  obtain ⟨r, w, hQ, -⟩ := hJ
  have hs' : piS d.site = .ready 0 := by rcases hs with h | h <;> rw [h] <;> rfl
  obtain ⟨hB, -⟩ := blocks_eq hp hF hs' hu
  have hq : 60 ≤ d.site.ord ∧ d.site.ord < 100 := by rcases hs with h | h <;> rw [h] <;> decide
  have ht := hQ.1.tail hq
  have hB' : Mma.Bs p L g d.v = mmaBlocks p L g := by simp only [Mma.Bs, mmaBlocks, hB]
  rw [hB'] at ht
  have hps := hQ.1.ps
  have h1 := nLoop_tail ht
  unfold pipeLen
  rcases hs with h | h <;> rw [h] at hps <;> simp only [Mma.Site.ord] at hps
  · have := (shAt_tail r).1; simp at hps; omega
  · have := (shAt_tail r).2; simp at hps; omega


theorem pipeOp_pre {j : Nat} (hj : j < 3) :
    pipeOp p L g j = [Mma.shSrc L {} 0, i32 0, i32 128].getD j 0 := by
  simp only [pipeOp, hj, ↓reduceIte]

theorem pipeOp_loop {r j : Nat} (hr : r < nLoop p L g) (hj : j < 6) :
    pipeOp p L g (3 + 6 * r + j) = [i32 64, Mma.slotDesc L (slotW (2 * r + 1)) 67108864, i32 256,
      Mma.slotDesc L (slotW (2 * r + 2)) 65536, i32 192, i32 384].getD j 0 := by
  have h1 : ¬ 3 + 6 * r + j < 3 := by omega
  have h2 : 3 + 6 * r + j - 3 < 6 * nLoop p L g := by omega
  have h3 : (3 + 6 * r + j - 3) / 6 = r := by omega
  have h4 : (3 + 6 * r + j - 3) % 6 = j := by omega
  simp only [pipeOp, h1, h2, h3, h4, ↓reduceIte]

theorem pipeOp_tail {j : Nat} (hj : j < 5) :
    pipeOp p L g (3 + 6 * nLoop p L g + j) = [i32 64,
      Mma.slotDesc L (slotW (2 * nLoop p L g + 1)) 67108864, i32 256, i32 192,
      i32 384].getD j 0 := by
  have h1 : ¬ 3 + 6 * nLoop p L g + j < 3 := by omega
  have h2 : ¬ 3 + 6 * nLoop p L g + j - 3 < 6 * nLoop p L g := by omega
  have h3 : 3 + 6 * nLoop p L g + j - 3 - 6 * nLoop p L g = j := by omega
  simp only [pipeOp, h1, h2, h3, ↓reduceIte]

/-- **A broadcast of the pipeline is the scheduled one**: its operand is `pipeOp` at the
broadcasts done, which are fewer than the pipeline's. -/
theorem sh_op {v : Mma.V} {n : Mma.Cnt → Nat} {r : Nat} {w : Bool} {k : Fin 14}
    (hQ : TraceMma.RQ p L g (.sh k) v n r w) (hB : Mma.Bs p L g v = mmaBlocks p L g) :
    v.ps < pipeLen p L g ∧ pipeOp p L g v.ps = Mma.shSrc L v k := by
  have hps := hQ.1.ps
  have hpl : pipeLen p L g = 8 + 6 * nLoop p L g := by unfold pipeLen; omega
  rw [hpl]
  by_cases hk : k.val < 3
  · have hr := hQ.1.pre (by fin_cases k <;> simp_all [Mma.Site.ord])
    subst hr
    fin_cases k <;> simp at hk <;> simp [Mma.Site.ord, Mma.shAt, Mma.pq] at hps <;> rw [hps] <;>
      refine ⟨by omega, ?_⟩ <;> rw [pipeOp_pre (by omega)] <;> rfl
  by_cases hk' : k.val < 9
  · have hq : 20 ≤ (Mma.Site.sh k).ord ∧ (Mma.Site.sh k).ord < 60 := by
      fin_cases k <;> simp_all [Mma.Site.ord]
    have hR := hQ.1.regs ⟨hq.1, by omega⟩
    have hl := hQ.1.loop hq
    rw [hB] at hl
    have hr := nLoop_loop hl.1
    have h1 := TraceMma.slot1_eq hR
    have hps' : v.ps = 3 + 6 * r + (k.val - 3) := by
      fin_cases k <;> simp at hk hk' <;> simp [Mma.Site.ord, Mma.shAt, Mma.pq] at hps <;> simp <;>
        omega
    refine ⟨by omega, ?_⟩
    rw [hps', pipeOp_loop hr (by omega)]
    fin_cases k <;> simp at hk hk' <;> simp [Mma.shSrc, hR.1, h1.1]
  · have hq : 60 ≤ (Mma.Site.sh k).ord ∧ (Mma.Site.sh k).ord < 100 := by
      fin_cases k <;> simp_all [Mma.Site.ord]
    have hR := hQ.1.regs ⟨by omega, hq.2⟩
    have ht := hQ.1.tail hq
    rw [hB] at ht
    have hr := nLoop_tail ht
    subst hr
    have hps' : v.ps = 3 + 6 * nLoop p L g + (k.val - 9) := by
      fin_cases k <;> simp at hk hk' <;> simp [Mma.Site.ord, Mma.shAt, Mma.pq] at hps <;> simp <;>
        omega
    refine ⟨by omega, ?_⟩
    rw [hps', pipeOp_tail (by omega)]
    fin_cases k <;> simp at hk hk' <;> simp [Mma.shSrc, hR.1]

end PipeForm

/-! ## The reference values along a step -/

section Step
variable {m : Mem0}

theorem sim_q0 {d d' : Mma.D} {e : Event} (hs : d.site = .q0)
    (hn : Mma.succ p L g d e = some (some d')) :
    Epilogue.succ p L g (pi d) e = some (some (pi d')) := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
  simp only [Epilogue.succ, pi_site, piS]
  split at hn
  · rename_i h; simp only [h]; exact w32_map hn
  · cases hn

theorem sim_q1 {d d' : Mma.D} {e : Event} (hs : d.site = .q1)
    (hn : Mma.succ p L g d e = some (some d')) :
    Epilogue.succ p L g (pi d) e = some (some (pi d')) := by
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
  simp only [Epilogue.succ, pi_site, piS]
  split at hn
  · rename_i h; simp only [h]; exact w32_map hn
  · cases hn

theorem pi_passStart1 (d : Mma.D) :
    pi (Mma.passStart p L g false d) =
      if scmp .gt .s (Epilogue.laneW L g) (BitVec.ofNat 64 p.batch) = true then
        { pi d with site := .down .first, w := i32 0 } else { pi d with site := .word .first } := by
  unfold Mma.passStart; rw [apply_ite pi]; exact if_congr Iff.rfl rfl rfl

theorem pi_passStart2 (d : Mma.D) :
    pi (Mma.passStart p L g true d) =
      if scmp .gt .s (Epilogue.laneW L g) (Epilogue.paramW p.batch) = true then
        { pi d with site := .down .second, w := i32 0 }
      else { pi d with site := .word .second } := by
  unfold Mma.passStart; rw [apply_ite pi]; exact if_congr Iff.rfl rfl rfl

theorem pi_congr {d d' : Mma.D} (hs : piS d'.site = piS d.site) (hsc : d'.v.sc = d.v.sc) :
    pi d' = pi d := by
  unfold pi; rw [hs, hsc]

theorem piS_pipe {s : Mma.Site} (h : s.pipe = true) : piS s = .ready 0 := by
  cases s <;> simp_all [Mma.Site.pipe, piS]

theorem pipe_early {s : Mma.Site} (h : s.pipe = true) : s.early = false ∧ s.late = false := by
  cases s <;> simp_all [Mma.Site.pipe, Mma.Site.early, Mma.Site.late]

theorem off_inPass {d : Mma.D} {l : Bool} (h : InPass l d.site) :
    off p L g d = offL p L g l := by
  simp only [off, offL, h.1, h.2.1]; cases l <;> simp

theorem mfits_intro {d : Mma.D} {ns nv ns' : Nat} (he : d.site.early = false)
    (h1 : ns = ns' + off p L g d) (h2 : TraceScan.Fits p L g (pi d) ns' nv)
    (h3 : d.site.pipe = true → d.v.ukw = Mma.ukv p (Mma.chosen d.v.sc)) : MFits p L g d ns nv := by
  simp only [MFits, he, Bool.false_eq_true, ↓reduceIte]; exact ⟨ns', h1, h2, h3⟩

theorem mfits_elim {d : Mma.D} {ns nv : Nat} (he : d.site.early = false)
    (h : MFits p L g d ns nv) : ∃ ns', ns = ns' + off p L g d ∧
      TraceScan.Fits p L g (pi d) ns' nv ∧
      (d.site.pipe = true → d.v.ukw = Mma.ukv p (Mma.chosen d.v.sc)) := by
  simpa only [MFits, he, Bool.false_eq_true, ↓reduceIte] using h

/-- A step of a scan site: the output warp's step of the corresponding state. -/
theorem scan_step {d d' : Mma.D} {e : Event} {ns nv : Nat} (hF : TraceScan.Fits p L g (pi d) ns nv)
    (hE : Expect p L g (pi d) ns e) (hev : Mma.Ev p L g d e)
    (hn : Mma.succ p L g d e = some (some d'))
    (hs : (∃ k, d.site = .word k) ∨ (∃ k, d.site = .down k) ∨ (∃ k j, d.site = .up k j) ∨
      (∃ k, d.site = .total k) ∨ (∃ l, d.site = .vote l) ∨ (∃ l, d.site = .pre l) ∨
      (∃ l, d.site = .tiles l)) :
    TraceScan.Fits p L g (pi d') (ns + sh e) (nv + vt e) := by
  obtain ⟨h1, h2⟩ := mev_counts hev
  rw [h1, h2]
  rcases hs with ⟨k, hs⟩ | ⟨k, hs⟩ | ⟨k, j, hs⟩ | ⟨k, hs⟩ | ⟨l, hs⟩ | ⟨l, hs⟩ | ⟨l, hs⟩ <;>
    simp only [hs, mshS, mvtS, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  · exact fits_next_word (show (pi d).site = .word k by simp [hs, piS]) hF hE (sim_word hs hn)
  · exact fits_next_down (show (pi d).site = .down k by simp [hs, piS]) hF hE (sim_down hs hn)
  · exact fits_next_up (show (pi d).site = .up k j by simp [hs, piS]) hF hE (sim_up hs hn)
  · exact fits_next_total (show (pi d).site = .total k by simp [hs, piS]) hF hE (sim_total hs hn)
  · exact fits_next_vote (show (pi d).site = .vote l by simp [hs, piS]) hF hE (sim_vote hs hn)
  · exact fits_next_pre (show (pi d).site = .pre l by simp [hs, piS]) hF hE (sim_pre hs hn)
  · exact fits_next_tiles (show (pi d).site = .tiles l by simp [hs, piS]) hF hE (sim_tiles hs hn)


theorem early_of {s : Mma.Site} (h : s.early = true) : s = .bar1 ∨ s = .ldAlloc ∨ s = .bcast := by
  cases s <;> simp_all [Mma.Site.early]

/-- The step of a site of a pass's scan. -/
theorem mfits_scan {d d' : Mma.D} {e : Event} {ns' nv : Nat}
    (hF : TraceScan.Fits p L g (pi d) ns' nv) (hE : Expect p L g (pi d) ns' e)
    (hev : Mma.Ev p L g d e) (hn : Mma.succ p L g d e = some (some d'))
    (hs : (∃ k, d.site = .word k) ∨ (∃ k, d.site = .down k) ∨ (∃ k j, d.site = .up k j) ∨
      (∃ k, d.site = .total k) ∨ (∃ l, d.site = .vote l) ∨ (∃ l, d.site = .pre l) ∨
      (∃ l, d.site = .tiles l)) :
    MFits p L g d' (ns' + off p L g d + sh e) (nv + vt e) := by
  have hP0 : InPass d.site.late d.site := by
    refine ⟨rfl, ?_, ?_⟩ <;>
    rcases hs with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, _, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;>
      rw [hs] <;> rfl
  have hP := next_inPass hP0 (by
    rcases hs with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, _, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;>
      rw [hs] <;> simp) hn
  refine mfits_intro hP.2.2 (ns' := ns' + sh e) ?_ (scan_step hF hE hev hn hs)
    (fun h => by rw [hP.2.1] at h; cases h)
  rw [off_inPass hP0, off_inPass hP]; omega

/-- The step of a request read. -/
theorem mfits_req {d d' : Mma.D} {e : Event} {ns' nv : Nat}
    (hF : TraceScan.Fits p L g (pi d) ns' nv) (hE : Expect p L g (pi d) ns' e)
    (hev : Mma.Ev p L g d e) (hn : Mma.succ p L g d e = some (some d'))
    (hs : d.site = .q0 ∨ d.site = .q1) :
    MFits p L g d' (ns' + off p L g d + sh e) (nv + vt e) := by
  have hP0 : InPass false d.site := by rcases hs with hs | hs <;> rw [hs] <;> exact ⟨rfl, rfl, rfl⟩
  have hP := next_inPass hP0 (by rcases hs with hs | hs <;> rw [hs] <;> simp) hn
  obtain ⟨h1, h2⟩ := mev_counts hev
  have h0 : mshS d.site = false ∧ mvtS d.site = false := by
    rcases hs with hs | hs <;> rw [hs] <;> exact ⟨rfl, rfl⟩
  rw [h1, h2, h0.1, h0.2]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  have hC : ∃ R bal, ChosenVals p (g / L.block) R bal (pi d) ns' nv := by
    rcases hs with hs | hs <;> simp only [TraceScan.Fits, pi_site, hs, piS] at hF
    · exact hF
    · obtain ⟨R, bal, h, -⟩ := hF; exact ⟨R, bal, h⟩
  have hF' : TraceScan.Fits p L g (pi d') ns' nv := by
    rcases hs with hs | hs
    · exact fits_next_write hC (by simp [hs, piS]) hF hE (sim_q0 hs hn)
    · exact fits_next_write hC (by simp [hs, piS]) hF hE (sim_q1 hs hn)
  exact mfits_intro hP.2.2 (by rw [off_inPass hP0, off_inPass hP]) hF'
    (fun h => by rw [hP.2.1] at h; cases h)

/-- The step of the used-K read into the pipeline. -/
theorem mfits_uk {d d' : Mma.D} {e : Event} {n : Mma.Cnt → Nat} {ns' nv : Nat}
    (hF : TraceScan.Fits p L g (pi d) ns' nv) (hJ : TraceMma.Ref p L g d n)
    (hU : ∀ pc a bs, e = ⟨pc, .rd a bs⟩ →
      rebuild 3 bs = .ok (.bits 32 (Mma.ukv p (Mma.chosen d.v.sc))))
    (hev : Mma.Ev p L g d e) (hn : Mma.succ p L g d e = some (some d')) (hs : d.site = .uk) :
    MFits p L g d' (ns' + off p L g d + sh e) (nv + vt e) := by
  obtain ⟨h1, h2⟩ := mev_counts hev
  rw [h1, h2, hs]
  simp only [mshS, mvtS, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  obtain ⟨r, w, hQ, -⟩ := hJ
  have hr := hQ.1.pre (by rw [hs]; decide)
  have hps := hQ.1.ps
  rw [hs, hr] at hps
  obtain ⟨s, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hs; subst hs
  cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
  rename_i a bs
  rw [hU pc a bs rfl] at hn
  simp only [Mma.word32, Option.some.injEq] at hn
  subst hn
  refine mfits_intro rfl ?_ (by exact hF) (fun _ => rfl)
  simp only [off, Mma.Site.late, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte]
  simp only at hps
  rw [hps]; simp [Mma.shAt, Mma.pq, Mma.Site.ord]

/-- The step of the pipeline. -/
theorem mfits_pipe (hp : Pre p L m) {d d' : Mma.D} {e : Event} {n : Mma.Cnt → Nat} {ns' nv : Nat}
    (hF : TraceScan.Fits p L g (pi d) ns' nv) (hJ : TraceMma.Ref p L g d n)
    (hu : d.v.ukw = Mma.ukv p (Mma.chosen d.v.sc))
    (hev : Mma.Ev p L g d e) (hn : Mma.succ p L g d e = some (some d')) (hs : d.site.pipe = true) :
    MFits p L g d' (ns' + off p L g d + sh e) (nv + vt e) := by
  obtain ⟨h1, h2⟩ := mev_counts hev
  have hv : mvtS d.site = false := by cases h : d.site <;> simp_all [Mma.Site.pipe, mvtS]
  rw [h1, h2, hv]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  obtain ⟨hea, hla⟩ := pipe_early hs
  rcases pipe_next hs hn with ⟨hs', hsc, huk, hps⟩ | ⟨h11, rfl⟩
  · obtain ⟨hea', hla'⟩ := pipe_early hs'
    refine mfits_intro hea' (ns' := ns') ?_ ?_ (fun _ => by rw [huk, hu, hsc])
    · simp only [off, hla, hla', hs, hs', hps, Bool.false_eq_true, ↓reduceIte]; omega
    · rw [pi_congr (by rw [piS_pipe hs, piS_pipe hs']) hsc]; exact hF
  · have hps := ps_end hp hJ h11 hF hu
    have hP : InPass true (Mma.passStart p L g true d).site := by
      simp only [Mma.passStart, ↓reduceIte]
      split <;> exact ⟨rfl, rfl, rfl⟩
    have hm : mshS d.site = false := by rcases h11 with h | h <;> rw [h] <;> rfl
    have hs0 : piS d.site = .ready 0 := piS_pipe hs
    simp only [TraceScan.Fits, pi_site, hs0] at hF
    obtain ⟨R, bal, hC, -, -⟩ := hF
    refine mfits_intro hP.2.2 (ns' := ns') ?_ ?_ (fun h => by rw [hP.2.1] at h; cases h)
    · rw [off_inPass hP, hm]
      simp only [off, offL, hla, hs, hps, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · rw [pi_passStart2]; exact fits_pass2 hC

/-- The steps of the end. -/
theorem mfits_end {d d' : Mma.D} {e : Event} {ns' nv : Nat} {l : Bool}
    (hF : TraceScan.Fits p L g (pi d) ns' nv)
    (hev : Mma.Ev p L g d e) (hn : Mma.succ p L g d e = some (some d'))
    (hs : d.site = .relinq l ∨ d.site = .bar2 l ∨ d.site = .dealloc l ∨ d.site = .exit l) :
    MFits p L g d' (ns' + off p L g d + sh e) (nv + vt e) := by
  obtain ⟨h1, h2⟩ := mev_counts hev
  have h0 : mshS d.site = false ∧ mvtS d.site = false := by
    rcases hs with hs | hs | hs | hs <;> rw [hs] <;> exact ⟨rfl, rfl⟩
  rw [h1, h2, h0.1, h0.2]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  obtain ⟨s, v⟩ := d
  simp only at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp only [Mma.succ, Option.some.injEq, reduceCtorEq]
    at hn <;> subst hn <;>
    exact mfits_intro rfl (by simp [off, Mma.Site.late, Mma.Site.pipe]) hF (fun h => by cases h)

/-- **A state that holds the reference values steps to one** when its events return what the
reference says (`Expect`, and the used-K word at `uk`); the counts are the step's. -/
theorem mfits_next (hp : Pre p L m) {d d' : Mma.D} {e : Event} {n : Mma.Cnt → Nat} {ns nv : Nat}
    (hF : MFits p L g d ns nv) (hJ : TraceMma.Ref p L g d n)
    (hE : ∀ ns', ns = ns' + off p L g d → Expect p L g (pi d) ns' e)
    (hU : d.site = .uk → ∀ pc a bs, e = ⟨pc, .rd a bs⟩ →
      rebuild 3 bs = .ok (.bits 32 (Mma.ukv p (Mma.chosen d.v.sc))))
    (hev : Mma.Ev p L g d e) (hn : Mma.succ p L g d e = some (some d')) :
    MFits p L g d' (ns + sh e) (nv + vt e) := by
  by_cases hea : d.site.early = true
  · obtain ⟨h1, h2⟩ := mev_counts hev
    rw [h1, h2]
    simp only [MFits, hea, ↓reduceIte] at hF
    obtain ⟨rfl, rfl⟩ := hF
    obtain ⟨s, v⟩ := d
    obtain ⟨pc, kd⟩ := e
    rcases early_of hea with hs | hs | hs <;> simp only at hs <;> subst hs
    · simp only [Mma.succ, Option.some.injEq] at hn; subst hn
      simp [MFits, Mma.Site.early, mshS, mvtS]
    · cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
      split at hn
      · simp only [Option.some.injEq] at hn; subst hn
        simp [MFits, Mma.Site.early, mshS, mvtS]
      · cases hn
    · cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
      obtain ⟨x, rfl⟩ := w32_some hn
      have hP : InPass false (Mma.passStart p L g false
          ⟨.bcast, { v with qd := Mma.qinit x }⟩).site := by
        simp only [Mma.passStart, Bool.false_eq_true, ↓reduceIte]
        split <;> exact ⟨rfl, rfl, rfl⟩
      refine mfits_intro (d := Mma.passStart p L g false ⟨.bcast, { v with qd := Mma.qinit x }⟩)
        hP.2.2 (ns' := 3) ?_ ?_ (fun h => by rw [hP.2.1] at h; cases h)
      · rw [off_inPass hP]; simp [mshS, offL]
      · refine fits_next_start (d := pi ⟨.bcast, { v with qd := Mma.qinit x }⟩)
          (e := ⟨pc, .exit⟩) rfl ⟨rfl, rfl⟩ ?_
        simp only [Epilogue.code, Epilogue.succ, pi_site, piS]
        rw [pi_passStart1]
  obtain ⟨ns', rfl, hF', hu⟩ := mfits_elim (by simpa using hea) hF
  have hE' := hE ns' rfl
  cases hs : d.site
  case bar1 | ldAlloc | bcast => rw [hs] at hea; exact absurd rfl hea
  case word k => exact mfits_scan hF' hE' hev hn (.inl ⟨k, hs⟩)
  case down k => exact mfits_scan hF' hE' hev hn (.inr (.inl ⟨k, hs⟩))
  case up k j => exact mfits_scan hF' hE' hev hn (.inr (.inr (.inl ⟨k, j, hs⟩)))
  case total k => exact mfits_scan hF' hE' hev hn (.inr (.inr (.inr (.inl ⟨k, hs⟩))))
  case vote l => exact mfits_scan hF' hE' hev hn (.inr (.inr (.inr (.inr (.inl ⟨l, hs⟩)))))
  case pre l => exact mfits_scan hF' hE' hev hn (.inr (.inr (.inr (.inr (.inr (.inl ⟨l, hs⟩))))))
  case tiles l => exact mfits_scan hF' hE' hev hn (.inr (.inr (.inr (.inr (.inr (.inr ⟨l, hs⟩))))))
  case q0 => exact mfits_req hF' hE' hev hn (.inl hs)
  case q1 => exact mfits_req hF' hE' hev hn (.inr hs)
  case uk => exact mfits_uk hF' hJ (hU hs) hev hn hs
  case relinq l => exact mfits_end hF' hev hn (.inl hs)
  case bar2 l => exact mfits_end hF' hev hn (.inr (.inl hs))
  case dealloc l => exact mfits_end hF' hev hn (.inr (.inr (.inl hs)))
  case exit l => exact mfits_end hF' hev hn (.inr (.inr (.inr hs)))
  all_goals exact mfits_pipe hp hF' hJ (hu (by rw [hs]; rfl)) hev hn (by rw [hs]; rfl)

end Step

/-! ## The used-K words, the counts and the elections -/

/-- **The used-K words read are the launch words** (as `InputWords` for the cu_q words: reads of
input words are protected reads of the initial memory, `Pre.usedK`). -/
@[expose] def UsedKWords (p : Params) (X : Execution) : Prop :=
  ∀ g k pc b bs, b < p.batch →
    X.get (g, k) = some ⟨pc, .rd (Epilogue.wordAcc (p.usedKBase + 4 * b)) bs⟩ →
    rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 (p.kLength b)))

section Trace
variable {m : Mem0} {X : Execution} {S : CollSched L}

theorem usedK_room (hp : Pre p L m) : p.usedKBase + 4 * p.batch ≤ 2 ^ 64 :=
  hp.ranges ⟨p.usedKBase, 4 * p.batch⟩ (by simp [Params.inputRegions])

theorem addrK_toNat (hp : Pre p L m) {i : Nat} (hi : i < p.batch) :
    (truncBits 64 (Mma.vbits (Mma.addrS p.usedKBase (W i))) + BitVec.ofInt 64 0).toNat =
      p.usedKBase + 4 * i := by
  have h := usedK_room hp
  have hb := batch_lt hp
  have hs : toSigned 32 (r32 (W i)) = i := by
    rw [r32_W (by omega)]; exact toSigned_W (by omega)
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  simp only [Mma.vbits, hs, h4]
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    Nat.reducePow]
  omega

/-- **The used-K read returns the chosen request's used-K length.** -/
theorem uk_read (hp : Pre p L m) (hU : UsedKWords p X) {d : Mma.D} {ns nv k pc : Nat} {a : Acc}
    {bs : List (Option Byte)} (hF : TraceScan.Fits p L g (pi d) ns nv) (hs : d.site = .uk)
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hev : Mma.Ev p L g d ⟨pc, .rd a bs⟩) :
    rebuild 3 bs = .ok (.bits 32 (Mma.ukv p (Mma.chosen d.v.sc))) := by
  have hb := batch_lt hp
  simp only [TraceScan.Fits, pi_site, hs, piS] at hF
  obtain ⟨R, bal, hC, -, -⟩ := hF
  obtain ⟨i, hi, hib⟩ := chosen_W hp hC
  have hch : Mma.chosen d.v.sc = W i := hi
  simp only [Mma.Ev, hs] at hev
  rcases hev with ⟨bs', hk⟩ | ⟨f, hk⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at hk
  obtain ⟨rfl, -⟩ := hk
  have haddr : (Mma.reqAddr p d.v .uk).toNat = p.usedKBase + 4 * i := by
    have e1 : Mma.reqAddr p d.v .uk = truncBits 64 (Mma.vbits (Mma.addrS p.usedKBase
        (Mma.chosen d.v.sc))) + BitVec.ofInt 64 0 := rfl
    rw [e1, hch]
    exact addrK_toNat hp (by omega)
  rw [haddr] at he
  rw [hU g k pc i bs (by omega) he, hch]
  simp only [Mma.ukv, r32_W (show i < 2 ^ 32 by omega), toNat_W (show i < 2 ^ 64 by omega)]

/-- The lane's ledger counts of its events from `k0` to `k` (barrier events uncounted). -/
@[expose] def cntD (L : Launch) (X : Execution) (g k0 k : Nat) (c : Mma.Cnt) : Nat :=
  if c = .bar then 0 else (((X.tr g).take k).drop k0).countP (Mma.cls L g c)

theorem cntD_succ {k0 k : Nat} {e : Event} (he : X.get (g, k) = some e) (hk : k0 ≤ k)
    (c : Mma.Cnt) (hc : c ≠ .bar) :
    cntD L X g k0 (k + 1) c = SiteMachine.bump (Mma.cls L g) (cntD L X g k0 k) e c := by
  have hl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  simp only [cntD, hc, ite_false, SiteMachine.bump, Thread.take_succ he]
  rw [List.drop_append_of_le_length (by simp; omega), List.countP_append]
  simp

theorem cntD_self (k : Nat) (c : Mma.Cnt) : cntD L X g k k c = 0 := by
  simp [cntD]

/-- **The lane's elections continue as they began** (`ExpectElect`). -/
private theorem expect_elect (hX : Consistent L kernel Assumptions.all m X) (hg : g < L.threads)
    {k0 k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hm : ∀ mk inst ld, e.kind = .elect mk inst ld → mk = 4294967295) :
    TraceMma.ExpectElect L g (cntD L X g k0 k) e := by
  intro mk inst ld hk
  have := hm mk inst ld hk
  subst this
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  have key : ∀ c : Mma.Cnt, (c = .won ∨ c = .lost) → 0 < cntD L X g k0 k c →
      ∃ ld', (c = .won → ld' = laneOf L g) ∧ (c = .lost → ld' ≠ laneOf L g) ∧ ld = ld' := by
    intro c hc h
    have hcb : c ≠ .bar := by rcases hc with rfl | rfl <;> simp
    simp only [cntD, hcb, ite_false] at h
    obtain ⟨e', hm', hf⟩ := List.countP_pos_iff.mp h
    have hm'' := List.mem_of_mem_take (List.mem_of_mem_drop hm')
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm''
    obtain ⟨pc', kd'⟩ := e'
    have hgj : X.get (g, j) = some ⟨pc', kd'⟩ := by
      change (X.tr g)[j]? = _; rw [← hje]; exact List.getElem?_eq_getElem hj
    rcases hc with rfl | rfl <;> cases kd' <;> simp [Mma.cls] at hf <;> obtain ⟨rfl, hf⟩ := hf
    · refine ⟨_, fun _ => hf, (fun h => by cases h), ?_⟩
      exact hX.elect.2.2 (g, k) (g, j) pc pc' 4294967295 inst _ ld _ he hgj ⟨⟨hg, hg, rfl⟩, rfl⟩
    · refine ⟨_, (fun h => by cases h), fun _ => hf, ?_⟩
      exact hX.elect.2.2 (g, k) (g, j) pc pc' 4294967295 inst _ ld _ he hgj ⟨⟨hg, hg, rfl⟩, rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ld', h1, -, rfl⟩ := key .won (.inl rfl) h; exact h1 rfl
  · obtain ⟨ld', -, h1, rfl⟩ := key .lost (.inr rfl) h; exact h1 rfl

private theorem ev_elect_mask {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e) {mk inst ld : Nat}
    (hk : e.kind = .elect mk inst ld) : mk = 4294967295 := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  obtain ⟨s, v⟩ := d
  cases s <;> simp only [Mma.Ev] at hev <;> shape_destructR hev <;> simp_all

private theorem ref_congr {d : Mma.D} {n n' : Mma.Cnt → Nat}
    (h : TraceMma.Ref p L g d n) (hn : ∀ c, c ≠ .bar → n' c = n c) :
    TraceMma.Ref p L g d n' := by
  obtain ⟨r, w, ⟨Q, h1, h2, h3⟩, hW⟩ := h
  refine ⟨r, w, ⟨⟨Q.pre, Q.regs, Q.loop, Q.tail, fun o => ?_, fun o => ?_, ?_, ?_, Q.ps⟩, h1, h2,
    ?_⟩, hW⟩
  · rw [hn _ (by simp)]; exact Q.acq o
  · rw [hn _ (by simp)]; exact Q.com o
  · rw [hn _ (by simp)]; exact Q.won
  · rw [hn _ (by simp)]; exact Q.lost
  · rw [hn _ (by simp)]; exact h3


/-- A pipeline state is past the startup, the Q broadcast and the first pass. -/
theorem pipe_pos (hp : Pre p L m) {d : Mma.D} {ns nv : Nat}
    (hF : TraceScan.Fits p L g (pi d) ns nv) (hs : piS d.site = .ready 0) :
    ns + nv = 3 + passLen p (g / L.block) false ∧ picks p (g / L.block) = true := by
  simp only [TraceScan.Fits, pi_site, hs] at hF
  obtain ⟨R, bal, ⟨⟨hPk, -⟩, hns, hnv⟩, -, -⟩ := hF
  obtain ⟨rfl, rfl, hk⟩ := picked_eq hp hPk
  have hv : votes p (g / L.block) false = true := by
    simp only [picks, Bool.and_eq_true] at hk; exact hk.1
  refine ⟨?_, hk⟩
  simp only [passLen, hv, ↓reduceIte]
  omega

theorem pipeOp_warp {h : Nat} (hc : h / L.block = g / L.block) (o : Nat) :
    pipeOp p L h o = pipeOp p L g o := by
  unfold pipeOp nLoop; rw [mmaBlocks_warp hc]

/-- **The Q broadcast receives its operand.** -/
theorem recv_bcast (hp : Pre p L m) (hS : MmaSched p L S) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .mma) {k pc : Nat} {md : ShflMode} {a rv : Value}
    {b c : Nat} {o : Bool} (hrb : RecvBefore L X S g (k + 1))
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c rv o⟩) {d : Mma.D}
    (hF : MFits p L g d (shc X g k) (vtc X g k)) (hs : d.site = .bcast)
    (hev : Mma.Ev p L g d ⟨pc, .shfl md a b c rv o⟩) : rv = a := by
  simp only [MFits, hs, Mma.Site.early, ↓reduceIte] at hF
  simp only [Mma.Ev, hs] at hev
  obtain ⟨recv, ok, hk⟩ := hev
  simp only [Kind.shfl.injEq] at hk
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hk
  have hpos : colls X g k = 3 := by rw [colls_eq, hF.1, hF.2]
  have := recv_shfl hp hS hg hr hrb he (f := fun _ => .bits 32 (TraceMma.qx L)) (fun h _ => by
    rw [hpos]
    refine ⟨by unfold mmaTotal; omega, ?_⟩
    simp [mmaColl])
  rw [this]; rfl

/-- **A broadcast of the pipeline receives its operand.** -/
theorem recv_sh (hp : Pre p L m) (hS : MmaSched p L S) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .mma) {k pc : Nat} {md : ShflMode} {a rv : Value}
    {b c : Nat} {o : Bool} (hrb : RecvBefore L X S g (k + 1))
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c rv o⟩) {d : Mma.D} {n : Mma.Cnt → Nat}
    (hF : MFits p L g d (shc X g k) (vtc X g k)) (hJ : TraceMma.Ref p L g d n) {j : Fin 14}
    (hs : d.site = .sh j) (hev : Mma.Ev p L g d ⟨pc, .shfl md a b c rv o⟩) : rv = a := by
  obtain ⟨ns', hns, hF', hu⟩ := mfits_elim (by rw [hs]; rfl) hF
  have hs0 : piS d.site = .ready 0 := by rw [hs]; rfl
  obtain ⟨hpos, hk⟩ := pipe_pos hp hF' hs0
  obtain ⟨hB, -⟩ := blocks_eq hp hF' hs0 (hu (by rw [hs]; rfl))
  have hB' : Mma.Bs p L g d.v = mmaBlocks p L g := by simp only [Mma.Bs, mmaBlocks, hB]
  obtain ⟨r, w, hQ, -⟩ := hJ
  rw [hs] at hQ
  obtain ⟨hlt, hop⟩ := sh_op hQ hB'
  simp only [Mma.Ev, hs] at hev
  obtain ⟨recv, ok, hk'⟩ := hev
  simp only [Kind.shfl.injEq] at hk'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hk'
  have hoff : off p L g d = 1 + d.v.ps := by
    simp only [off, hs, Mma.Site.late, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte]
  have hpos' : colls X g k = 4 + passLen p (g / L.block) false + d.v.ps := by
    rw [colls_eq, hns, hoff]; omega
  have := recv_shfl hp hS hg hr hrb he (f := fun _ => .bits 32 (pipeOp p L g d.v.ps))
    (fun h hc => by
      rw [hpos']
      have hl := pipeLen_warp (p := p) hc
      refine ⟨by unfold mmaTotal; rw [hc, hk, hl]; simp; omega, ?_⟩
      unfold mmaColl
      simp only [hc, hl]
      split_ifs <;> first | omega | (rw [pipeOp_warp hc]; congr 3; omega))
  rw [this, hop]

end Trace

/-! ## The rounds of the pipeline's polls -/

/-- The places of the pipeline's polls. -/
@[expose] def pollOrds : List Nat := [1, 2, 9, 20, 21, 27, 29, 35, 40, 64, 65, 71, 73, 78]

/-- The position of the poll at place `x`. -/
@[expose] def pcOf : Nat → Nat
  | 1 => 2141 | 2 => 2145 | 9 => 2210 | 20 => 2294 | 21 => 2297 | 29 => 2352 | 35 => 2419
  | 64 => 2545 | 65 => 2548 | 73 => 2595 | 27 => 2335 | 40 => 2450 | 71 => 2586 | 78 => 2626
  | _ => 0

/-- The P-full polls' offset of place `q`, the loop poll at `x` passed in place `q`'s round, and
a place `x` passed. -/
@[expose] def Rq (q : Nat) : Nat := (if 21 < q ∧ q < 60 then 1 else 0) + if 65 < q then 1 else 0
@[expose] def Gq (x q : Nat) : Nat := if 20 ≤ q ∧ q < 60 ∧ x < q then 1 else 0
@[expose] def Lt (x q : Nat) : Nat := if x < q then 1 else 0

/-- **The rounds of the poll at place `x`** (`c`) at place `q` with `n` successful polls of stage
0's P-full barrier: a loop poll's rounds are the loop rounds done (`n` less the P-full offset)
plus one past it in its round; another poll's are one past it. -/
@[expose] def PQ (x q n c : Nat) : Prop :=
  if 20 ≤ x ∧ x < 60 then c + Rq q = n + Gq x q else c = Lt x q

/-- A move from place `q` to `q'` passing the poll at `x0` (`1000` for none), with `d96`
successful P-full polls. -/
@[expose] def pqStep (x0 q q' d96 : Nat) : Bool :=
  pollOrds.all fun x => if 20 ≤ x ∧ x < 60 then
      Rq q' + (if x = x0 then 1 else 0) + Gq x q == Rq q + d96 + Gq x q'
    else Lt x q' == Lt x q + if x = x0 then 1 else 0

theorem pq_step {x0 q q' d96 n : Nat} {c : Nat → Nat} (h : pqStep x0 q q' d96 = true)
    (hP : ∀ x ∈ pollOrds, PQ x q n (c x)) :
    ∀ x ∈ pollOrds, PQ x q' (n + d96) (c x + if x = x0 then 1 else 0) := by
  intro x hx
  have h1 := List.all_eq_true.mp h x hx
  have h2 := hP x hx
  by_cases hl : 20 ≤ x ∧ x < 60
  · simp only [hl, and_self, ↓reduceIte, beq_iff_eq, PQ] at h1 h2 ⊢
    split at h1 <;> split <;> omega
  · simp only [hl, ↓reduceIte, beq_iff_eq, PQ] at h1 h2 ⊢
    split at h1 <;> split <;> omega

theorem pqStep_refl (q : Nat) : pqStep 1000 q q 0 = true := by
  simp [pqStep, pollOrds]

theorem pq_same {q q' n : Nat} {c : Nat → Nat} (h : pqStep 1000 q q' 0 = true)
    (hP : ∀ x ∈ pollOrds, PQ x q n (c x)) : ∀ x ∈ pollOrds, PQ x q' n (c x) := by
  intro x hx
  have := pq_step h hP x hx
  have hx' : x ≠ 1000 := by rintro rfl; simp [pollOrds] at hx
  simpa [hx'] using this

/-- The polls' sites and positions. -/
theorem wt_pc (k : Fin 10) : ∀ x ∈ pollOrds,
    ((Mma.Site.wt k).pc == pcOf x) = decide (x = (Mma.Site.wt k).ord) := by
  fin_cases k <;> decide

theorem mw_pc (b : Fin 4) (ld : Bool) : ∀ x ∈ pollOrds,
    ((Mma.Site.mw b ld).pc == pcOf x) = decide (x = (Mma.Site.mw b ld).ord) := by
  fin_cases b <;> cases ld <;> decide

theorem wt_step (k : Fin 10) :
    pqStep (Mma.Site.wt k).ord (Mma.Site.wt k).ord (Mma.wtNext k).ord
      (if k.val = 4 ∨ k.val = 8 then 1 else 0) = true := by
  fin_cases k <;> decide

theorem mw_step (b : Fin 4) (ld : Bool) :
    pqStep (Mma.Site.mw b ld).ord (Mma.Site.mw b ld).ord
      (if ld then Mma.Site.pv b 6 else Mma.pvDone b).ord 0 = true := by
  fin_cases b <;> cases ld <;> decide

theorem sh_step (k : Fin 14) : pqStep 1000 (Mma.Site.sh k).ord (Mma.shNext k).ord 0 = true := by
  fin_cases k <;> decide

theorem eq_step (b : Fin 4) : pqStep 1000 (Mma.Site.eq b).ord (Mma.Site.qk b 0).ord 0 = true ∧
    pqStep 1000 (Mma.Site.eq b).ord (Mma.qkDone b).ord 0 = true := by
  fin_cases b <;> decide

theorem qk_step (b : Fin 4) (j : Fin 8) : pqStep 1000 (Mma.Site.qk b j).ord
    (if j.val = 7 then Mma.qkDone b else Mma.Site.qk b (j + 1)).ord 0 = true := by
  fin_cases b <;> fin_cases j <;> decide

theorem ep_step (b : Fin 4) : pqStep 1000 (Mma.Site.ep b).ord (Mma.Site.pv b 0).ord 0 = true ∧
    pqStep 1000 (Mma.Site.ep b).ord (Mma.Site.mw b false).ord 0 = true := by
  fin_cases b <;> decide

theorem pv_step (b : Fin 4) (j : Fin 8) : pqStep 1000 (Mma.Site.pv b j).ord
    (if j.val = 5 then Mma.Site.mw b true else if j.val = 7 then Mma.pvDone b
      else Mma.Site.pv b (j + 1)).ord 0 = true := by
  fin_cases b <;> fin_cases j <;> decide

theorem ce_step (c : Fin 12) : pqStep 1000 (Mma.Site.ce c).ord (Mma.Site.cm c).ord 0 = true ∧
    ∀ t ∈ TraceMma.ceTargets c, pqStep 1000 (Mma.Site.ce c).ord t 0 = true ∧
      pqStep 1000 (Mma.Site.cm c).ord t 0 = true := by
  fin_cases c <;> decide


/-! ## The polls' rounds along a step -/

section PollStep
variable {m : Mem0}

theorem not_okwait {e : Event} (h : ¬ ∃ m par acq sc, e.kind = .wait m par true acq sc)
    (pc : Nat) (l : Loc) : okPollAt pc e = false ∧ Mma.cls L g (.acquire l) e = false := by
  obtain ⟨pc', kd⟩ := e
  cases kd <;> simp only [okPollAt, Mma.cls, and_self]
  rename_i m' par ok acq sc
  cases ok
  · simp
  · exact absurd ⟨m', par, acq, sc, rfl⟩ h

theorem ord_inPass {s : Mma.Site} {l : Bool} (h : InPass l s) : s.ord = if l then 100 else 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  subst h1
  cases s <;> simp_all [Mma.Site.late, Mma.Site.pipe, Mma.Site.early, Mma.Site.ord]
  all_goals rfl

/-- The place across a step that passes no poll. -/
theorem ord_next {d d' : Mma.D} {e : Event} (hev : Mma.Ev p L g d e)
    (hub : ∀ f, e.kind ≠ .ub f) (hok : ¬ ∃ m par acq sc, e.kind = .wait m par true acq sc)
    (hn : Mma.succ p L g d e = some (some d')) :
    pqStep 1000 d.site.ord d'.site.ord 0 = true := by
  by_cases hpipe : d.site.pipe = true
  · obtain ⟨s, v⟩ := d
    obtain ⟨pc, kd⟩ := e
    simp only at hpipe
    cases s <;> simp only [Mma.Site.pipe, Bool.false_eq_true] at hpipe
    case wt k | mw b ld =>
      cases kd <;> simp only [Mma.succ, reduceCtorEq, Option.some.injEq] at hn
      rename_i ok _ _
      cases ok
      · subst hn; exact pqStep_refl _
      · exact absurd ⟨_, _, _, _, rfl⟩ hok
    case sh k =>
      cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
      obtain ⟨x, rfl⟩ := w32_some hn
      exact sh_step k
    case eq b =>
      cases kd <;> simp only [Mma.succ, reduceCtorEq, Option.some.injEq] at hn
      subst hn
      split
      · exact (eq_step b).1
      · exact (eq_step b).2
    case qk b j =>
      simp only [Mma.succ, Option.some.injEq] at hn
      subst hn
      exact qk_step b j
    case ep b =>
      cases kd <;> simp only [Mma.succ, reduceCtorEq, Option.some.injEq] at hn
      subst hn
      split
      · exact (ep_step b).1
      · exact (ep_step b).2
    case pv b j =>
      simp only [Mma.succ, Option.some.injEq] at hn
      subst hn
      exact pv_step b j
    case ce c =>
      cases kd <;> simp only [Mma.succ, reduceCtorEq, Option.some.injEq] at hn
      subst hn
      split
      · exact (ce_step c).1
      · exact ((ce_step c).2 _ TraceMma.ceNext_ord).1
    case cm c =>
      simp only [Mma.succ, Option.some.injEq] at hn
      subst hn
      exact ((ce_step c).2 _ TraceMma.ceNext_ord).2
  · by_cases hea : d.site.early = true
    · obtain ⟨s, v⟩ := d
      obtain ⟨pc, kd⟩ := e
      rcases early_of hea with hs | hs | hs <;> simp only at hs <;> subst hs
      · simp only [Mma.succ, Option.some.injEq] at hn; subst hn; exact pqStep_refl _
      · cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
        split at hn
        · simp only [Option.some.injEq] at hn; subst hn; exact pqStep_refl _
        · cases hn
      · cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
        obtain ⟨x, rfl⟩ := w32_some hn
        have hP : InPass false (Mma.passStart p L g false
            ⟨.bcast, { v with qd := Mma.qinit x }⟩).site := by
          simp only [Mma.passStart, Bool.false_eq_true, ↓reduceIte]
          split <;> exact ⟨rfl, rfl, rfl⟩
        rw [ord_inPass hP]
        exact pqStep_refl _
    · have hP0 : InPass d.site.late d.site := ⟨rfl, by simpa using hpipe, by simpa using hea⟩
      by_cases hu : d.site = .uk
      · obtain ⟨s, v⟩ := d
        obtain ⟨pc, kd⟩ := e
        simp only at hu; subst hu
        cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
        split at hn
        · obtain ⟨x, rfl⟩ := w32_some hn; exact (by decide : pqStep 1000 0 1 0 = true)
        · cases hn
      · have hP := next_inPass hP0 hu hn
        rw [ord_inPass hP0, ord_inPass hP]
        exact pqStep_refl _

theorem pollO_96 (r : Nat) (k : Fin 10) :
    decide (Mma.pollO r (.wt k) = 96) = decide (k.val = 4 ∨ k.val = 8) := by
  fin_cases k <;> simp [Mma.pollO] <;> omega

/-- **The polls' rounds across a step.** -/
theorem pollQ_next (hp : Pre p L m) {d d' : Mma.D} {e : Event} {n : Mma.Cnt → Nat} {r : Nat}
    {w : Bool} {nn : Nat} {c : Nat → Nat} (hQ : TraceMma.RQ p L g d.site d.v n r w)
    (hev : Mma.Ev p L g d e) (hub : ∀ f, e.kind ≠ .ub f) (hpc : e.pc = d.site.pc)
    (hn : Mma.succ p L g d e = some (some d'))
    (hP : ∀ x ∈ pollOrds, PQ x d.site.ord nn (c x)) :
    ∀ x ∈ pollOrds, PQ x d'.site.ord
      (nn + if Mma.cls L g (.acquire (Mma.bl L g 96)) e then 1 else 0)
      (c x + if okPollAt (pcOf x) e then 1 else 0) := by
  by_cases hok : ∃ m par acq sc, e.kind = .wait m par true acq sc
  · obtain ⟨ml, par, acq, sc, hk⟩ := hok
    obtain ⟨s, v⟩ := d
    obtain ⟨pc, kd⟩ := e
    simp only at hk hpc
    subst hk hpc
    cases s
    case wt k =>
      simp only [Mma.succ, Option.some.injEq, ↓reduceIte] at hn
      subst hn
      have hml : ml = Mma.bl L g (Mma.pollO r (.wt k)) := by
        rw [← (TraceMma.poll_wt hp k hQ).1]
        simp only [Mma.Ev] at hev
        rcases hev with ⟨ok', h⟩ | ⟨f, h⟩ <;> simp only [Kind.wait.injEq, reduceCtorEq] at h
        exact h.1
      have h2 : (if Mma.cls L g (.acquire (Mma.bl L g 96))
          ⟨(Mma.Site.wt k).pc, .wait ml par true acq sc⟩ then 1 else 0) =
          if k.val = 4 ∨ k.val = 8 then 1 else 0 := by
        simp only [Mma.cls, hml, TraceMma.bl_inj]
        rw [pollO_96]
        simp only [decide_eq_true_eq]
      intro x hx
      have h1 : (if okPollAt (pcOf x) ⟨(Mma.Site.wt k).pc, .wait ml par true acq sc⟩ then 1
          else 0) = if x = (Mma.Site.wt k).ord then 1 else 0 := by
        simp only [okPollAt, wt_pc k x hx, decide_eq_true_eq]
      rw [h1, h2]
      exact pq_step (wt_step k) hP x hx
    case mw b ld =>
      simp only [Mma.succ, Option.some.injEq, ↓reduceIte] at hn
      subst hn
      have hml : ml = Mma.bl L g (Mma.pollO r (.mw b ld)) := by
        rw [← (TraceMma.poll_mw hp b ld hQ).1]
        simp only [Mma.Ev] at hev
        rcases hev with ⟨ok', h⟩ | ⟨f, h⟩ <;> simp only [Kind.wait.injEq, reduceCtorEq] at h
        exact h.1
      have h2 : (if Mma.cls L g (.acquire (Mma.bl L g 96))
          ⟨(Mma.Site.mw b ld).pc, .wait ml par true acq sc⟩ then 1 else 0) = 0 := by
        simp only [Mma.cls, hml, TraceMma.bl_inj, Mma.pollO]
        split <;> simp
      intro x hx
      have h1 : (if okPollAt (pcOf x) ⟨(Mma.Site.mw b ld).pc, .wait ml par true acq sc⟩ then 1
          else 0) = if x = (Mma.Site.mw b ld).ord then 1 else 0 := by
        simp only [okPollAt, mw_pc b ld x hx, decide_eq_true_eq]
      rw [h1, h2]
      exact pq_step (mw_step b ld) hP x hx
    all_goals exfalso
    all_goals simp only [Mma.Ev] at hev
    all_goals shape_destructR hev <;> simp_all
  · have h0 := not_okwait (L := L) (g := g) hok
    intro x hx
    rw [(h0 (pcOf x) (Mma.bl L g 96)).1, (h0 0 (Mma.bl L g 96)).2]
    simpa using pq_same (ord_next hev hub hok hn) hP x hx

end PollStep

/-! ## The MMA warp along its trace -/

section Lift
variable {m : Mem0} {X : Execution} {S : CollSched L}
open Thread

/-- **The MMA warp's invariant**: at the startup part, the startup's counts and no ledger event
since the role's entry `k0`; at a state of the machine before an event, if the lane's earlier
collectives received the scheduled values, the reference values (`MFits`) and the reference
invariant of the pipeline (`TraceMma.Ref`) with the ledger counts since `k0`. -/
@[expose] def Inv (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (g : Nat) :
    Mma.Start ⊕ (Σ _ : Unit, Mma.D) → Nat → Prop
  | .inl _, k => ∃ k0 ≤ k, shc X g k = 3 ∧ vtc X g k = 0 ∧
      (∀ c, c ≠ .bar → cntD L X g k0 k c = 0) ∧
      ∀ x ∈ pollOrds, pollRound (pcOf x) ((X.tr g).take k) = 0
  | .inr ⟨_, d⟩, k => ∃ k0 ≤ k, k < (X.tr g).length → RecvBefore L X S g k →
      MFits p L g d (shc X g k) (vtc X g k) ∧ TraceMma.Ref p L g d (cntD L X g k0 k) ∧
      ∀ x ∈ pollOrds, PQ x d.site.ord (cntD L X g k0 k (.acquire (Mma.bl L g 96)))
        (pollRound (pcOf x) ((X.tr g).take k))

/-- The startup part's events count in no class. -/
theorem s_quiet (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {s : Mma.Start} (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inl s⟩)))
    {e : Event} (he : X.get (g, k) = some e) (hx : s.exit = none) :
    Execution.isShfl e = false ∧ isVoteE e = false ∧ (∀ c, Mma.cls L g c e = false ∨ c = .bar) ∧
      ∀ pc, okPollAt pc e = false := by
  by_cases hub : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hub
    obtain ⟨pc, kd⟩ := e
    simp only at hf; subst hf
    exact ⟨rfl, rfl, fun c => by cases c <;> simp [Mma.cls], fun _ => rfl⟩
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he (fun f h => hub ⟨f, h⟩) hσ
  rcases TraceMma.start_event hp hat hc hf hx with ⟨-, _, h⟩ | ⟨-, h⟩ | ⟨-, _, h⟩ <;> subst h <;>
    exact ⟨rfl, rfl, fun c => by cases c <;> simp [Mma.cls], fun _ => rfl⟩

theorem inv_code {k : Nat} {k0 : Nat} (hk : k0 ≤ k) (h3 : shc X g k = 3) (h0 : vtc X g k = 0)
    (hc : ∀ c, c ≠ .bar → cntD L X g k0 k c = 0)
    (hq : ∀ x ∈ pollOrds, pollRound (pcOf x) ((X.tr g).take k) = 0) :
    Inv p L X S g (.inr ⟨(), ⟨.bar1, {}⟩⟩) k :=
  ⟨k0, hk, fun _ _ => ⟨by simp [MFits, Mma.Site.early, h3, h0],
    ref_congr TraceMma.ref_init fun c h => hc c h, fun x hx => by
      rw [hq x hx, hc _ (by simp)]
      unfold PQ
      split <;> simp [Rq, Gq, Lt, Mma.Site.ord]⟩⟩

/-- **The MMA warp's invariant along its trace.** -/
theorem inv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : MmaSched p L S) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .mma) :
    ∀ k (d : (roleCtl p L g .mma).D), k ≤ (X.tr g).length →
      Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, d⟩)) → Inv p L X S g d k := by
  refine lift (R := roleCtl p L) (i := .mma) (fun d k => Inv p L X S g d k) ?_ ?_
  · intro k s e hσ he h1
    obtain ⟨h3, h0⟩ := entry_counts hp hX hg hσ he h1
    refine ⟨k + 1, le_refl _, h3, h0, fun c _ => cntD_self _ c, fun x _ => ?_⟩
    exact TraceStart.start_countP hp hX hg hσ (okPollAt (pcOf x))
      (fun j e _ hk => by
        rcases hk with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
          obtain ⟨pc, kd⟩ := e <;> simp only at h <;> subst h <;> rfl)
      (fun e x h => by obtain ⟨pc, kd⟩ := e; simp only at h; subst h; rfl)
  · intro k d e d' hσ hP he hn
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    rcases d with s | ⟨u, d0⟩
    · obtain ⟨k0, hk0, h3, h0, hc, hq⟩ := hP
      have hx : s.exit = none := by
        cases s <;> first | rfl | (simp [Mma.S] at hn)
      obtain ⟨q1, q2, q3, q4⟩ := s_quiet hp hX hσ he hx
      have hq' : ∀ x ∈ pollOrds, pollRound (pcOf x) ((X.tr g).take (k + 1)) = 0 := fun x hx => by
        rw [Thread.take_succ he, pollRound_snoc, hq x hx, q4]; rfl
      have hs3 : shc X g (k + 1) = 3 := by
        simp only [shc] at h3 ⊢; rw [countP_succ he, h3, q1]; rfl
      have hv0 : vtc X g (k + 1) = 0 := by
        simp only [vtc] at h0 ⊢; rw [countP_succ he, h0, q2]; rfl
      have hc' : ∀ c, c ≠ .bar → cntD L X g k0 (k + 1) c = 0 := fun c hcb => by
        rw [cntD_succ he hk0 c hcb, SiteMachine.bump, hc c hcb]
        rcases q3 c with h | h
        · rw [h]; rfl
        · exact absurd h hcb
      change ((Mma.S p L g).next s e).map _ = _ at hn
      cases s <;> simp only [Mma.S, Option.map_some, Option.some.injEq] at hn
      · subst hn; exact ⟨k0, by omega, hs3, hv0, hc', hq'⟩
      · split at hn <;> subst hn
        · exact ⟨k0, by omega, hs3, hv0, hc', hq'⟩
        · exact inv_code (by omega) hs3 hv0 hc' hq'
      · subst hn; exact inv_code (by omega) hs3 hv0 hc' hq'
      · cases hn
    · change (Mma.succ p L g d0 e).map _ = _ at hn
      rcases hx : Mma.succ p L g d0 e with _ | _ | d1 <;> rw [hx] at hn <;>
        simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hn
      subst hn
      obtain ⟨k0, hk0, hP⟩ := hP
      refine ⟨k0, by omega, fun hlt hrb => ?_⟩
      have hrb' : RecvBefore L X S g k := fun i hi => hrb i (by omega)
      obtain ⟨hF, hJ, hPQ⟩ := hP hk hrb'
      have hub := Thread.not_last hX he hlt
      obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
      have hev : Mma.Ev p L g d0 e := Mma.shape hp hat hc hf
      have hE : TraceMma.ExpectElect L g (cntD L X g k0 k) e :=
        expect_elect hX hg he (fun mk inst ld h => ev_elect_mask hev h)
      have hRA : TraceMma.RecvAt d0 e := by
        intro md a b c rv o' hk' hs
        obtain ⟨pc, kd⟩ := e
        simp only at hk'
        subst hk'
        rcases hs with hs | ⟨j, hs⟩
        · exact recv_bcast hp hS hg hr hrb he hF hs hev
        · exact recv_sh hp hS hg hr hrb he hF hJ hs hev
      have hb : ∀ c, c ≠ .bar → cntD L X g k0 (k + 1) c =
          SiteMachine.bump (Mma.cls L g) (cntD L X g k0 k) e c := cntD_succ he hk0
      have hJ' := ref_congr (TraceMma.ref_step hp hJ hE hRA hev hub hx) hb
      have hPQ' : ∀ x ∈ pollOrds, PQ x d1.site.ord
          (cntD L X g k0 (k + 1) (.acquire (Mma.bl L g 96)))
          (pollRound (pcOf x) ((X.tr g).take (k + 1))) := by
        obtain ⟨r, w, hQ, -⟩ := hJ
        have := pollQ_next hp hQ hev hub (PTX.Proof.fires_event_pc hf) hx hPQ
        intro x hx'
        rw [hb _ (by simp), SiteMachine.bump, Thread.take_succ he, pollRound_snoc]
        exact this x hx'
      refine ⟨?_, hJ', hPQ'⟩
      have hExp : ∀ ns', shc X g k = ns' + off p L g d0 → Expect p L g (pi d0) ns' e := by
        intro ns' hns
        by_cases hpipe : d0.site.pipe = true
        · obtain ⟨pc, kd⟩ := e
          simp only [Expect, pi_site, piS_pipe hpipe]
        · have hea : d0.site.early = false ∨ d0.site.early = true := by
            cases d0.site.early <;> simp
          rcases hea with hea | hea
          · obtain ⟨ns'', hns'', hF', -⟩ := mfits_elim hea hF
            have hoff : off p L g d0 = offL p L g d0.site.late := by
              simp only [off, offL]; simp at hpipe; simp [hpipe]
            obtain rfl : ns' = ns'' := by omega
            exact mexpect hp hI hS hg hr he hF' (by rw [colls_eq, hns, hoff]; omega) hev
              (fun _ => hrb)
          · rcases early_of hea with h | h | h <;> obtain ⟨pc, kd⟩ := e <;>
              simp only [Expect, pi_site, h, piS]
      have hUk : d0.site = .uk → ∀ pc a bs, e = ⟨pc, .rd a bs⟩ →
          rebuild 3 bs = .ok (.bits 32 (Mma.ukv p (Mma.chosen d0.v.sc))) := by
        intro hs pc a bs hee
        subst hee
        obtain ⟨ns', -, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
        exact uk_read hp hU hF' hs he hev
      have h2 := mfits_next hp hF hJ hExp hUk hev hx
      have hs1 := countP_succ (X := X) he Execution.isShfl
      have hv1 := countP_succ (X := X) he isVoteE
      simp only [shc, vtc] at h2 ⊢
      rw [hs1, hv1]
      exact h2

end Lift

/-! ## The MMA warp's ledger -/

section Ledger
variable {m : Mem0} {X : Execution} {S : CollSched L}
open Thread

/-- A shuffle of a scan state that holds the reference values is the scheduled one. -/
theorem scan_shfl (hp : Pre p L m) {d : Mma.D} {ns nv pc : Nat} {md : ShflMode} {a r : Value}
    {b c : Nat} {o : Bool} (hF : TraceScan.Fits p L g (pi d) ns nv)
    (hev : Mma.Ev p L g d ⟨pc, .shfl md a b c r o⟩)
    (hs : (∃ k, d.site = .down k) ∨ (∃ k j, d.site = .up k j) ∨ (∃ k, d.site = .total k) ∨
      (∃ l, d.site = .pre l) ∨ (∃ l, d.site = .tiles l)) :
    ns + nv + offL p L g d.site.late < mmaTotal p L g ∧
      mmaColl p L g (ns + nv + offL p L g d.site.late) = .shfl a := by
  rcases hs with ⟨k, hs⟩ | ⟨k, j, hs⟩ | ⟨k, hs⟩ | ⟨l, hs⟩ | ⟨l, hs⟩ <;>
    simp only [Mma.Ev, hs] at hev <;> obtain ⟨_, _, h⟩ := hev <;>
    simp only [Kind.shfl.injEq] at h <;> obtain ⟨-, rfl, -⟩ := h <;>
    simp only [TraceScan.Fits, pi_site, hs, piS] at hF <;> simp only [hs, Mma.Site.late]
  · obtain ⟨r, n0, v0, hP, hR, hns, hnv, -, hw⟩ := hF
    obtain ⟨h1, h2⟩ := mcolls_round hp hP hR.1 (j := 0) (by decide) g rfl
    rw [scanLate_eq]
    refine ⟨by omega, ?_⟩
    rw [show ns + nv = n0 + v0 + (7 * r + 0) by omega, h2]
    simp only [pi_w] at hw
    simp [roundColl, hw]
  · obtain ⟨r, n0, v0, hP, hR, hns, hnv, -, hRV⟩ := hF
    obtain ⟨h1, h2⟩ := mcolls_round hp hP hR.1 (j := j.val + 1) (by omega) g rfl
    rw [scanLate_eq]
    refine ⟨by omega, ?_⟩
    rw [show ns + nv = n0 + v0 + (7 * r + (j.val + 1)) by omega, h2, partialAt_pi,
      partialAt_eq hRV]
    simp [roundColl]
  · obtain ⟨r, n0, v0, hP, hR, hns, hnv, -, hRV⟩ := hF
    obtain ⟨h1, h2⟩ := mcolls_round hp hP hR.1 (j := 6) (by omega) g rfl
    rw [scanLate_eq]
    refine ⟨by omega, ?_⟩
    rw [show ns + nv = n0 + v0 + (7 * r + 6) by omega, h2, prefixD_pi, prefixD_eq hRV]
    simp [roundColl]
  · obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV, hB, h0⟩ := hF
    simp only [pi_bal] at hB h0
    rw [hB.unique (balOf_balv _)] at h0
    obtain ⟨h1, h2⟩ := passColl_pre (l := laneOf L g) hp hEV.1 hEV.2.2.2.2 h0
    obtain ⟨h3, h4⟩ := mmaColl_pass hp hP rfl h1
    refine ⟨by omega, ?_⟩
    rw [show ns + nv = n0 + v0 + (7 * (R + 1) + 1) by omega, h4, h2, prefixD_pi, prefixD_eq hRV]
  · obtain ⟨R, n0, v0, hP, hEV, hns, hnv, hRV, hB, -⟩ := hF
    simp only [pi_bal] at hB hns
    rw [hB.unique (balOf_balv _)] at hns
    have hsel := selN_pos (balv p (g / L.block) l R)
    obtain ⟨h1, h2⟩ := passColl_tiles (l := laneOf L g) hp hEV.1 hEV.2.2.2.2
    obtain ⟨h3, h4⟩ := mmaColl_pass hp hP rfl h1
    refine ⟨by omega, ?_⟩
    rw [show ns + nv = n0 + v0 + (7 * (R + 1) + selN (balv p (g / L.block) l R)) by omega, h4,
      h2, ← pi_tl, hRV.1]

/-- **A shuffle of a state that holds the reference values is the scheduled one.** -/
theorem mfits_shfl (hp : Pre p L m) {d : Mma.D} {n : Mma.Cnt → Nat} {ns nv pc : Nat}
    {md : ShflMode} {a r : Value} {b c : Nat} {o : Bool} (hF : MFits p L g d ns nv)
    (hJ : TraceMma.Ref p L g d n) (hev : Mma.Ev p L g d ⟨pc, .shfl md a b c r o⟩) :
    ns + nv < mmaTotal p L g ∧ mmaColl p L g (ns + nv) = .shfl a ∧ ∃ x, a = .bits 32 x := by
  have hw : ∃ x, a = .bits 32 x := by
    cases hs : d.site <;> simp only [Mma.Ev, hs] at hev <;> shape_destructR hev <;>
      simp_all
  suffices h : ns + nv < mmaTotal p L g ∧ mmaColl p L g (ns + nv) = .shfl a from ⟨h.1, h.2, hw⟩
  cases hs : d.site
  case bcast =>
    simp only [MFits, hs, Mma.Site.early, ↓reduceIte] at hF
    obtain ⟨rfl, rfl⟩ := hF
    simp only [Mma.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    simp only [Kind.shfl.injEq] at hk
    obtain ⟨rfl, rfl, -⟩ := hk
    exact ⟨by unfold mmaTotal; omega, by simp [mmaColl]; rfl⟩
  case sh j =>
    obtain ⟨ns', hns, hF', hu⟩ := mfits_elim (by rw [hs]; rfl) hF
    have hs0 : piS d.site = .ready 0 := by rw [hs]; rfl
    obtain ⟨hpos, hk⟩ := pipe_pos hp hF' hs0
    obtain ⟨hB, -⟩ := blocks_eq hp hF' hs0 (hu (by rw [hs]; rfl))
    have hB' : Mma.Bs p L g d.v = mmaBlocks p L g := by simp only [Mma.Bs, mmaBlocks, hB]
    obtain ⟨r, w, hQ, -⟩ := hJ
    rw [hs] at hQ
    obtain ⟨hlt, hop⟩ := sh_op hQ hB'
    simp only [Mma.Ev, hs] at hev
    obtain ⟨recv, ok, hk'⟩ := hev
    simp only [Kind.shfl.injEq] at hk'
    obtain ⟨rfl, rfl, -⟩ := hk'
    have hoff : off p L g d = 1 + d.v.ps := by
      simp only [off, hs, Mma.Site.late, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte]
    have hpos' : ns + nv = 4 + passLen p (g / L.block) false + d.v.ps := by
      rw [hns, hoff]; omega
    rw [hpos']
    refine ⟨by unfold mmaTotal; rw [hk]; simp; omega, ?_⟩
    simp only [mmaColl]
    split_ifs <;> first | omega | (rw [← hop]; congr 3; omega)
  case down k | up k j | total k | pre l | tiles l =>
    obtain ⟨ns', hns, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
    have hoff : off p L g d = offL p L g d.site.late := by
      simp only [off, offL, hs, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte]
    rw [hns, hoff, show ns' + offL p L g d.site.late + nv = ns' + nv + offL p L g d.site.late by
      omega]
    first
      | exact scan_shfl hp hF' hev (.inl ⟨_, hs⟩)
      | exact scan_shfl hp hF' hev (.inr (.inl ⟨_, _, hs⟩))
      | exact scan_shfl hp hF' hev (.inr (.inr (.inl ⟨_, hs⟩)))
      | exact scan_shfl hp hF' hev (.inr (.inr (.inr (.inl ⟨_, hs⟩))))
      | exact scan_shfl hp hF' hev (.inr (.inr (.inr (.inr ⟨_, hs⟩))))
  all_goals exfalso; simp only [Mma.Ev, hs] at hev; shape_destructR hev <;> simp_all


/-- **A ballot of a state that holds the reference values is the scheduled one.** -/
theorem mfits_vote (hp : Pre p L m) {d : Mma.D} {ns nv pc mask : Nat} {a : Bool}
    {bal : BitVec 32} (hF : MFits p L g d ns nv) (hev : Mma.Ev p L g d ⟨pc, .vote mask a bal⟩) :
    ns + nv < mmaTotal p L g ∧ mmaColl p L g (ns + nv) = .vote a ∧ mask = 2 ^ 32 - 1 := by
  cases hs : d.site
  case vote l =>
    simp only [Mma.Ev, hs] at hev
    obtain ⟨_, h⟩ := hev
    simp only [Kind.vote.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    obtain ⟨ns', hns, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
    have hoff : off p L g d = offL p L g l := by
      simp only [off, offL, hs, Mma.Site.late, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte]
    simp only [TraceScan.Fits, pi_site, hs, piS] at hF'
    obtain ⟨R, n0, v0, hP, hEV, hns', hnv, hRV⟩ := hF'
    obtain ⟨h1, h2⟩ := passColl_vote (l := laneOf L g) hp hEV.1 hEV.2.2.2.2
    obtain ⟨h3, h4⟩ := mmaColl_pass hp hP rfl h1
    refine ⟨by omega, ?_, rfl⟩
    rw [show ns + nv = n0 + v0 + 7 * (R + 1) + offL p L g l by omega, h4, h2, votePred_pi,
      Epilogue.votePred, prefixD_eq hRV, hEV.2.2.2.1, hEV.2.1]
    rfl
  all_goals exfalso; simp only [Mma.Ev, hs] at hev; shape_destructR hev <;> simp_all

theorem mmaTotal_eq : mmaTotal p L g =
    epiTotal p L g + 1 + if picks p (g / L.block) then pipeLen p L g else 0 := by
  unfold mmaTotal epiTotal; split <;> omega

/-- **The return of a state that holds the reference values is after all its collectives.** -/
theorem mfits_exit (hp : Pre p L m) {d : Mma.D} {ns nv : Nat} {l : Bool}
    (hF : MFits p L g d ns nv) (hs : d.site = .exit l) : mmaTotal p L g ≤ ns + nv := by
  obtain ⟨ns', hns, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
  have hoff : off p L g d = offL p L g l := by
    simp only [off, offL, hs, Mma.Site.late, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte]
  have hE := fits_exit hp hF' (show (pi d).site = .exit l by simp [hs, piS])
  rw [mmaTotal_eq, hns, hoff]
  simp only [TraceScan.Fits, pi_site, hs, piS] at hF'
  obtain ⟨n0, v0, hP, R, hEnd, h⟩ := hF'
  obtain ⟨h1, h2⟩ := passStart_pos hp hP
  cases l
  · have hk : picks p (g / L.block) = false := by
      obtain rfl := endR_eq hp hEnd
      rcases h with ⟨hgx, -, -⟩ | ⟨bal, hB, hgx, -, -, hnp⟩
      · have hv : votes p (g / L.block) false = false := by simp [votes, hgx]
        simp [picks, hv]
      · obtain rfl := hB.unique (balOf_balv _)
        cases hk : picks p (g / L.block)
        · rfl
        · exfalso
          apply hnp rfl
          simp only [picks, Bool.and_eq_true] at hk
          exact ⟨end_endR hp, balOf_balv _, hgx, hk.2⟩
    simp only [hk, offL, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [h2 rfl, offL, ↓reduceIte]
    omega

theorem mev_mode {d : Mma.D} {pc : Nat} {md : VoteMode} {mask : Nat} {a v : Bool} :
    ¬ Mma.Ev p L g d ⟨pc, .voteMode md mask a v⟩ := by
  intro hev
  obtain ⟨s, w⟩ := d
  cases s <;> simp only [Mma.Ev] at hev <;> shape_destructR hev <;> simp_all

theorem mev_exit {d : Mma.D} {pc : Nat} (hev : Mma.Ev p L g d ⟨pc, .exit⟩) :
    ∃ l, d.site = .exit l := by
  obtain ⟨s, w⟩ := d
  cases s <;> simp only [Mma.Ev] at hev <;> try (shape_destructR hev <;> simp_all)

/-- The startup part makes no collective and no exit. -/
theorem s_kind (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {s : Mma.Start} (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inl s⟩)))
    {e : Event} (he : X.get (g, k) = some e) :
    (∀ pc md a b c r o, e ≠ ⟨pc, .shfl md a b c r o⟩) ∧
      (∀ pc mask a bal, e ≠ ⟨pc, .vote mask a bal⟩) ∧
      (∀ pc md mask a v, e ≠ ⟨pc, .voteMode md mask a v⟩) ∧ (∀ pc, e ≠ ⟨pc, .exit⟩) ∧
      ∀ pc ml par ok acq sc, e ≠ ⟨pc, .wait ml par ok acq sc⟩ := by
  have hk := (List.getElem?_eq_some_iff.mp he).1
  have hx : s.exit = none := by
    cases s
    · rfl
    · rfl
    · rfl
    · exact (not_enter hk.le hσ).elim
  by_cases hub : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hub
    obtain ⟨pc, kd⟩ := e
    simp only at hf; subst hf
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he (fun f h => hub ⟨f, h⟩) hσ
  rcases TraceMma.start_event hp hat hc hf hx with ⟨-, _, h⟩ | ⟨-, h⟩ | ⟨-, _, h⟩ <;> subst h <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp

/-- **The MMA warp's share of the collective ledger** (`TraceSched.RoleLedger`), for a schedule
that schedules the MMA warp as `mmaColl`, and the launch's cu_q and used-K words. -/
theorem roleLedger (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : MmaSched p L S) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .mma) : RoleLedger p L X S g .mma where
  shfl := by
    intro i d pc md a b c rr o hσ hrb he
    have hi := (List.getElem?_eq_some_iff.mp he).1
    rcases d with s | ⟨u, d0⟩
    · exact ((s_kind hp hX hσ he).1 _ _ _ _ _ _ _ rfl).elim
    obtain ⟨k0, -, hP⟩ := inv hp hX hI hU hS hg hr i _ hi.le hσ
    obtain ⟨hF, hJ, -⟩ := hP hi hrb
    obtain ⟨t, ins, o', hat, -, hc, hf⟩ := fires hp hX he (fun f h => by cases h) hσ
    have hev : Mma.Ev p L g d0 _ := Mma.shape hp hat hc hf
    obtain ⟨h1, h2, h3⟩ := mfits_shfl hp hF hJ hev
    rw [← colls_eq] at h1 h2
    obtain ⟨h4, h5⟩ := col_shfl ((col_of hS hg hr h1).trans h2)
    exact ⟨h4, h5.symm, (hS g hg hr).1 ▸ h1, h3⟩
  vote := by
    intro i d pc mask a bal hσ hrb he
    have hi := (List.getElem?_eq_some_iff.mp he).1
    rcases d with s | ⟨u, d0⟩
    · exact ((s_kind hp hX hσ he).2.1 _ _ _ _ rfl).elim
    obtain ⟨k0, -, hP⟩ := inv hp hX hI hU hS hg hr i _ hi.le hσ
    obtain ⟨hF, -, -⟩ := hP hi hrb
    obtain ⟨t, ins, o', hat, -, hc, hf⟩ := fires hp hX he (fun f h => by cases h) hσ
    have hev : Mma.Ev p L g d0 _ := Mma.shape hp hat hc hf
    obtain ⟨h1, h2, h3⟩ := mfits_vote hp hF hev
    rw [← colls_eq] at h1 h2
    obtain ⟨h4, h5⟩ := col_vote ((col_of hS hg hr h1).trans h2)
    exact ⟨h4, h3, h5.symm, (hS g hg hr).1 ▸ h1⟩
  mode := by
    intro i d pc md mask a v hσ hrb he
    rcases d with s | ⟨u, d0⟩
    · exact (s_kind hp hX hσ he).2.2.1 _ _ _ _ _ rfl
    obtain ⟨t, ins, o', hat, -, hc, hf⟩ := fires hp hX he (fun f h => by cases h) hσ
    exact mev_mode (Mma.shape hp hat hc hf)
  exit := by
    intro k d pc hσ hrb he
    have hk := (List.getElem?_eq_some_iff.mp he).1
    rcases d with s | ⟨u, d0⟩
    · exact ((s_kind hp hX hσ he).2.2.2.1 _ rfl).elim
    obtain ⟨k0, -, hP⟩ := inv hp hX hI hU hS hg hr k _ hk.le hσ
    obtain ⟨hF, -, -⟩ := hP hk hrb
    obtain ⟨t, ins, o', hat, -, hc, hf⟩ := fires hp hX he (fun f h => by cases h) hσ
    obtain ⟨l, hs⟩ := mev_exit (Mma.shape hp hat hc hf)
    rw [(hS g hg hr).1, colls_eq]
    exact mfits_exit hp hF hs

/-- The MMA machine gives a lane up only on a shuffle that returns no 32-bit word, or on a read
whose value is no 32-bit word. -/
private theorem succ_stop {d : Mma.D} {e : Event} (h : Mma.succ p L g d e = some none) :
    (∃ md a b c r o, e.kind = .shfl md a b c r o ∧ ∀ x, r ≠ .bits 32 x) ∨
      ∃ a bs v, e.kind = .rd a bs ∧ rebuild 3 bs = .ok v ∧ (∀ x, v ≠ .bits 32 x) ∧
        ((∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk) := by
  obtain ⟨pc, k⟩ := e
  obtain ⟨s, v⟩ := d
  cases s <;> simp only [Mma.succ] at h <;> (repeat' split at h) <;>
    simp_all [Mma.word32, Mma.afterTiles]
  all_goals (rintro x rfl; simp at h)

/-- **The MMA warp keeps its lanes** (given the schedule and the launch words). -/
theorem keepsAtR (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : MmaSched p L S) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .mma) : TraceSched.KeepsAtR p L X S g .mma := by
  intro k d e hσ hrb he hw hn
  have hk := (List.getElem?_eq_some_iff.mp he).1
  rcases d with s | ⟨u, d0⟩
  · change ((Mma.S p L g).next s e).map _ = _ at hn
    cases s <;> simp only [Mma.S, Option.map_some, Option.map_none, reduceCtorEq,
      Option.some.injEq] at hn
  change (Mma.succ p L g d0 e).map _ = _ at hn
  have hx : Mma.succ p L g d0 e = some none := by
    rcases hx : Mma.succ p L g d0 e with _ | _ | d1 <;> rw [hx] at hn <;> simp at hn ⊢
  rcases succ_stop hx with ⟨md, a, b, c, r, o, hk', hr'⟩ | ⟨a, bs, v, hk', hv, hr', hs⟩
  · obtain ⟨pc, kd⟩ := e
    simp only at hk'
    subst hk'
    obtain ⟨x, rfl⟩ := hw pc md a b c r o rfl
    exact hr' x rfl
  obtain ⟨k0, -, hP⟩ := inv hp hX hI hU hS hg hr k _ hk.le hσ
  obtain ⟨hF, -, -⟩ := hP hk hrb
  obtain ⟨pc, kd⟩ := e
  simp only at hk'
  subst hk'
  obtain ⟨t, ins, o', hat, -, hc, hf⟩ := fires hp hX he (fun f h => by cases h) hσ
  have hev : Mma.Ev p L g d0 _ := Mma.shape hp hat hc hf
  have hrd : ∃ y, rebuild 3 bs = .ok (.bits 32 y) := by
    rcases hs with ⟨k', hs⟩ | hs | hs | hs
    · obtain ⟨ns', hns, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
      have hoff : off p L g d0 = offL p L g d0.site.late := by
        simp only [off, offL, hs, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte]
      have hE := mexpect hp hI hS hg hr he hF' (by rw [colls_eq, hns, hoff]; omega) hev
        (fun h => by simp [isColl] at h)
      simp only [TraceScan.Fits, pi_site, hs, piS] at hF'
      obtain ⟨r', n0, v0, hP', hR', hns', -⟩ := hF'
      simp only [Expect, pi_site, hs, piS] at hE
      exact ⟨_, hE r' n0 v0 hP' hR' hns'⟩
    · obtain ⟨ns', hns, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
      have hoff : off p L g d0 = offL p L g d0.site.late := by
        simp only [off, offL, hs, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte]
      have hE := mexpect hp hI hS hg hr he hF' (by rw [colls_eq, hns, hoff]; omega) hev
        (fun h => by simp [isColl] at h)
      simp only [Expect, pi_site, hs, piS] at hE
      exact ⟨_, hE⟩
    · obtain ⟨ns', hns, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
      have hoff : off p L g d0 = offL p L g d0.site.late := by
        simp only [off, offL, hs, Mma.Site.pipe, Bool.false_eq_true, ↓reduceIte]
      have hE := mexpect hp hI hS hg hr he hF' (by rw [colls_eq, hns, hoff]; omega) hev
        (fun h => by simp [isColl] at h)
      simp only [Expect, pi_site, hs, piS] at hE
      exact ⟨_, hE⟩
    · obtain ⟨ns', -, hF', -⟩ := mfits_elim (by rw [hs]; rfl) hF
      exact ⟨_, uk_read hp hU hF' hs he hev⟩
  obtain ⟨y, hy⟩ := hrd
  rw [hy] at hv
  cases hv
  exact hr' y rfl

theorem pc_bcast_sh {s : Mma.Site} (hsh : mshS s = true)
    (hpc : s.pc = 1916 ∨ ∃ j : Fin 14, s.pc = (Mma.Site.sh j).pc) :
    s = .bcast ∨ ∃ j, s = .sh j := by
  cases s <;> simp only [mshS, Bool.false_eq_true] at hsh
  case bcast => exact .inl rfl
  case sh j => exact .inr ⟨j, rfl⟩
  all_goals exfalso
  case down k | total k =>
    rcases hpc with h | ⟨j, h⟩
    · cases k <;> simp [Mma.Site.pc] at h
    · cases k <;> fin_cases j <;> simp [Mma.Site.pc] at h
  case up k i =>
    rcases hpc with h | ⟨j, h⟩
    · cases k <;> fin_cases i <;> simp [Mma.Site.pc] at h
    · cases k <;> fin_cases i <;> fin_cases j <;> simp [Mma.Site.pc] at h
  case pre l | tiles l =>
    rcases hpc with h | ⟨j, h⟩
    · cases l <;> simp [Mma.Site.pc] at h
    · cases l <;> fin_cases j <;> simp [Mma.Site.pc] at h

/-- **An MMA lane's Q and pipeline broadcasts receive their own operand**, given that every
lane's collectives received the scheduled values (discharges `MmaRecv`, CR-WP3-3). -/
theorem mmaRecv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hI : InputWords p X) (hU : UsedKWords p X)
    (hS : MmaSched p L S) (hrb : ∀ g k, RecvBefore L X S g k) :
    ∀ g k pc md a b c r o, g < L.threads → Iface.IsMma L g →
      X.get (g, k) = some ⟨pc, .shfl md a b c r o⟩ →
      (pc = Mma.Site.pc .bcast ∨ ∃ j, pc = Mma.Site.pc (.sh j)) → r = a := by
  intro g k pc md a b c r o hg hm he hpc
  have hk := (List.getElem?_eq_some_iff.mp he).1
  have hw : Thread.warp L g = 12 := hm
  have hr : Role.ofWarp (Thread.warp L g) = .mma := by rw [hw]; decide
  have hpc' : pc = 1916 ∨ ∃ j : Fin 14, pc = Mma.Site.pc (.sh j) := by
    rcases hpc with h | h
    · exact .inl h
    · exact .inr h
  rcases start_or_role hp hX ht he (fun f h => by cases h) with ⟨s, hσ⟩ | hq
  · exfalso
    have hE := start_ev hp hX he (fun f h => by cases h) hσ
    have hx := Thread.inl_exit (R := roleCtl p L) hσ
    have hpe := Frame.event_pc (Thread.ctlSound hp) hX he hσ (.inr fun pc f h => by cases h)
    change pc = s.site.pc at hpe
    obtain ⟨site, x1, x2, x3⟩ := s
    cases site with
    | sh j =>
      rcases j with ⟨_ | _ | _ | j, hj⟩
      all_goals simp only [Startup.Site.pc] at hpe
      all_goals first
        | omega
        | (subst hpe; rcases hpc' with h | ⟨j, h⟩ <;> revert h <;> (try revert j) <;> decide)
    | enter r' => simp [Thread.exit] at hx
    | _ =>
      simp only [Startup.Ev] at hE
      rcases hE with ⟨_, _, -, h⟩ | ⟨_, h⟩ <;> cases h
  obtain ⟨-, d, hσ⟩ := hr ▸ hq
  rcases d with s | ⟨u, d0⟩
  · exact ((s_kind hp hX hσ he).1 _ _ _ _ _ _ _ rfl).elim
  obtain ⟨k0, -, hP⟩ := inv hp hX hI hU hS hg hr k _ hk.le hσ
  obtain ⟨hF, hJ, -⟩ := hP hk (hrb g k)
  obtain ⟨t, ins, o', hat, -, hc, hf⟩ := fires hp hX he (fun f h => by cases h) hσ
  have hev : Mma.Ev p L g d0 _ := Mma.shape hp hat hc hf
  have hpe : pc = d0.site.pc := PTX.Proof.fires_event_pc hf
  have hsite : d0.site = .bcast ∨ ∃ j, d0.site = .sh j := by
    have hm : mshS d0.site = true := by
      have := (mev_counts hev).1
      simp only [sh, Execution.isShfl, ↓reduceIte] at this
      split at this <;> simp_all
    rw [hpe] at hpc'
    exact pc_bcast_sh hm hpc'
  rcases hsite with hs | ⟨j, hs⟩
  · exact recv_bcast hp hS hg hr (hrb g (k + 1)) he hF hs hev
  · exact recv_sh hp hS hg hr (hrb g (k + 1)) he hF hJ hs hev

/-! ## The MMA warp's polls -/

/-- The pipeline's loop rounds of CTA `c`. -/
@[expose] def nLoopC (p : Params) (L : Launch) (c : Nat) : Nat := nLoop p L (c * L.block)

/-- **The MMA warp's poll schedule**: its poll at site `s` in round `n` (its successful polls at
the site before) of CTA `c` is of the barrier at offset `Mma.pollO r s` with the parity of the
lane's earlier successful polls of it, for the loop rounds `r` done: `n` before the tail, the
tile's loop rounds in it. -/
@[expose] def pollR (p : Params) (L : Launch) (c : Nat) (s : Mma.Site) (n : Nat) : Loc × Nat :=
  let r := if 60 ≤ s.ord then nLoopC p L c else n
  (⟨.shared, c, L.sharedBase + Mma.pollO r s⟩, Mma.acqAt s.ord r (Mma.pollO r s) % 2)

/-- The pipeline's poll site at position `pc` (`mw b false` for the PV block polls). -/
@[expose] def pollSite : Nat → Mma.Site
  | 2141 => .wt 0 | 2145 => .wt 1 | 2210 => .wt 2 | 2294 => .wt 3 | 2297 => .wt 4
  | 2352 => .wt 5 | 2419 => .wt 6 | 2545 => .wt 7 | 2548 => .wt 8 | 2595 => .wt 9
  | 2335 => .mw 0 false | 2450 => .mw 1 false | 2586 => .mw 2 false | 2626 => .mw 3 false
  | _ => .bar1

/-- **The MMA warp's poll schedule by position** (for the coordinator's `R (c, 12)`). -/
@[expose] def mmaPollR (p : Params) (L : Launch) (c pc n : Nat) : Loc × Nat :=
  pollR p L c (pollSite pc) n

theorem mmaPollR_spec {s : Mma.Site} (hs : Mma.isPoll s = true) (c n : Nat) :
    mmaPollR p L c s.pc n = pollR p L c s n := by
  cases s <;> simp only [Mma.isPoll, Bool.false_eq_true] at hs
  case wt k => fin_cases k <;> rfl
  case mw b ld => fin_cases b <;> cases ld <;> rfl

theorem nLoop_cta (hp : Pre p L m) : nLoop p L g = nLoopC p L (g / L.block) := by
  have hb : 0 < L.block := by rw [hp.block]; decide
  unfold nLoopC nLoop
  rw [mmaBlocks_warp (p := p) (h := g / L.block * L.block) (by rw [Nat.mul_div_cancel _ hb])]

theorem poll_ord {s : Mma.Site} (hs : Mma.isPoll s = true) :
    s.ord ∈ pollOrds ∧ pcOf s.ord = s.pc := by
  cases s <;> simp only [Mma.isPoll, Bool.false_eq_true] at hs
  case wt k => fin_cases k <;> decide
  case mw b ld => fin_cases b <;> cases ld <;> decide

theorem pcOf_inj {x y : Nat} (hx : x ∈ pollOrds) (hy : y ∈ pollOrds) (h : pcOf x = pcOf y) :
    x = y := by
  simp only [pollOrds, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> simp_all [pcOf]

/-- A wait of the MMA role is a poll of the pipeline at its site. -/
theorem wait_site (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {k pc : Nat} {ml : Loc} {par : Nat} {ok acq : Bool} {sc : MbarScope}
    {d : (roleCtl p L g .mma).D} (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, d⟩)))
    (he : X.get (g, k) = some ⟨pc, .wait ml par ok acq sc⟩) :
    ∃ d0 : Mma.D, d = .inr ⟨(), d0⟩ ∧ Mma.isPoll d0.site = true ∧ pc = d0.site.pc ∧
      ml = Mma.pollLoc L g d0 ∧ par = Mma.pollPar L d0 := by
  rcases d with s | ⟨u, d0⟩
  · exact ((s_kind hp hX hσ he).2.2.2.2 _ _ _ _ _ _ rfl).elim
  obtain ⟨t, ins, o', hat, -, hc, hf⟩ := fires hp hX he (fun f h => by cases h) hσ
  have hev : Mma.Ev p L g d0 _ := Mma.shape hp hat hc hf
  have hpoll : Mma.isPoll d0.site = true := by
    cases hs : d0.site <;> simp only [Mma.isPoll]
    all_goals exfalso
    all_goals simp only [Mma.Ev, hs] at hev
    all_goals shape_destructR hev <;> simp_all
  refine ⟨d0, rfl, hpoll, PTX.Proof.fires_event_pc hf, ?_⟩
  rcases TraceMma.ev_poll hpoll hev with ⟨ok', h⟩ | ⟨f, h⟩ <;>
    simp only [Kind.wait.injEq, reduceCtorEq] at h
  exact ⟨h.1, h.2.1⟩

/-- **The round of a poll**: the loop rounds done at a loop poll, none at another. -/
theorem poll_round {d : Mma.D} {n : Mma.Cnt → Nat} {r : Nat} {w : Bool} {c : Nat}
    (hQ : TraceMma.RQ p L g d.site d.v n r w) (hs : Mma.isPoll d.site = true)
    (hP : PQ d.site.ord d.site.ord (n (.acquire (Mma.bl L g 96))) c) :
    c = if 20 ≤ d.site.ord ∧ d.site.ord < 60 then r else 0 := by
  have h96 := hQ.1.acq 96
  have hpre := hQ.1.pre
  have hx := (poll_ord hs).1
  rw [h96] at hP
  simp only [pollOrds, List.mem_cons, List.not_mem_nil, or_false] at hx
  generalize d.site.ord = x at *
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;>
    simp [PQ, Rq, Gq, Lt, Mma.acqAt, Mma.pq] at hP ⊢ <;> omega

/-- **The MMA warp's poll schedule** (`Facts.PollRow`) for the closed form `pollR`. -/
theorem pollRow (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : MmaSched p L S)
    {R : Nat × Nat → Nat → Nat → Loc × Nat}
    (hR : ∀ c n (s : Mma.Site), Mma.isPoll s = true → R (c, 12) s.pc n = pollR p L c s n) :
    Facts.PollRow p L X S R .mma := by
  intro g k pc ml par ok acq sc hg hq hrb he
  obtain ⟨hr, d, hσ⟩ := hq
  have hw : Thread.warp L g = 12 := by
    unfold Role.ofWarp at hr; split_ifs at hr; omega
  have hk := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨d0, rfl, hpoll, hpc, hml, hpar⟩ := wait_site hp hX hσ he
  obtain ⟨k0, -, hP⟩ := inv hp hX hI hU hS hg hr k _ hk.le hσ
  obtain ⟨hF, hJ, hPQ⟩ := hP hk (hrb k)
  obtain ⟨r, w, hQ, -⟩ := hJ
  obtain ⟨hord, hpcx⟩ := poll_ord hpoll
  have hc := poll_round hQ hpoll (hPQ _ hord)
  rw [hpcx] at hc
  have hloc : Mma.pollLoc L g d0 = Mma.bl L g (Mma.pollO r d0.site) ∧
      Mma.pollPar L d0 = Mma.acqAt d0.site.ord r (Mma.pollO r d0.site) % 2 := by
    obtain ⟨s, v⟩ := d0
    cases s <;> simp only [Mma.isPoll, Bool.false_eq_true] at hpoll
    case wt k => exact TraceMma.poll_wt hp k hQ
    case mw b ld => exact TraceMma.poll_mw hp b ld hQ
  have hrr : (if 60 ≤ d0.site.ord then nLoopC p L (g / L.block)
      else pollRound d0.site.pc ((X.tr g).take k)) = r := by
    by_cases h60 : 60 ≤ d0.site.ord
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h60), ← nLoop_cta hp]
      have hpipe : d0.site.pipe = true := by
        cases hs : d0.site <;> simp_all [Mma.isPoll, Mma.Site.pipe]
      obtain ⟨ns', -, hF', hu⟩ := mfits_elim (pipe_early hpipe).1 hF
      obtain ⟨hB, -⟩ := blocks_eq hp hF' (piS_pipe hpipe) (hu hpipe)
      have hB' : Mma.Bs p L g d0.v = mmaBlocks p L g := by simp only [Mma.Bs, mmaBlocks, hB]
      have hq : 60 ≤ d0.site.ord ∧ d0.site.ord < 100 := ⟨h60, by
        have := (poll_ord hpoll).1
        simp only [pollOrds, List.mem_cons, List.not_mem_nil, or_false] at this; omega⟩
      have ht := hQ.1.tail hq
      rw [hB'] at ht
      exact nLoop_tail ht
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h60), hc]
      by_cases h2 : 20 ≤ d0.site.ord ∧ d0.site.ord < 60
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        exact (hQ.1.pre (by omega)).symm
  have hcta : Iface.cta L g = g / L.block := rfl
  rw [hcta, hw, hpc, hR _ _ _ hpoll]
  simp only [pollR, hrr, hml, hpar, hloc.1, hloc.2, Nat.mod_mod]

theorem shAt_loop {x r r' : Nat} (hx : x ∈ pollOrds) (hl : 20 ≤ x ∧ x < 60) (h : r < r') :
    Mma.shAt x r < Mma.shAt x r' := by
  simp only [pollOrds, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;>
    simp [Mma.shAt, Mma.pq] at hl ⊢ <;> omega

/-- The round and the shuffles of a poll of the MMA role. -/
theorem poll_shc (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : MmaSched p L S)
    (hrb : ∀ g k, RecvBefore L X S g k) {k pc : Nat} {ml : Loc} {par : Nat} {ok acq : Bool}
    {sc : MbarScope} (hg : g < L.threads) (hq : InRole p L X g k .mma)
    (he : X.get (g, k) = some ⟨pc, .wait ml par ok acq sc⟩) :
    ∃ x r, x ∈ pollOrds ∧ pcOf x = pc ∧
      pollRound pc ((X.tr g).take k) = (if 20 ≤ x ∧ x < 60 then r else 0) ∧
      shc X g k = 3 + passLen p (g / L.block) false + Mma.shAt x r := by
  obtain ⟨hr, d, hσ⟩ := hq
  have hk := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨d0, rfl, hpoll, hpc, -, -⟩ := wait_site hp hX hσ he
  obtain ⟨k0, -, hP⟩ := inv hp hX hI hU hS hg hr k _ hk.le hσ
  obtain ⟨hF, hJ, hPQ⟩ := hP hk (hrb g k)
  obtain ⟨r, w, hQ, -⟩ := hJ
  obtain ⟨hord, hpcx⟩ := poll_ord hpoll
  have hc := poll_round hQ hpoll (hPQ _ hord)
  rw [hpcx, ← hpc] at hc
  have hpipe : d0.site.pipe = true := by
    cases hs : d0.site <;> simp_all [Mma.isPoll, Mma.Site.pipe]
  obtain ⟨hea, hla⟩ := pipe_early hpipe
  obtain ⟨ns', hns, hF', -⟩ := mfits_elim hea hF
  have hs0 := piS_pipe hpipe
  obtain ⟨hpos, -⟩ := pipe_pos hp hF' hs0
  have hnv : vtc X g k = 1 := by
    simp only [TraceScan.Fits, pi_site, hs0] at hF'
    obtain ⟨R, bal, ⟨-, -, hnv⟩, -, -⟩ := hF'
    exact hnv
  refine ⟨d0.site.ord, r, hord, hpc ▸ hpcx, hc, ?_⟩
  rw [hns]
  simp only [off, hla, hpipe, Bool.false_eq_true, ↓reduceIte, hQ.1.ps]
  omega

/-- **The MMA warp's polls of one site are ordered by round** (`Facts.PollOrd`): a lane in an
earlier round of a loop poll has made fewer shuffles (`V5.Domain.meet_poll_shfl`); the other
polls have one round. -/
theorem pollOrd (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : MmaSched p L S)
    (hrb : ∀ g k, RecvBefore L X S g k) : Facts.PollOrd p L X .mma := by
  intro g h k k' pc ml ml' par par' ok ok' acq acq' sc sc' hg hh _ hw hq hq' he he' _ hlt
  obtain ⟨x, r, hx, hpx, hc, hs⟩ := poll_shc hp hX hI hU hS hrb hg hq he
  obtain ⟨x', r', hx', hpx', hc', hs'⟩ := poll_shc hp hX hI hU hS hrb hh hq' he'
  obtain rfl := pcOf_inj hx hx' (hpx.trans hpx'.symm)
  rw [hc, hc'] at hlt
  split_ifs at hlt with hl
  · have hcta : g / L.block = h / L.block := hw.1.2.2
    have := shAt_loop hx hl hlt
    have hk' := (List.getElem?_eq_some_iff.mp he').1
    exact V5.Domain.meet_poll_shfl hX hw he
      (by simp only [shc] at hs hs'; rw [hs, hs', hcta]; omega)
      hk'
  · omega

/-- The MMA issue sites occur only after the scheduler has selected the CTA's tile. -/
theorem mma_tile (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : Frame.Tracked (ctl p L) X) (hM : Iface.MmaFacts L X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : MmaSched p L S)
    (hrb : ∀ g < L.threads, ∀ k, RecvBefore L X S g k)
    {i : EvId} {d : Nat} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue i d sp acc mask) :
    ∃ t, Thread.tileMap p L (Iface.cta L i.1) = some t := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  have hg := Frame.lt_of_get hX he
  have hw := hM.mma_role hg he rfl
  have hm : Iface.isMmaEv ⟨pc, .tc (.mma d sp acc mask)⟩ = true := rfl
  obtain ⟨hs, hnk, hub⟩ := TraceMma.mmaEv_kind hm
  have hq := TraceMma.in_mma hp hX ht hg hw he hub hnk
  have hr := hq.1
  obtain ⟨σ, hσ, hev, -⟩ := TraceMma.pipe_at hp hX hq he hub hs
  have hLen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨k0, -, hstep⟩ := inv hp hX hI hU hS hg hr k _ hLen.le hσ
  have hFit := (hstep hLen (hrb g hg k)).1
  have hSite := TraceMma.ev_mma hev hm
  have hPipe : σ.site.pipe = true := by
    cases hs : σ.site <;> simp_all [TraceMma.mmSite, Mma.Site.pipe]
  have hEarly := (pipe_early hPipe).1
  obtain ⟨ns, -, hF, -⟩ := mfits_elim hEarly hFit
  have hReady := piS_pipe hPipe
  simp only [Fits, pi_site, hReady] at hF
  obtain ⟨R, bal, ⟨⟨hPick, -⟩, -⟩, -⟩ := hF
  have hc : g / L.block < L.grid := by
    have hth : g < L.grid * L.block := hg
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  obtain ⟨b, hWork, -⟩ := pick_vals hp hc hPick.pre
  exact ⟨_, Thread.tileMap_eq hc hWork⟩

end Ledger
end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceScanMma
