-- SPDX-License-Identifier: Apache-2.0
module
import Tactics.KernelRfl
import Mathlib.Tactic.IntervalCases
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanEpi
public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Mem
public section

/-! # The softmax warps along the scheduler's closed forms (WP4 fork C)

The softmax warps (0-7) run the scheduler scan of the output warp: the same sites with the same
words (`Softmax.ScanD` mirrors `Epilogue.D`). `toE` reads a softmax control state as the output
warp's (`siteE`: the rounds between the passes play the output warp's writeback), so the output
warp's reference values (`TraceScan.Fits`/`Expect`) and steps (`fits_next_*`) apply:

* `succ_comm`: at a scan site the softmax lane steps as the output warp; `toE_tiles`, `succ_post`
  for the tile count and the rounds; `sfits_next` the step against the reference;
* `rd_ev` / `evE_of`: the read addresses (cu_q words, the used-K word) and the output warp's event
  table at the scan sites; `sexpect` (the output warp's `expect` for the softmax role);
* `softColl` / `softTotal` (= `epiColl` / `epiTotal`), `sinv` (by `Thread.lift`), and
  **`roleLedger`**, **`keepsAtR`** (with `UsedKWords`), **`pollOrd`**
  (`shflOperand` is in `Ref/TraceSoft.lean`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.TraceScan PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
noncomputable section

/-! ## The softmax scan as the output warp's -/

/-- The output-warp site a softmax site plays in the scan. -/
@[expose] def siteE : Softmax.Site → Epilogue.Site
  | .setmax | .bar1 => .start
  | .word k => .word k
  | .down k => .down k
  | .up k j => .up k j
  | .total k => .total k
  | .vote l => .vote l
  | .pre l => .pre l
  | .tiles l => .tiles l
  | .q0 => .q0
  | .q1 => .q1
  | .wend l | .barEnd l | .exit l => .exit l
  | _ => .ready 0

/-- The output-warp state of a softmax control state: its scan words. -/
@[expose] def toE (d : Softmax.Control.D) : Epilogue.D :=
  { site := siteE d.site, w := d.v.sc.w, dn := d.v.sc.dn, tl := d.v.sc.tl, u1 := d.v.sc.u1,
    u2 := d.v.sc.u2, u4 := d.v.sc.u4, u8 := d.v.sc.u8, u16 := d.v.sc.u16, tot := d.v.sc.tot,
    grp := d.v.sc.grp, acc := d.v.sc.acc, gx := d.v.sc.gx, cur := d.v.sc.cur,
    bal := d.v.sc.bal, pv := d.v.sc.pv, nt := d.v.sc.nt, c0 := d.v.sc.c0, c1 := d.v.sc.c1 }

variable {p : Params} {L : Launch} {g : Nat}

theorem toE_ite {c : Bool} {a b : Softmax.Control.D} :
    toE (Softmax.Control.D.ite c a b) = if c = true then toE a else toE b := by
  cases c <;> rfl

theorem toE_scanExit (late : Bool) (d : Softmax.Control.D) (gx cur : BitVec 64) :
    toE (Softmax.Control.scanExit p late d gx cur) =
      Epilogue.scanExit p late (toE d) gx cur := by
  unfold Softmax.Control.scanExit Epilogue.scanExit
  rw [toE_ite]
  cases late <;> rfl

theorem toE_loopHead (hcta : ∀ l, Softmax.ctaOf L g l = Epilogue.ctaW L g) (late : Bool)
    (d : Softmax.Control.D) (grp acc : BitVec 64) :
    toE (Softmax.Control.loopHead p L g late d grp acc) =
      Epilogue.loopHead p L g late (toE d) grp acc := by
  unfold Softmax.Control.loopHead Epilogue.loopHead
  rw [toE_ite, toE_ite, toE_scanExit, hcta]
  cases late <;> rfl

theorem toE_afterTotal (hcta : ∀ l, Softmax.ctaOf L g l = Epilogue.ctaW L g) (k : Epilogue.Scan)
    (d : Softmax.Control.D) (x : BitVec 64) :
    toE (Softmax.Control.afterTotal p L g k d x) =
      Epilogue.afterTotal p L g k (toE d) x := by
  unfold Softmax.Control.afterTotal Epilogue.afterTotal
  cases k <;> simp only [toE_ite, toE_scanExit, toE_loopHead hcta, hcta] <;> rfl


theorem word32_map (v : Value) (f : BitVec 64 → Softmax.Control.D) :
    (Softmax.Control.word32 v f).map (Option.map toE) = Epilogue.word32 v (fun x => toE (f x)) := by
  by_cases h : ∃ x, v = .bits 32 x
  · obtain ⟨x, rfl⟩ := h; rfl
  · have h1 : Softmax.Control.word32 v f = some none := by
      unfold Softmax.Control.word32; split
      · exact absurd ⟨_, rfl⟩ h
      · rfl
    have h2 : Epilogue.word32 v (fun x => toE (f x)) = some none := by
      unfold Epilogue.word32; split
      · exact absurd ⟨_, rfl⟩ h
      · rfl
    rw [h1, h2]; rfl

/-- The scan sites, where the softmax lane steps as the output warp. -/
@[expose] def ScanSite : Softmax.Site → Prop
  | .bar1 | .word _ | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .q0 | .q1 => True
  | .tiles l => l = true
  | _ => False

/-- **At a scan site the softmax lane steps as the output warp.** -/
theorem succ_comm (hcta : ∀ l, Softmax.ctaOf L g l = Epilogue.ctaW L g)
    {d : Softmax.Control.D} {e : Event} (hs : ScanSite d.site) :
    Epilogue.succ p L g (toE d) e = (Softmax.Control.succ p L g d e).map (Option.map toE) := by
  rcases d with ⟨site, v, k, acc⟩
  obtain ⟨pc, kd⟩ := e
  cases site <;> simp only [ScanSite] at hs
  case bar1 =>
    simp only [Softmax.Control.succ, Epilogue.succ, Option.map]
    unfold Softmax.Control.passStart
    rw [toE_ite]
    rfl
  all_goals (cases kd <;> simp only [Softmax.Control.succ, Epilogue.succ, toE, siteE,
    Option.map_none, Option.map_some])
  all_goals (try (rename_i bs; cases rebuild 3 bs <;> simp only [Option.map_none]))
  all_goals first
    | (rw [word32_map]; rfl)
    | (rw [word32_map]; congr 1; funext x; rename_i j _ _ _ _ _ _; fin_cases j <;> rfl)
    | (rw [word32_map]; congr 1; funext x; rw [toE_afterTotal hcta]; rfl)
    | (simp only [Softmax.Control.D.ite, Softmax.Control.scAt]; split <;> rfl)
    | (subst hs; rename_i rv _; by_cases h : ∃ x, rv = .bits 32 x
       · obtain ⟨x, rfl⟩ := h; rfl
       · split
         · exact absurd ⟨_, rfl⟩ h
         · split
           · exact absurd ⟨_, rfl⟩ h
           · rfl)


/-! ## The scan's word reads -/

private theorem sc_if_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl

private theorem sc_if_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl

private theorem fires_load32_ev {pc d r bw : Nat} {off : Int} {a : MemAccess}
    {t : TState} {e : Event} {o : Option TState} {bv : BitVec 64}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e o)
    (hsub : t.sub = 0) (hr : t.regs r = some (.bits 64 bv))
    (hrule : a.rule = some .threadAccess := by rfl)
    (hsp : a.locSpace? = some .global := by rfl)
    (hbase : a.addr.base = .reg r bw := by rfl)
    (hkind : a.kind = .load := by rfl)
    (hsem : a.sem = .weak := by rfl)
    (hnc : a.nc = false := by rfl)
    (hoff : a.addr.off = off := by rfl)
    (hd : a.regs = [d] := by rfl)
    (hw : a.elem.width = 32 := by rfl) :
    (∃ bs, e.kind = .rd (Epilogue.wordAcc (truncBits 64 bv + BitVec.ofInt 64 off).toNat) bs) ∨
      ∃ f, e.kind = .ub f := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hrule hsp hbase hkind hsem, hnc, hoff, hd] at hf
  simp only [loadTmpl, hsub, bind, Except.bind, pure, Except.pure,
    effAddr, elemAcc, readBits, readReg, hr, hw, Nat.reduceDiv, List.length_singleton,
    Nat.mul_zero, Nat.mul_one, Bool.false_eq_true, ↓reduceIte,
    show ¬((4 : Nat) = 0) by decide, false_or] at hf
  by_cases hal : (truncBits 64 bv + BitVec.ofInt 64 off).toNat % 4 ≠ 0
  · rw [sc_if_pos hal] at hf
    simp only [Fires] at hf
    exact .inr ⟨_, by rw [hf.1]⟩
  · rw [sc_if_neg hal] at hf
    simp only [Fires] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact .inl ⟨bs, by rw [he]; rfl⟩

private def dstOfInstr (ins : Instr) : Nat :=
  match ins.op with
  | .move m => match m.dsts with | some d :: _ => d | _ => 0
  | .int i => match i.dsts with | some d :: _ => d | _ => 0
  | .warp w => match w.dsts with | some d :: _ => d | _ => 0
  | .mem m => match m.dsts with | some d :: _ => d | _ => 0
  | .float f => match f.dsts with | some d :: _ => d | _ => 0
  | .cvt c => c.d
  | .addr (.cvta _ _ _ d _) => d
  | .addr (.mapa _ _ d _ _) => d
  | .addr (.isspacep _ d _) => d
  | .addr (.getctarank _ _ d _) => d
  | .mbarWait d .. => d
  | _ => 0

private theorem dstAt_shard {basePc : Nat} {shard : List Instr}
    (hslice : V5.Cert.checkCodeSlice kernel basePc shard) {pc r : Nat}
    (hle : basePc ≤ pc)
    (h : (match shard[pc - basePc]? with
        | some ins => dstOfInstr ins == r
        | none => false) = true) :
    Softmax.dstAt pc = r := by
  cases hs : shard[pc - basePc]? with
  | none => simp [hs] at h
  | some ins =>
    simp only [hs, beq_iff_eq] at h
    have hc : Decoded.kernel.code[pc]? = some ins :=
      V5.Cert.shard_code hslice (by simp [V5.Cert.shardInstr, hle, hs])
    cases ins with
    | mk gd op =>
      cases op <;> simp only [Softmax.dstAt, dstOfInstr, hc] at h ⊢ <;> exact h

private theorem rRd_eq :
    Softmax.dstAt 3109 = 7888 ∧ Softmax.dstAt 3368 = 7892 ∧ Softmax.dstAt 3372 = 7893 ∧
      Softmax.dstAt 7620 = 8982 ∧ Softmax.dstAt 7676 = 8984 ∧ Softmax.dstAt 3168 = 7890 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dstAt_shard Cert.Shard4.shardCode_ok (by decide) (by kernel_rfl)
  · exact dstAt_shard Cert.Shard4.shardCode_ok (by decide) (by kernel_rfl)
  · exact dstAt_shard Cert.Shard4.shardCode_ok (by decide) (by kernel_rfl)
  · exact dstAt_shard Cert.Shard5.shardCode_ok (by decide) (by kernel_rfl)
  · exact dstAt_shard Cert.Shard5.shardCode_ok (by decide) (by kernel_rfl)
  · exact dstAt_shard Cert.Shard4.shardCode_ok (by decide) (by kernel_rfl)

/-- The used-K word a softmax lane reads at `uk`. -/
@[expose] def ukAddr (p : Params) (d : Softmax.Control.D) : BitVec 64 :=
  truncBits 64 (Epilogue.vbits (Softmax.addrS p.usedKBase (Softmax.chosen d.v.sc))) +
    BitVec.ofInt 64 0

private theorem sub0 {d : Softmax.Control.D} {t : TState} (hat : Softmax.Control.AtD p L g d t)
    (hi : Softmax.Control.Inv d) (hb : ∀ b c, d.site ≠ .bld b c)
    (hm : ∀ k acc, ¬ Softmax.Control.midOk d.site k acc) : t.sub = 0 := by
  rw [hat.2.2.1]
  rcases d with ⟨site, v, k, acc⟩
  simp only [Softmax.Control.Inv] at hi
  simp only at hb hm ⊢
  rcases hi with ⟨rfl, -⟩ | h
  · rfl
  · exact absurd h (hm k acc)

/-- **The scan's reads**: the address of a softmax lane's read at a scan or tile read site. -/
theorem rd_ev {d : Softmax.Control.D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : Softmax.Control.AtD p L g d t) (hi : Softmax.Control.Inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ((∃ k, d.site = .word k) ∨ d.site = .q0 ∨ d.site = .q1 →
      Epilogue.Ev p L g (toE d) e) ∧
    (d.site = .uk → (∃ bs, e.kind = .rd (Epilogue.wordAcc (ukAddr p d).toNat) bs) ∨
      ∃ f, e.kind = .ub f) := by
  have hsr := hat.2.2.2.2.2
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rRd_eq
  have hsub : ∀ s, d.site = s → (∀ b c, s ≠ .bld b c) →
      (∀ k acc, ¬ Softmax.Control.midOk s k acc) → t.sub = 0 :=
    fun s hs h1 h2 => sub0 hat hi (by rw [hs]; exact h1) (by rw [hs]; exact h2)
  rcases d with ⟨site, v, k, acc⟩
  simp only at hc hf hsub ⊢
  constructor
  · intro hs
    rcases hs with ⟨k', rfl⟩ | rfl | rfl
    · have h0 := hsub _ rfl (by simp) (by simp [Softmax.Control.midOk])
      simp only [Epilogue.Ev, toE, siteE]
      cases k' with
      | first =>
        simp only [Softmax.Control.SiteRegs, r1] at hsr
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_48)
        exact fires_load32_ev hf h0 hsr.2.2
      | loop =>
        simp only [Softmax.Control.SiteRegs, r6] at hsr
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_49)
        exact fires_load32_ev hf h0 hsr.2.2.2.2.2.2.2.2
      | second =>
        simp only [Softmax.Control.SiteRegs, r4] at hsr
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_load_85)
        exact fires_load32_ev hf h0 hsr.2.2.2.2
      | loop2 =>
        simp only [Softmax.Control.SiteRegs, r5] at hsr
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_load_86)
        exact fires_load32_ev hf h0 hsr.2.2.2.2.2.2.2.2.2
    · have h0 := hsub _ rfl (by simp) (by simp [Softmax.Control.midOk])
      simp only [Epilogue.Ev, toE, siteE]
      simp only [Softmax.Control.SiteRegs, r2] at hsr
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_50)
      exact fires_load32_ev hf h0 hsr.2.2.2.2.2.1
    · have h0 := hsub _ rfl (by simp) (by simp [Softmax.Control.midOk])
      simp only [Epilogue.Ev, toE, siteE]
      simp only [Softmax.Control.SiteRegs, r2] at hsr
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_51)
      exact fires_load32_ev hf h0 hsr.2.2.2.2.2.1
  · rintro rfl
    have h0 := hsub _ rfl (by simp) (by simp [Softmax.Control.midOk])
    simp only [Softmax.Control.SiteRegs, r3] at hsr
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_52)
    exact fires_load32_ev hf h0 (hsr.2.2.2.2.2.2.2 trivial).2

/-- A softmax event is a shuffle at a shuffle site and a ballot at a ballot site. -/
theorem sev_counts {d : Softmax.Control.D} {e : Event} (hev : Softmax.Control.Ev p L g d e) :
    sh e = (if (siteE d.site).shfl then 1 else 0) ∧
      vt e = (if (siteE d.site).ballot then 1 else 0) := by
  obtain ⟨pc, kind⟩ := e
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev <;>
    (try split at hev) <;>
    simp only [siteE, Epilogue.Site.shfl, Epilogue.Site.ballot, Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | (subst hev; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, rfl⟩ := hev; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, _, rfl⟩ := hev; exact ⟨rfl, rfl⟩)
    | (obtain ⟨_, _, _, rfl⟩ := hev; exact ⟨rfl, rfl⟩)
  all_goals (rename_i h; obtain ⟨_, rfl⟩ := h; exact ⟨rfl, rfl⟩)

/-! ## Steps of a softmax lane against the reference -/

theorem toE_congr {d d' : Softmax.Control.D} (hs : siteE d.site = siteE d'.site)
    (hv : d.v.sc = d'.v.sc) : toE d = toE d' := by
  simp only [toE, hs, hv]

/-- The tile count of the first pass leads to the request's reads or the return. -/
theorem toE_tiles {d d' : Softmax.Control.D} {x : BitVec 64}
    (h : Softmax.Control.afterTiles p L g d x = some d') : toE d' = tilesD p (toE d) x := by
  unfold Softmax.Control.afterTiles at h
  dsimp only at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      unfold tilesD
      rw [toE_ite]
      rfl
    · cases h
  · cases h

/-- After the tile's reads, the rounds keep the scan's words and stay off the scan. -/
theorem succ_post {d d' : Softmax.Control.D} {e : Event} (hs : siteE d.site = .ready 0)
    (hf : d.site ≠ .finarr) (h : Softmax.Control.succ p L g d e = some (some d')) :
    siteE d'.site = .ready 0 ∧ d'.v.sc = d.v.sc := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> (try simp only [siteE, reduceCtorEq] at hs)
  case pst r q =>
    cases r <;> simp only [Softmax.Control.succ] at h <;>
      fin_cases q <;> simp only [Softmax.pstNext, Fin.zero_eta, Fin.isValue, Fin.mk_one] at h <;>
      (try split at h) <;> simp only [Option.some.injEq] at h <;> subst h <;> exact ⟨rfl, rfl⟩
  case fin j =>
    fin_cases j <;> simp only [Softmax.Control.succ, Option.some.injEq] at h <;> subst h <;>
      exact ⟨rfl, rfl⟩
  all_goals simp only [Softmax.Control.succ] at h
  case finarr => exact absurd rfl hf
  case pwend r =>
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      split
      · cases r <;> simp only [Softmax.Control.afterRound, Softmax.Control.afterFirst,
          Softmax.Control.afterBias, Softmax.Control.afterPlain, Softmax.Control.plainEntry,
          Softmax.Control.D.ite] <;> (repeat' split) <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · cases h
  all_goals (repeat' split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h)
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (simp only [Softmax.Control.D.ite]; split <;> exact ⟨rfl, rfl⟩)
    | (unfold Softmax.Control.word32 at h; split at h <;>
        simp only [Option.some.injEq, reduceCtorEq] at h; subst h; exact ⟨rfl, rfl⟩)
    | (simp only [Softmax.afterLoads]; split <;> simp [siteE])


/-- **A softmax state that holds the reference values steps to one** when the event returns
what the reference says, with the counts its event adds. -/
theorem sfits_next (hcta : ∀ l, Softmax.ctaOf L g l = Epilogue.ctaW L g)
    {d d' : Softmax.Control.D} {e : Event} {ns nv : Nat}
    (hF : Fits p L g (toE d) ns nv) (hE : Expect p L g (toE d) ns e)
    (hev : Softmax.Control.Ev p L g d e)
    (hn : Softmax.Control.succ p L g d e = some (some d')) :
    Fits p L g (toE d') (ns + sh e) (nv + vt e) := by
  obtain ⟨h1, h2⟩ := sev_counts hev
  rw [h1, h2]
  have hcomm : ScanSite d.site →
      (Epilogue.code p L g).next (toE d) e = some (some (toE d')) := fun hs => by
    have hc := succ_comm (p := p) hcta (e := e) hs
    rw [hn] at hc
    exact hc
  have hpost : siteE d.site = .ready 0 → d.site ≠ .finarr → toE d' = toE d := fun hs hf => by
    obtain ⟨h3, h4⟩ := succ_post hs hf hn
    exact toE_congr (by rw [h3, hs]) h4
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [siteE, Epilogue.Site.shfl, Epilogue.Site.ballot, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero]
  case setmax =>
    simp only [Softmax.Control.succ, Option.some.injEq] at hn
    subst hn
    exact hF
  case bar1 => exact fits_next_start rfl hF (hcomm trivial)
  case word k => exact fits_next_word rfl hF hE (hcomm trivial)
  case down k => exact fits_next_down rfl hF hE (hcomm trivial)
  case up k j => exact fits_next_up rfl hF hE (hcomm trivial)
  case total k => exact fits_next_total rfl hF hE (hcomm trivial)
  case vote l => exact fits_next_vote rfl hF hE (hcomm trivial)
  case pre l => exact fits_next_pre rfl hF hE (hcomm trivial)
  case tiles l =>
    cases l with
    | true => exact fits_next_tiles rfl hF hE (hcomm rfl)
    | false =>
      obtain ⟨pc, kind⟩ := e
      cases kind <;> simp only [Softmax.Control.succ, reduceCtorEq] at hn
      rename_i md a b c rv ok
      simp only [Expect, toE, siteE] at hE
      obtain ⟨R, n0, v0, hP, hEV, -⟩ := (by simpa only [Fits, toE, siteE] using hF :
        ∃ R n0 v0, PassStart p (g / L.block) false n0 v0 ∧
          EndVals p false (g / L.block) R _ ∧ _)
      rw [hE R n0 v0 hP hEV.1] at hn
      simp only [↓reduceIte, Option.map_eq_some_iff, Option.some.injEq] at hn
      obtain ⟨d0, hd0, rfl⟩ := hn
      rw [toE_tiles hd0]
      refine fits_tilesD rfl hF fun R' n0' v0' hP' hE' => ?_
      rw [hE'.unique hEV.1]; rfl
  case q0 =>
    refine fits_next_write ?_ (by simp [toE, siteE]) hF hE (hcomm trivial)
    simp only [Fits, toE, siteE] at hF
    exact hF
  case q1 =>
    refine fits_next_write ?_ (by simp [toE, siteE]) hF hE (hcomm trivial)
    simp only [Fits, toE, siteE] at hF
    obtain ⟨R, bal, h, -⟩ := hF
    exact ⟨R, bal, h⟩
  case finarr =>
    simp only [Softmax.Control.succ, Option.some.injEq] at hn
    subst hn
    simp only [Fits, toE, siteE] at hF
    obtain ⟨R, bal, hC, -⟩ := hF
    have := fits_pass2 (p := p) (L := L) (g := g) hC
    unfold Softmax.Control.passStart
    rw [toE_ite]
    exact this
  case wend l =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Softmax.Control.succ, reduceCtorEq] at hn
    simp only [Option.some.injEq] at hn
    subst hn
    split
    · exact hF
    · exact hF
  case barEnd l =>
    simp only [Softmax.Control.succ, Option.some.injEq] at hn
    subst hn
    exact hF
  case exit l => simp [Softmax.Control.succ] at hn
  all_goals (rw [hpost rfl (by simp)]; exact hF)


/-! ## What the scan's events return -/

/-- The output-warp event table at the scan's sites. -/
@[expose] def EvE (p : Params) (L : Launch) (g : Nat) (d : Epilogue.D) (e : Event) : Prop :=
  match d.site with
  | .word _ | .q0 | .q1 | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _ =>
    Epilogue.Ev p L g d e
  | _ => True

section Expect
variable {m : Mem0} {X : Execution} {S : CollSched L} {ns nv : Nat}
open _root_.PTX.Kernels.TmlFa4Fwd.Proof.Epilogue in
theorem sexpect (hp : Pre p L m) (hI : InputWords p X)
    (hS : Follows L S .softmax (epiColl p L) (epiTotal p L))
    (hg : g < L.threads) (hepi : Role.ofWarp (Thread.warp L g) = .softmax) {k : Nat}
    {d : Epilogue.D}
    {e : Event} (he : X.get (g, k) = some e) (hF : Fits p L g d ns nv)
    (hn : colls X g k = ns + nv) (hev : EvE p L g d e)
    (hrb : isColl e = true → RecvBefore L X S g (k + 1)) :
    Expect p L g d ns e := by
  have hb := batch_lt hp
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨pc, kind⟩ := e
  cases hs : d.site with
  | word k' =>
    simp only [EvE, Epilogue.Ev, hs] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩ <;> subst hk <;> simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', -, hL, hrd⟩ := hF
    obtain ⟨rfl, -⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    have hidx := reqN_le hp hl hrd
    rw [rdAddr_eq hp hs hR hL hrd] at he
    rw [req_W hp _ r hl]
    exact read_word hp hI hidx he
  | q0 | q1 =>
    obtain ⟨R, bal, hC⟩ : ∃ R bal, ChosenVals p (g / L.block) R bal d ns nv := by
      simp only [Fits, hs] at hF
      first | exact hF | (obtain ⟨R, bal, h, -⟩ := hF; exact ⟨R, bal, h⟩)
    obtain ⟨i, hi, hib⟩ := chosen_W hp hC
    simp only [EvE, Epilogue.Ev, hs] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩ <;> subst hk <;> simp only [Expect, hs]
    · first
        | (have haddr : (rdAddr p L g d).toNat = p.cuQBase + 4 * i := by
            simp only [rdAddr, hs, hi]
            exact addrS_toNat0 hp (by omega)
           rw [haddr] at he
           rw [hi]
           exact read_word hp hI (by omega) he)
        | (have haddr : (rdAddr p L g d).toNat = p.cuQBase + 4 * (i + 1) := by
            simp only [rdAddr, hs, hi]
            exact addrS_toNat4 hp hib
           rw [haddr] at he
           rw [hi, addi1_W (by omega)]
           exact read_word hp hI hib he)
  | down k' =>
    simp only [EvE, Epilogue.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    have hpos : colls X g k = n0 + v0 + (7 * r + 0) := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (wv p k'.late r l))
      (fun h hc => by
        rw [hpos]
        have := colls_round hp hP hR.1 (j := 0) (by decide) h hc
        simpa [roundColl] using this)
    rw [this, shflSource_down_one]
    simp only [dnv]
    split <;> split <;> first | rfl | omega
  | up k' j =>
    simp only [EvE, Epilogue.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    have hpos : colls X g k = n0 + v0 + (7 * r + (j.val + 1)) := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (psum p k'.late r j.val l))
      (fun h hc => by
        rw [hpos]
        have := colls_round hp hP hR.1 (j := j.val + 1) (by omega) h hc
        simpa [roundColl] using this)
    rw [this]
    have hj : 2 ^ j.val < 32 := by have := j.isLt; interval_cases (j.val) <;> decide
    rw [shflSource_up hj]
    simp only [upSrc]
    split <;> rfl
  | total k' =>
    simp only [EvE, Epilogue.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro r n0 v0 hP hR hns
    simp only [Fits, hs] at hF
    obtain ⟨r', n0', v0', hP', hR', hns', hnv', -, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl : r = r' := by omega
    have hpos : colls X g k = n0 + v0 + (7 * r + 6) := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (psum p k'.late r 5 l))
      (fun h hc => by
        rw [hpos]
        have := colls_round hp hP hR.1 (j := 6) (by omega) h hc
        simpa [roundColl] using this)
    rw [this, shflSource_idx31]
    rfl
  | vote late =>
    simp only [EvE, Epilogue.Ev, hs] at hev
    obtain ⟨bv, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro R n0 v0 hP hE hns
    simp only [Fits, hs] at hF
    obtain ⟨R', n0', v0', hP', hEV, hns', hnv', -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl := hE.unique hEV.1
    have hpos : colls X g k = n0 + v0 + 7 * (R + 1) := by omega
    exact recv_vote hp hS hg hepi (hrb rfl) he (f := predv p (g / L.block) late R) (fun h hc => by
      rw [hpos]
      obtain ⟨h1, h2⟩ := passColl_vote (l := laneOf L h) hp hE hEV.2.2.2.2
      obtain ⟨h3, h4⟩ := epiColl_pass hp hP hc h1
      exact ⟨h3, h4.trans h2⟩)
  | pre late =>
    simp only [EvE, Epilogue.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro R n0 v0 hP hE hns
    simp only [Fits, hs] at hF
    obtain ⟨R', n0', v0', hP', hEV, hns', hnv', -, hB, h0⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl := hE.unique hEV.1
    have hbal := hB.unique (balOf_balv _)
    rw [hbal] at h0
    have hpos : colls X g k = n0 + v0 + (7 * (R + 1) + 1) := by omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (psum p late R 5 l))
      (fun h hc => by
        rw [hpos]
        obtain ⟨h1, h2⟩ := passColl_pre (l := laneOf L h) hp hE hEV.2.2.2.2 h0
        obtain ⟨h3, h4⟩ := epiColl_pass hp hP hc h1
        exact ⟨h3, h4.trans h2⟩)
    rw [this, shflSource_idx31, truncBits_addi]
  | tiles late =>
    simp only [EvE, Epilogue.Ev, hs] at hev
    obtain ⟨recv, ok, hk⟩ := hev
    subst hk
    simp only [Expect, hs]
    intro R n0 v0 hP hE
    simp only [Fits, hs] at hF
    obtain ⟨R', n0', v0', hP', hEV, hns', hnv', -, hB, -⟩ := hF
    obtain ⟨rfl, rfl⟩ := hP.unique hP'
    obtain rfl := hE.unique hEV.1
    have hbal := hB.unique (balOf_balv _)
    rw [hbal] at hns'
    have hsel := selN_pos (balv p (g / L.block) late R)
    have hpos : colls X g k = n0 + v0 + (7 * (R + 1) + selN (balv p (g / L.block) late R)) := by
      omega
    have := recv_shfl hp hS hg hepi (hrb rfl) he (f := fun l => .bits 32 (tlv p late R l))
      (fun h hc => by
        rw [hpos]
        obtain ⟨h1, h2⟩ := passColl_tiles (l := laneOf L h) hp hE hEV.2.2.2.2
        obtain ⟨h3, h4⟩ := epiColl_pass hp hP hc h1
        exact ⟨h3, h4.trans h2⟩)
    rw [this, shflSource_idx31, truncBits_popc]
  | _ => simp only [Expect, hs]

end Expect


/-- **The output-warp event table holds at the softmax lane's scan sites.** -/
theorem evE_of (hcta : ∀ l, Softmax.ctaOf L g l = Epilogue.ctaW L g) {d : Softmax.Control.D}
    {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Softmax.Control.AtD p L g d t) (hi : Softmax.Control.Inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hev : Softmax.Control.Ev p L g d e) : EvE p L g (toE d) e := by
  have hrd := (rd_ev hat hi hc hf).1
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [EvE, toE, siteE]
  case word k' => exact hrd (.inl ⟨k', rfl⟩)
  case q0 => exact hrd (.inr (.inl rfl))
  case q1 => exact hrd (.inr (.inr rfl))
  all_goals simp only [Softmax.Control.Ev] at hev
  all_goals simp only [Epilogue.Ev]
  case vote l =>
    obtain ⟨b, hb⟩ := hev
    refine ⟨b, ?_⟩
    rw [hb]
    simp only [Softmax.votePredS, Epilogue.votePred, hcta]
  case up k' j =>
    obtain ⟨r, ok, h⟩ := hev
    refine ⟨r, ok, ?_⟩
    rw [h]
    fin_cases j <;> rfl
  all_goals (obtain ⟨r, ok, h⟩ := hev; exact ⟨r, ok, h⟩)

/-- A state at `sldw` holds the counter 1. -/
@[expose] def SldwOk (d : Softmax.Control.D) : Prop := ∀ c, d.site = .sldw c → d.k = 1

theorem succ_sldwOk {d d' : Softmax.Control.D} {e : Event}
    (h : Softmax.Control.succ p L g d e = some (some d')) : SldwOk d' := by
  intro c hs
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ] at h
  all_goals (repeat' split at h) <;>
    simp_all [Softmax.Control.D.ite, Softmax.Control.D.mk', Softmax.Control.scAt,
      Softmax.Control.passStart, Softmax.Control.scanExit, Softmax.Control.loopHead,
      Softmax.Control.afterTotal, Softmax.Control.afterTiles, Softmax.Control.plainEntry,
      Softmax.Control.afterFirst, Softmax.Control.afterBias, Softmax.Control.afterPlain,
      Softmax.Control.afterRound, Softmax.Control.word32, Softmax.afterLoads, Softmax.pstNext]
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> (repeat' split at hs) <;> (try simp_all)
  all_goals (rcases h with ⟨-, -, rfl⟩; simp at hs)

/-- **Off the scan, the softmax control machine gives up no state** (with `sldw`'s counter and
the used-K word read as 32 bits). -/
theorem succ_keep {d : Softmax.Control.D} {e : Event} (hsc : ¬ ScanSite d.site)
    (ht : d.site ≠ .tiles false) (hok : SldwOk d)
    (huk : d.site = .uk → ∀ a bs, e.kind = .rd a bs →
      ∃ x, rebuild 3 bs = .ok (.bits 32 x)) :
    Softmax.Control.succ p L g d e ≠ some none := by
  intro h
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [ScanSite, not_false_eq_true] at hsc <;>
    simp only [ne_eq] at ht
  case uk =>
    obtain ⟨pc, kind⟩ := e
    cases kind <;> simp only [Softmax.Control.succ, reduceCtorEq] at h
    rename_i a bs
    obtain ⟨x, hx⟩ := huk rfl a bs rfl
    simp [hx, Softmax.Control.word32] at h
  case sldw c =>
    have := hok c rfl
    simp only at this
    simp [Softmax.Control.succ, this] at h
  case pst r q =>
    cases r <;> simp only [Softmax.Control.succ] at h <;>
      fin_cases q <;> simp only [Softmax.pstNext, Fin.zero_eta, Fin.isValue, Fin.mk_one] at h <;>
      (try split at h) <;> simp at h
  case fin j => fin_cases j <;> simp [Softmax.Control.succ] at h
  all_goals simp only [Softmax.Control.succ] at h
  all_goals (repeat' split at h) <;> simp_all


/-! ## The softmax lane along its trace -/

/-- **The softmax warps' collective schedule**: the output warp's (`epiColl`): the startup's three
shuffles, the scan's first pass, and its second pass if the first picks a tile (the rounds
between the passes have no collectives). -/
@[expose] def softColl (p : Params) (L : Launch) (g n : Nat) : Coll := epiColl p L g n

/-- The softmax lane's collectives before its exit. -/
@[expose] def softTotal (p : Params) (L : Launch) (g : Nat) : Nat := epiTotal p L g

/-- `S` schedules the softmax warps as `softColl`. -/
abbrev SoftSched (p : Params) (L : Launch) (S : CollSched L) : Prop :=
  Follows L S .softmax (softColl p L) (softTotal p L)

theorem softColl_warp {g h : Nat} (hw : SameWarp L g h) :
    softTotal p L g = softTotal p L h ∧
      ∀ n, (softColl p L g n).isShfl = (softColl p L h n).isShfl :=
  epiColl_warp hw

theorem softColl_start {j : Nat} (hj : j < 3) : softColl p L g j = .shfl (Thread.vOf L g j) :=
  epiColl_start hj

theorem three_le_softTotal : 3 ≤ softTotal p L g := three_le_epiTotal

/-- **The used-K words read are the launch words** (as `InputWords` for the cu_q words;
`Pre.usedK`). -/
@[expose] def UsedKWords (p : Params) (X : Execution) : Prop :=
  ∀ g k pc b bs, b < p.batch →
    X.get (g, k) = some ⟨pc, .rd (Epilogue.wordAcc (p.usedKBase + 4 * b)) bs⟩ →
    rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 (p.kLength b)))

section Trace
variable {m : Mem0} {X : Execution} {S : CollSched L}

theorem cta_eq (hp : Pre p L m) (hg : g < L.threads) (l : Bool) :
    Softmax.ctaOf L g l = Epilogue.ctaW L g := by
  have := hp.cluster.2.2
  simp only [Softmax.ctaOf, Epilogue.ctaW, Launch.oneDim_ctaidOf this, Dim3.get]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have hdiv : g / L.block < 2 ^ 32 := by
    have hgr := hp.grid
    have hbl := hp.block
    have hth : g < L.grid * L.block := hg
    have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
    omega
  simp only [Nat.mod_eq_of_lt (by omega : g / L.block < 2 ^ 64), Nat.mod_eq_of_lt hdiv]

/-- **The softmax lane's invariant**: at a followed state before an event, `sldw`'s counter is
1, and if the lane's earlier collectives received the scheduled values the state holds the
reference values. -/
@[expose] def SInv (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (g : Nat)
    (d : Softmax.Control.D) (k : Nat) : Prop :=
  SldwOk d ∧ (k < (X.tr g).length → RecvBefore L X S g k →
    Fits p L g (toE d) (shc X g k) (vtc X g k))

theorem sinv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hS : SoftSched p L S) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      SInv p L X S g d k := by
  refine Thread.lift (R := Thread.roleCtl p L) (i := .softmax) (fun d k => SInv p L X S g d k)
    ?_ ?_
  · intro k s e hσ he h1
    refine ⟨fun c h => absurd h (by simp), fun _ _ => ?_⟩
    obtain ⟨h3, h0⟩ := entry_counts hp hX hg hσ he h1
    rw [h3, h0]
    exact ⟨rfl, rfl⟩
  · intro k d e d' hσ hP he hn
    refine ⟨succ_sldwOk hn, fun hlt hrb => ?_⟩
    have hk : k < (X.tr g).length := by omega
    have hF := hP.2 hk fun i hi => hrb i (by omega)
    have hub := Thread.not_last hX he hlt
    obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hcta := cta_eq hp hg
    have hevS := Softmax.Control.shape hp hg hat hi.1 hc hf
    have hev := evE_of hcta hat hi.1 hc hf hevS
    have hE := sexpect hp hI hS hg hr he hF (colls_eq X g k) hev (fun _ => hrb)
    have h2 := sfits_next hcta hF hE hevS hn
    have hs := Thread.countP_succ (X := X) he Execution.isShfl
    have hv := Thread.countP_succ (X := X) he isVoteE
    simp only [shc, vtc] at h2 ⊢
    rw [hs, hv]
    exact h2

end Trace


/-! ## The softmax warps' share of the collective ledger -/

section Ledger
variable {m : Mem0} {X : Execution} {S : CollSched L}

theorem evE_ev {d : Softmax.Control.D} {e : Event} (hevS : Softmax.Control.Ev p L g d e)
    (hc : Execution.isShfl e = true ∨ isVoteE e = true) (h : EvE p L g (toE d) e) :
    Epilogue.Ev p L g (toE d) e := by
  obtain ⟨h1, h2⟩ := sev_counts hevS
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [EvE, toE, siteE] at h ⊢ <;> (try exact h) <;>
    simp only [siteE, Epilogue.Site.shfl, Epilogue.Site.ballot, Bool.false_eq_true,
      ↓reduceIte, sh, vt] at h1 h2 <;> rcases hc with hc | hc <;> simp_all

theorem sev_mode {d : Softmax.Control.D} {pc : Nat} {md : VoteMode} {mask : Nat} {a v : Bool} :
    ¬ Softmax.Control.Ev p L g d ⟨pc, .voteMode md mask a v⟩ := by
  intro hev
  rcases d with ⟨site, v', k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev <;>
    (try split at hev) <;> simp at hev

theorem sev_exit {d : Softmax.Control.D} {pc : Nat}
    (hev : Softmax.Control.Ev p L g d ⟨pc, .exit⟩) : ∃ l, (toE d).site = .exit l := by
  rcases d with ⟨site, v', k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev <;>
    (try split at hev) <;> (try simp at hev)
  exact ⟨_, rfl⟩

/-- The scheduled-values invariant at an event of a softmax state. -/
theorem fits_at (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hS : SoftSched p L S) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) {i : Nat} {d : Softmax.Control.D}
    {e : Event} (hσ : Frame.stateAt (Thread.ctl p L) X g i = some (some (.inr ⟨.softmax, d⟩)))
    (hrb : RecvBefore L X S g i) (he : X.get (g, i) = some e) (hub : ∀ f, e.kind ≠ .ub f) :
    Fits p L g (toE d) (shc X g i) (vtc X g i) ∧ Softmax.Control.Ev p L g d e ∧
      EvE p L g (toE d) e := by
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have hF := (sinv hp hX hI hS hg hr i d hi.le hσ).2 hi hrb
  obtain ⟨t, ins, o', hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hevS := Softmax.Control.shape hp hg hat hin.1 hc hf
  exact ⟨hF, hevS, evE_of (cta_eq hp hg) hat hin.1 hc hf hevS⟩

/-- **The softmax warps' share of the collective ledger** (`TraceSched.RoleLedger`), for a
schedule that schedules them as `softColl` and the launch's cu_q words. -/
theorem roleLedger (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hS : SoftSched p L S) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) : RoleLedger p L X S g .softmax where
  shfl := by
    intro i d pc md a b c rr o hσ hrb he
    obtain ⟨hF, hevS, hE⟩ := fits_at hp hX hI hS hg hr hσ hrb he (fun f h => by cases h)
    obtain ⟨h1, h2, h3⟩ := fits_shfl hp hF (evE_ev hevS (.inl rfl) hE)
    rw [← colls_eq] at h1 h2
    obtain ⟨h4, h5⟩ := col_shfl ((col_of hS hg hr h1).trans h2)
    exact ⟨h4, h5.symm, (hS g hg hr).1 ▸ h1, h3⟩
  vote := by
    intro i d pc mask a bal hσ hrb he
    obtain ⟨hF, hevS, hE⟩ := fits_at hp hX hI hS hg hr hσ hrb he (fun f h => by cases h)
    obtain ⟨h1, h2, h3⟩ := fits_vote hp hF (evE_ev hevS (.inr rfl) hE)
    rw [← colls_eq] at h1 h2
    obtain ⟨h4, h5⟩ := col_vote ((col_of hS hg hr h1).trans h2)
    exact ⟨h4, h3, h5.symm, (hS g hg hr).1 ▸ h1⟩
  mode := by
    intro i d pc md mask a v hσ hrb he
    obtain ⟨t, ins, o', hat, hin, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
    exact sev_mode (Softmax.Control.shape hp hg hat hin.1 hc hf)
  exit := by
    intro k d pc hσ hrb he
    obtain ⟨hF, hevS, -⟩ := fits_at hp hX hI hS hg hr hσ hrb he (fun f h => by cases h)
    obtain ⟨l, hs⟩ := sev_exit hevS
    rw [(hS g hg hr).1, colls_eq]
    exact fits_exit hp hF hs

end Ledger


/-! ## Tracking and polls of the softmax warps -/

section Rows
variable {m : Mem0} {X : Execution} {S : CollSched L}

theorem usedK_room (hp : Pre p L m) : p.usedKBase + 4 * p.batch ≤ 2 ^ 64 :=
  hp.ranges ⟨p.usedKBase, 4 * p.batch⟩ (by simp [Params.inputRegions])

theorem ukAddr_toNat (hp : Pre p L m) {d : Softmax.Control.D} {i : Nat} (hi : i < p.batch)
    (hc : Softmax.chosen d.v.sc = W i) : (ukAddr p d).toNat = p.usedKBase + 4 * i := by
  have h := usedK_room hp
  have hb := batch_lt hp
  have hs : toSigned 32 (r32 (W i)) = i := by
    rw [r32_W (by omega)]; exact toSigned_W (by omega)
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  simp only [ukAddr, hc, Epilogue.vbits, hs, h4]
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt,
    Nat.reducePow]
  omega

/-- A shuffle that received a 32-bit word is never given up on. -/
theorem succ_shfl_keep {d : Softmax.Control.D} {pc : Nat} {md : ShflMode} {a : Value}
    {b c : Nat} {x : BitVec 64} {ok : Bool} (hok : SldwOk d) :
    Softmax.Control.succ p L g d ⟨pc, .shfl md a b c (.bits 32 x) ok⟩ ≠ some none := by
  intro h
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.succ, Softmax.Control.word32, reduceCtorEq] at h
  case up k' j => fin_cases j <;> simp at h
  case tiles l => cases l <;> simp [Option.map_eq_some_iff] at h
  case sldw c => have h1 := hok c rfl; simp only at h1; subst h1; simp at h
  all_goals (repeat' split at h) <;> simp_all

/-- **The softmax warps keep their lanes** (given the schedule and the launch words). -/
theorem keepsAtR (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hI : InputWords p X) (hU : UsedKWords p X) (hS : SoftSched p L S) (hg : g < L.threads)
    (hr : Role.ofWarp (Thread.warp L g) = .softmax) : KeepsAtR p L X S g .softmax := by
  intro k d e hσ hrb he hw hn
  change Softmax.Control.succ p L g d e = some none at hn
  have hk := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hok, hF'⟩ := sinv hp hX hI hS hg hr k d hk.le hσ
  have hF := hF' hk hrb
  have hcta := cta_eq hp hg
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu
    obtain ⟨pc, kd⟩ := e
    simp only at hf
    subst hf
    by_cases hsc : ScanSite d.site ∨ d.site = .tiles false
    · rcases d with ⟨site, v, k', acc⟩
      rcases hsc with hsc | hsc <;> simp only at hsc
      · cases site <;> simp only [ScanSite] at hsc <;>
          simp [Softmax.Control.succ, Softmax.Control.passStart, Softmax.Control.D.ite] at hn
      · subst hsc; simp [Softmax.Control.succ] at hn
    · exact succ_keep (fun h => hsc (.inl h)) (fun h => hsc (.inr h)) hok
        (fun _ a bs h => by cases h) hn
  · push Not at hu
    obtain ⟨t, ins, o', hat, hin, hc, hf⟩ := Thread.fires hp hX he hu hσ
    have hevS := Softmax.Control.shape hp hg hat hin.1 hc hf
    have hE := evE_of hcta hat hin.1 hc hf hevS
    by_cases hsh : ∃ pc md a b c recv ok, e = ⟨pc, .shfl md a b c recv ok⟩
    · obtain ⟨pc, md, a, b, c, recv, ok, rfl⟩ := hsh
      obtain ⟨x, rfl⟩ := hw pc md a b c recv ok rfl
      exact succ_shfl_keep hok hn
    push Not at hsh
    by_cases hvt : ∃ pc mask a bal, e = ⟨pc, .vote mask a bal⟩
    · obtain ⟨pc, mask, a, bal, rfl⟩ := hvt
      rcases d with ⟨site, v, k', acc⟩
      cases site <;> simp [Softmax.Control.succ] at hn
      case sldw c => exact hn (hok c rfl)
      all_goals (repeat' split at hn) <;> simp_all
    push Not at hvt
    have hExp := sexpect hp hI hS hg hr he hF (colls_eq X g k) hE fun hc' => by
      exfalso
      obtain ⟨pc, kd⟩ := e
      cases kd <;> simp [isColl] at hc'
      · exact hsh pc _ _ _ _ _ _ rfl
      · exact hvt pc _ _ _ rfl
    by_cases hsc : ScanSite d.site
    · have hcm := succ_comm (p := p) hcta (e := e) hsc
      rw [hn] at hcm
      exact next_ne hF hExp hcm
    by_cases ht : d.site = .tiles false
    · rcases d with ⟨site, v, k', acc⟩
      simp only at ht; subst ht
      obtain ⟨pc, kd⟩ := e
      simp only [Softmax.Control.Ev] at hevS
      obtain ⟨r, ok, h⟩ := hevS
      subst h
      exact hsh pc _ _ _ _ _ _ rfl
    refine succ_keep hsc ht hok (fun hs a bs hrd => ?_) hn
    have hrd' := (rd_ev hat hin.1 hc hf).2 hs
    rcases hrd' with ⟨bs', hk'⟩ | ⟨f, hk'⟩
    · rw [hrd] at hk'
      simp only [Kind.rd.injEq] at hk'
      obtain ⟨ha, rfl⟩ := hk'
      rcases d with ⟨site, v, k', acc⟩
      simp only at hs; subst hs
      simp only [Fits, toE, siteE] at hF
      obtain ⟨R, bal, hC, -⟩ := hF
      obtain ⟨i, hi, hib⟩ := chosen_W hp hC
      have hidx : (ukAddr p ⟨.uk, v, k', acc⟩).toNat = p.usedKBase + 4 * i :=
        ukAddr_toNat hp (by omega) hi
      obtain ⟨pc, kd⟩ := e
      simp only at hrd
      subst hrd
      rw [ha, hidx] at he
      exact ⟨_, hU g k pc i bs (by omega) he⟩
    · exact absurd hk' (hu f)


end Rows


section Poll
variable {m : Mem0} {X : Execution}

/-- The poll sites of the softmax control machine. -/
@[expose] def PollSite : Softmax.Site → Prop
  | .wq | .ws _ | .wb _ | .pwend _ | .wend _ => True
  | _ => False

/-- A softmax poll is of the stage object at its site's offset. -/
theorem sev_poll {d : Softmax.Control.D} {e : Event} (hev : Softmax.Control.Ev p L g d e)
    {ml : Loc} {par : Nat} {ok acq : Bool} {sc : MbarScope}
    (hk : e.kind = .wait ml par ok acq sc) :
    PollSite d.site ∧ ml = Softmax.bl L g (Softmax.pollOff d.site) := by
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp only [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb, hk] at hev <;>
    (try split at hev) <;> simp at hev
  all_goals exact ⟨trivial, hev.1⟩

/-- The offset of the poll at a program counter. -/
@[expose] def offAt (pc : Nat) : Nat :=
  if pc = 3425 ∨ pc = 5109 ∨ pc = 6676 then 80
  else if pc = 3498 ∨ pc = 5181 then 320 else 192

theorem pollOff_offAt {s : Softmax.Site} (hs : PollSite s) : Softmax.pollOff s = offAt s.pc := by
  cases s <;> simp only [PollSite] at hs
  all_goals first
    | rfl
    | (rename_i x; cases x <;> rfl)

/-- Poll sites at one program counter poll at one offset. -/
theorem pollOff_pc {s s' : Softmax.Site} (hs : PollSite s) (hs' : PollSite s')
    (h : s.pc = s'.pc) : Softmax.pollOff s = Softmax.pollOff s' := by
  rw [pollOff_offAt hs, pollOff_offAt hs', h]

/-- **The softmax warps' polls at one position are of one object** (`Facts.PollOrd`,
vacuously). -/
theorem pollOrd (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) :
    Facts.PollOrd p L X .softmax := by
  intro g h k k' pc ml ml' par par' ok ok' acq acq' sc sc' hg hh _ hw hq hq' he he' hne _
  exfalso
  apply hne
  obtain ⟨-, d, hσ⟩ := hq
  obtain ⟨-, d', hσ'⟩ := hq'
  obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he (fun f h => by cases h) hσ
  obtain ⟨t', ins', o', hat', hin', hc', hf'⟩ :=
    Thread.fires hp hX he' (fun f h => by cases h) hσ'
  have hpc := PTX.Proof.fires_event_pc hf
  have hpc' := PTX.Proof.fires_event_pc hf'
  obtain ⟨hs, h1⟩ := sev_poll (Softmax.Control.shape hp hg hat hin.1 hc hf) rfl
  obtain ⟨hs', h2⟩ := sev_poll (Softmax.Control.shape hp hh hat' hin'.1 hc' hf') rfl
  have hoff := pollOff_pc hs hs' (by simp only at hpc hpc'; rw [← hpc, ← hpc'])
  rw [h1, h2, hoff]
  have hc0 : g / L.block = h / L.block := hw.1.2.2
  have hw0 : g % L.block / 32 = h % L.block / 32 := hw.2
  simp only [Softmax.bl, Softmax.stS, Softmax.stg, Softmax.warpW, hc0, hw0]

end Poll

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSoft
