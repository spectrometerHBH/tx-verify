-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Core.Tmpl
public import Lemmas.V5.Cert.CodeCert

@[expose] public section

/-! # Template-first sync, warp, fence, exit & CLC event-site combinators (`SiteStep.Sync`)

Each site combinator proves an `eventTmpl` equation (`tmpl_<op>`) and derives a `Fires`
corollary (`site_<op>`). -/

namespace PTX.V5
open PTX PTX.V5.Core PTX.V5.Cert

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {g pc : Nat}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ## Exit / return sites -/

/-- Exact template for `ret`. -/
theorem tmpl_ret {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .ret }) :
    eventTmpl A L g t ins.op = .exit := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rfl

/-- `ret` site: produces `⟨pc, .exit⟩` and `o = none`. -/
theorem site_ret {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .ret })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .exit⟩ ∧ o = none := by
  rw [tmpl_ret hc hcode] at hf
  exact hf

/-- `ret` never produces a successor state `some u`. -/
theorem site_ret_succ {gd : Option (Nat × Bool)} {u : TState} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .ret })
    (hf : Fires pc (eventTmpl A L g t ins.op) e (some u)) : False := by
  have := (site_ret hc hcode hf).2; cases this

/-- Exact template for `exit`. -/
theorem tmpl_exit {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .exit }) :
    eventTmpl A L g t ins.op = .exit := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rfl

/-- `exit` site: produces `⟨pc, .exit⟩` and `o = none`. -/
theorem site_exit {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .exit })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .exit⟩ ∧ o = none := by
  rw [tmpl_exit hc hcode] at hf
  exact hf

/-- `exit` never produces a successor state `some u`. -/
theorem site_exit_succ {gd : Option (Nat × Bool)} {u : TState} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .exit })
    (hf : Fires pc (eventTmpl A L g t ins.op) e (some u)) : False := by
  have := (site_exit hc hcode hf).2; cases this

/-! ## Fence sites -/

/-- Exact template for a proxy fence (`fence.proxy.*`) without address operand. -/
theorem tmpl_fence_proxy {gd : Option (Nat × Bool)} {kind : ProxyFence}
    {ord : Option (FenceSem × MbarScope)}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .fence (.proxy kind ord none) }) :
    eventTmpl A L g t ins.op = .fenceProxy kind (ord.map (·.2)) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rfl

/-- Proxy fence (`fence.proxy.*`) site without address operand: produces
`⟨pc, .fenceProxy kind (ord.map (·.2))⟩` and `PTX.next t`. -/
theorem site_fence_proxy {gd : Option (Nat × Bool)} {kind : ProxyFence}
    {ord : Option (FenceSem × MbarScope)}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .fence (.proxy kind ord none) })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .fenceProxy kind (ord.map (·.2))⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_fence_proxy hc hcode] at hf
  exact hf

/-- Exact template for a thread memory fence (`fence.{sc,acq_rel,acquire,release}` / `membar`). -/
theorem tmpl_fence_mem {gd : Option (Nat × Bool)} {sem : FenceSem} {scope : MbarScope}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .fence (.thread sem scope) }) :
    eventTmpl A L g t ins.op = .fence sem scope (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rfl

/-- Thread memory fence site. -/
theorem site_fence_mem {gd : Option (Nat × Bool)} {sem : FenceSem} {scope : MbarScope}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .fence (.thread sem scope) })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .fence sem scope⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_fence_mem hc hcode] at hf
  exact hf

/-- Exact template for `fence.mbarrier_init.release.cluster`. -/
theorem tmpl_fence_mbar_init {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .fenceMbarInit }) :
    eventTmpl A L g t ins.op = .fenceMbarInit (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, tmaTmpl, widenMbarScope]
  split <;> rfl

/-- `fence.mbarrier_init.release.cluster` site. -/
theorem site_fence_mbar_init {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .fenceMbarInit })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .fenceMbarInit⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_fence_mbar_init hc hcode] at hf
  exact hf

/-! ## CTA barrier sites (`bar.sync`, `bar.arrive`) -/

/-- Exact template for whole-CTA `bar.sync` (omitted participant count). -/
theorem tmpl_bar_sync {gd : Option (Nat × Bool)} {idOp : Opnd} {al : Bool} {id : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .barSync idOp al })
    (hr : readBits L g t 32 idOp = .ok id)
    (hid : id.toNat < 16) :
    eventTmpl A L g t ins.op = .bar id.toNat (PTX.next t) none .sync := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, barTmpl, hr, show ¬ 16 ≤ id.toNat by omega, ↓reduceIte]

/-- Whole-CTA `bar.sync` site. -/
theorem site_bar_sync {gd : Option (Nat × Bool)} {idOp : Opnd} {al : Bool} {id : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .barSync idOp al })
    (hr : readBits L g t 32 idOp = .ok id)
    (hid : id.toNat < 16)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .bar id.toNat none .sync⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_bar_sync hc hcode hr hid] at hf
  exact hf

/-- Exact template for `bar.sync` with explicit participant count (`barSyncN`). -/
theorem tmpl_bar_sync_n {gd : Option (Nat × Bool)} {idOp nOp : Opnd} {al : Bool}
    {id n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .barSyncN idOp nOp al })
    (hr : readBits L g t 32 idOp = .ok id) (hid : id.toNat < 16)
    (hn : readBits L g t 32 nOp = .ok n) (hn32 : n.toNat % 32 = 0) :
    eventTmpl A L g t ins.op =
      .bar id.toNat (PTX.next t)
        (if n.toNat = 0 ∨ n.toNat = L.block then none else some n.toNat) .sync := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp [eventTmpl, barTmpl, hr, hn, show ¬ 16 ≤ id.toNat by omega, hn32]

/-- `bar.sync` with explicit participant count (`barSyncN`). -/
theorem site_bar_sync_n {gd : Option (Nat × Bool)} {idOp nOp : Opnd} {al : Bool}
    {id n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .barSyncN idOp nOp al })
    (hr : readBits L g t 32 idOp = .ok id) (hid : id.toNat < 16)
    (hn : readBits L g t 32 nOp = .ok n) (hn32 : n.toNat % 32 = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .bar id.toNat
      (if n.toNat = 0 ∨ n.toNat = L.block then none else some n.toNat) .sync⟩ ∧
      o = some (PTX.next t) := by
  rw [tmpl_bar_sync_n hc hcode hr hid hn hn32] at hf
  exact hf

/-- Exact template for `bar.arrive`. -/
theorem tmpl_bar_arrive {gd : Option (Nat × Bool)} {idOp nOp : Opnd} {al : Bool}
    {id n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .barArrive idOp nOp al })
    (hr : readBits L g t 32 idOp = .ok id) (hid : id.toNat < 16)
    (hn : readBits L g t 32 nOp = .ok n) (hn32 : n.toNat % 32 = 0) (hn0 : n.toNat ≠ 0) :
    eventTmpl A L g t ins.op =
      .bar id.toNat (PTX.next t)
        (if n.toNat = 0 ∨ n.toNat = L.block then none else some n.toNat) .arrive := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp [eventTmpl, barTmpl, hr, hn, show ¬ 16 ≤ id.toNat by omega, hn32, hn0]

/-- `bar.arrive` site. -/
theorem site_bar_arrive {gd : Option (Nat × Bool)} {idOp nOp : Opnd} {al : Bool}
    {id n : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .barArrive idOp nOp al })
    (hr : readBits L g t 32 idOp = .ok id) (hid : id.toNat < 16)
    (hn : readBits L g t 32 nOp = .ok n) (hn32 : n.toNat % 32 = 0) (hn0 : n.toNat ≠ 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .bar id.toNat
      (if n.toNat = 0 ∨ n.toNat = L.block then none else some n.toNat) .arrive⟩ ∧
      o = some (PTX.next t) := by
  rw [tmpl_bar_arrive hc hcode hr hid hn hn32 hn0] at hf
  exact hf

/-! ## Warp collective sites (`elect.sync`, `shfl.sync.idx`, `vote.sync`) -/

/-- Exact template for `elect.sync`. -/
theorem tmpl_elect {gd : Option (Nat × Bool)} {ty : Option DType} {dst : Option Nat} {p : Nat}
    {mask : Opnd} {bits : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .warp ⟨.elect, ty, [dst, some p], [], some mask⟩ })
    (hm : readBits L g t 32 mask = .ok bits)
    (hmem : electMember bits.toNat (laneOf L g)) :
    eventTmpl A L g t ins.op =
      .elect bits.toNat (fun leader =>
        let t' := match dst with
          | none => t
          | some d => setReg t d (.bits 32 (BitVec.ofNat 64 leader))
        PTX.next (setReg t' p (.pred (laneOf L g == leader)))) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hrule : WarpInstr.rule ⟨.elect, ty, [dst, some p], [], some mask⟩ = some .threadElect :=
    rfl
  simp only [eventTmpl, warpTmpl, hrule, electTmpl, hm, hmem, ↓reduceIte]
  cases dst <;> rfl

/-- `elect.sync` site. -/
theorem site_elect {gd : Option (Nat × Bool)} {ty : Option DType} {dst : Option Nat} {p : Nat}
    {mask : Opnd} {bits : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .warp ⟨.elect, ty, [dst, some p], [], some mask⟩ })
    (hm : readBits L g t 32 mask = .ok bits)
    (hmem : electMember bits.toNat (laneOf L g))
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ inst leader, e = ⟨pc, .elect bits.toNat inst leader⟩ ∧
      o = some (let t' := match dst with
          | none => t
          | some d => setReg t d (.bits 32 (BitVec.ofNat 64 leader))
        PTX.next (setReg t' p (.pred (laneOf L g == leader)))) := by
  rw [tmpl_elect hc hcode hm hmem] at hf
  exact hf

/-- Exact template for full-mask `shfl.sync.b32`. -/
theorem tmpl_shfl {gd : Option (Nat × Bool)} {mode : ShflMode} {d : Nat} {p : Option Nat}
    {a b c mask : Opnd}
    {mv bv cv : BitVec 64} {av : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd,
        op := .warp { kind := .shfl mode, ty := some (.int .b 32),
                      dsts := some d :: (p.map some).toList,
                      srcs := [a, b, c], mask := some mask } })
    (hm : readBits L g t 32 mask = .ok mv) (hfull : mv.toNat = 2 ^ 32 - 1)
    (hb32 : L.block % 32 = 0)
    (ha : readValue L g t 32 a = .ok av) (hbytes : av.bytes = 4)
    (hb : readBits L g t 32 b = .ok bv) (hcv : readBits L g t 32 c = .ok cv) :
    eventTmpl A L g t ins.op =
      .shfl mode av bv.toNat cv.toNat (fun recv ok =>
        let t1 := setReg t d recv
        PTX.next (match p with | some pr => setReg t1 pr (.pred ok) | none => t1)) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  let w : WarpInstr :=
    { kind := .shfl mode, ty := some (.int .b 32), dsts := some d :: (p.map some).toList,
      srcs := [a, b, c], mask := some mask }
  have hrule : w.rule = some .threadShfl := by cases p <;> rfl
  change eventTmpl A L g t (.warp w) = _
  simp only [eventTmpl, warpTmpl, hrule]
  cases p <;> simp only [w, shflTmpl, hm, ha, hb, hcv, hfull, hb32, hbytes, and_self, ↓reduceIte,
    Option.map, Option.toList, List.head?, Option.join] <;> rfl

/-- Full-mask `shfl.sync.b32` site. -/
theorem site_shfl {gd : Option (Nat × Bool)} {mode : ShflMode} {d : Nat} {p : Option Nat}
    {a b c mask : Opnd}
    {mv bv cv : BitVec 64} {av : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd,
        op := .warp { kind := .shfl mode, ty := some (.int .b 32),
                      dsts := some d :: (p.map some).toList,
                      srcs := [a, b, c], mask := some mask } })
    (hm : readBits L g t 32 mask = .ok mv) (hfull : mv.toNat = 2 ^ 32 - 1)
    (hb32 : L.block % 32 = 0)
    (ha : readValue L g t 32 a = .ok av) (hbytes : av.bytes = 4)
    (hb : readBits L g t 32 b = .ok bv) (hcv : readBits L g t 32 c = .ok cv)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ recv ok, e = ⟨pc, .shfl mode av bv.toNat cv.toNat recv ok⟩ ∧
      o = some (let t1 := setReg t d recv
        PTX.next (match p with | some pr => setReg t1 pr (.pred ok) | none => t1)) := by
  rw [tmpl_shfl hc hcode hm hfull hb32 ha hbytes hb hcv] at hf
  exact hf

/-- Exact template for full-mask `shfl.sync.idx.b32`. -/
theorem tmpl_shfl_idx {gd : Option (Nat × Bool)} {d : Nat} {p : Option Nat} {a b c mask : Opnd}
    {mv bv cv : BitVec 64} {av : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd,
        op := .warp { kind := .shfl .idx, ty := some (.int .b 32),
                      dsts := some d :: (p.map some).toList,
                      srcs := [a, b, c], mask := some mask } })
    (hm : readBits L g t 32 mask = .ok mv) (hfull : mv.toNat = 2 ^ 32 - 1)
    (hb32 : L.block % 32 = 0)
    (ha : readValue L g t 32 a = .ok av) (hbytes : av.bytes = 4)
    (hb : readBits L g t 32 b = .ok bv) (hcv : readBits L g t 32 c = .ok cv) :
    eventTmpl A L g t ins.op =
      .shfl .idx av bv.toNat cv.toNat (fun recv ok =>
        let t1 := setReg t d recv
        PTX.next (match p with | some pr => setReg t1 pr (.pred ok) | none => t1)) :=
  tmpl_shfl hc hcode hm hfull hb32 ha hbytes hb hcv

/-- Full-mask `shfl.sync.idx.b32` site. -/
theorem site_shfl_idx {gd : Option (Nat × Bool)} {d : Nat} {p : Option Nat} {a b c mask : Opnd}
    {mv bv cv : BitVec 64} {av : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd,
        op := .warp { kind := .shfl .idx, ty := some (.int .b 32),
                      dsts := some d :: (p.map some).toList,
                      srcs := [a, b, c], mask := some mask } })
    (hm : readBits L g t 32 mask = .ok mv) (hfull : mv.toNat = 2 ^ 32 - 1)
    (hb32 : L.block % 32 = 0)
    (ha : readValue L g t 32 a = .ok av) (hbytes : av.bytes = 4)
    (hb : readBits L g t 32 b = .ok bv) (hcv : readBits L g t 32 c = .ok cv)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ recv ok, e = ⟨pc, .shfl .idx av bv.toNat cv.toNat recv ok⟩ ∧
      o = some (let t1 := setReg t d recv
        PTX.next (match p with | some pr => setReg t1 pr (.pred ok) | none => t1)) :=
  site_shfl hc hcode hm hfull hb32 ha hbytes hb hcv hf

/-- Exact template for full-mask `vote.sync.ballot.b32`. -/
theorem tmpl_vote {gd : Option (Nat × Bool)} {d a : Nat} {neg pv : Bool} {mask : Opnd}
    {mv : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd,
        op := .warp { kind := .vote .ballot neg, ty := some (.int .b 32),
                      dsts := [some d], srcs := [.reg a], mask := some mask } })
    (hm : readBits L g t 32 mask = .ok mv) (hfull : mv.toNat = 2 ^ 32 - 1)
    (hb32 : L.block % 32 = 0) (hp : t.regs a = some (.pred pv)) :
    eventTmpl A L g t ins.op =
      .vote mv.toNat (pv != neg) (fun ballot =>
        PTX.next (setReg t d (.bits 32 (BitVec.ofNat 64 ballot.toNat)))) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  let w : WarpInstr :=
    { kind := .vote .ballot neg, ty := some (.int .b 32), dsts := [some d], srcs := [.reg a],
      mask := some mask }
  have hrule : w.rule = some .threadVote := rfl
  change eventTmpl A L g t (.warp w) = _
  simp only [eventTmpl, warpTmpl, hrule]
  simp only [w, voteTmpl, hm, readPred, readReg, hp, hfull, hb32, and_self, ↓reduceIte, bind,
    Except.bind, pure, Except.pure]

/-- Full-mask `vote.sync.ballot.b32` site. -/
theorem site_vote {gd : Option (Nat × Bool)} {d a : Nat} {neg pv : Bool} {mask : Opnd}
    {mv : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd,
        op := .warp { kind := .vote .ballot neg, ty := some (.int .b 32),
                      dsts := [some d], srcs := [.reg a], mask := some mask } })
    (hm : readBits L g t 32 mask = .ok mv) (hfull : mv.toNat = 2 ^ 32 - 1)
    (hb32 : L.block % 32 = 0) (hp : t.regs a = some (.pred pv))
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ ballot, e = ⟨pc, .vote mv.toNat (pv != neg) ballot⟩ ∧
      o = some (PTX.next (setReg t d (.bits 32 (BitVec.ofNat 64 ballot.toNat)))) := by
  rw [tmpl_vote hc hcode hm hfull hb32 hp] at hf
  exact hf

/-! ## Cluster barrier sites (`barrier.cluster.{arrive,wait}`) -/

/-- Exact template for `barrier.cluster.*`. -/
theorem tmpl_cluster {gd : Option (Nat × Bool)} {cop : ClusterOp}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .cluster cop }) :
    eventTmpl A L g t ins.op = .cluster cop (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rfl

/-- `barrier.cluster.*` site. -/
theorem site_cluster {gd : Option (Nat × Bool)} {cop : ClusterOp}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .cluster cop })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .cluster cop⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_cluster hc hcode] at hf
  exact hf

/-! ## Cluster Launch Control (`clusterlaunchcontrol.*`) sites -/

/-- Exact template for `clusterlaunchcontrol.try_cancel`. -/
theorem tmpl_clc_try_cancel {gd : Option (Nat × Bool)} {multicast : Bool}
    {dst mb : Nat} {off moff : Int} {d m : Loc}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .clcTryCancel multicast dst off mb moff })
    (hd : effAddr L g t .shared dst off = .ok d)
    (hm : mbarLoc L g t mb moff = .ok m)
    (h16 : d.addr % 16 = 0) :
    eventTmpl A L g t ins.op =
      .clcIssue ⟨d, m, multicast⟩
        (if multicast then
          (List.range L.grid).filter (fun c => L.clusterOfCta c == L.clusterOfCta (g / L.block))
         else [g / L.block])
        (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, clcTmpl, hd, hm, h16, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    ofExec]

/-- `clusterlaunchcontrol.try_cancel` site. -/
theorem site_clc_try_cancel {gd : Option (Nat × Bool)} {multicast : Bool}
    {dst mb : Nat} {off moff : Int} {d m : Loc}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .clcTryCancel multicast dst off mb moff })
    (hd : effAddr L g t .shared dst off = .ok d)
    (hm : mbarLoc L g t mb moff = .ok m)
    (h16 : d.addr % 16 = 0)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .clcIssue ⟨d, m, multicast⟩
      (if multicast then
        (List.range L.grid).filter (fun c => L.clusterOfCta c == L.clusterOfCta (g / L.block))
       else [g / L.block])⟩ ∧ o = some (PTX.next t) := by
  rw [tmpl_clc_try_cancel hc hcode hd hm h16] at hf
  exact hf

/-- Exact template for `clusterlaunchcontrol.query_cancel.*`. -/
theorem tmpl_clc_query {gd : Option (Nat × Bool)} {q : ClcQuery} {dst : Nat} {src : Opnd}
    {r : ClcResponse} {v : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .clcQuery q dst src })
    (hr : readValue L g t 128 src = .ok (.clc r))
    (hv : clcQueryValue q r = .ok v) :
    eventTmpl A L g t ins.op = .clcQuery q r (PTX.next (setReg t dst v)) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  simp only [eventTmpl, clcTmpl, hr, hv, bind, Except.bind, pure, Except.pure, ofExec]

/-- `clusterlaunchcontrol.query_cancel.*` site. -/
theorem site_clc_query {gd : Option (Nat × Bool)} {q : ClcQuery} {dst : Nat} {src : Opnd}
    {r : ClcResponse} {v : Value}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .clcQuery q dst src })
    (hr : readValue L g t 128 src = .ok (.clc r))
    (hv : clcQueryValue q r = .ok v)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .clcQuery q r⟩ ∧ o = some (PTX.next (setReg t dst v)) := by
  rw [tmpl_clc_query hc hcode hr hv] at hf
  exact hf

/-- A warp barrier preserves the mask and advances after the collective event. -/
theorem tmpl_warp_bar {gd : Option (Nat × Bool)} {mask : Opnd} {bits : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .warp ⟨.barWarp, none, [], [], some mask⟩ })
    (hm : readBits L g t 32 mask = .ok bits)
    (hmem : electMember bits.toNat (laneOf L g)) :
    eventTmpl A L g t ins.op = .warpBar bits.toNat (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  change warpBarTmpl L g t mask = _
  simp [warpBarTmpl, hm, hmem]

theorem site_warp_bar {gd : Option (Nat × Bool)} {mask : Opnd} {bits : BitVec 64}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .warp ⟨.barWarp, none, [], [], some mask⟩ })
    (hm : readBits L g t 32 mask = .ok bits)
    (hmem : electMember bits.toNat (laneOf L g))
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ inst, e = ⟨pc, .warpBar bits.toNat inst⟩ ∧ o = some (PTX.next t) := by
  rwa [tmpl_warp_bar hc hcode hm hmem] at hf

/-- Predicate vote with any valid member mask. -/
theorem tmpl_vote_any {gd : Option (Nat × Bool)} {d a : Nat} {neg pv : Bool}
    {mask : Opnd} {bits : BitVec 64} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .warp ⟨.vote .any neg, some .pred, [some d], [.reg a], some mask⟩ })
    (hm : readBits L g t 32 mask = .ok bits) (hp : readPred L g t (.reg a) = .ok pv)
    (hmem : electMember bits.toNat (laneOf L g)) (hw : maskInWarp L g bits.toNat) :
    eventTmpl A L g t ins.op =
      .voteMode .any bits.toNat (pv != neg) (fun result =>
        PTX.next (setReg t d (.pred result))) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  change voteModeTmpl L g t .any d a neg mask = _
  simp [voteModeTmpl, hm, hp, hmem, hw]

theorem site_vote_any {gd : Option (Nat × Bool)} {d a : Nat} {neg pv : Bool}
    {mask : Opnd} {bits : BitVec 64} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some
      { guard := gd, op := .warp ⟨.vote .any neg, some .pred, [some d], [.reg a], some mask⟩ })
    (hm : readBits L g t 32 mask = .ok bits) (hp : readPred L g t (.reg a) = .ok pv)
    (hmem : electMember bits.toNat (laneOf L g)) (hw : maskInWarp L g bits.toNat)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ result, e = ⟨pc, .voteMode .any bits.toNat (pv != neg) result⟩ ∧
      o = some (PTX.next (setReg t d (.pred result))) := by
  rwa [tmpl_vote_any hc hcode hm hp hmem hw] at hf

theorem tmpl_set_max_reg {gd : Option (Nat × Bool)} {inc : Bool} {n : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .setMaxReg inc n })
    (hv : SetMaxNReg.validCount n = true) :
    eventTmpl A L g t ins.op = .setMaxReg inc n (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact setMaxReg_tmpl hv

theorem site_set_max_reg {gd : Option (Nat × Bool)} {inc : Bool} {n : Nat}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .setMaxReg inc n })
    (hv : SetMaxNReg.validCount n = true)
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    ∃ inst, e = ⟨pc, .setMaxReg inc n inst⟩ ∧ o = some (PTX.next t) := by
  rwa [tmpl_set_max_reg hc hcode hv] at hf

/-- Both grid dependency control actions are local steps in the single-grid model. -/
theorem tmpl_griddepcontrol {wait : Bool} :
    execLocal L g t (.misc (.gridDep wait)) = .ok (PTX.next t) := rfl

theorem site_griddepcontrol {gd : Option (Nat × Bool)} {wait : Bool}
    (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .misc (.gridDep wait) })
    (hsegment : ∀ a ∈ A, a.segmentRule L g t = none)
    (hlocal : ∀ a ∈ A, a.localRule L g t ins.op = none) :
    execLocalA A L g t ins.op = .ok (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rw [execLocalA_noSegment hsegment, execLocalRule_of_none hlocal]
  exact tmpl_griddepcontrol

theorem tmpl_trap {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .trap }) :
    eventTmpl A L g t ins.op = .ub .trap := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  rfl

theorem site_trap {gd : Option (Nat × Bool)} (hc : K.code[pc]? = some ins)
    (hcode : K.code[pc]? = some { guard := gd, op := .trap })
    (hf : Fires pc (eventTmpl A L g t ins.op) e o) :
    e = ⟨pc, .ub .trap⟩ ∧ o = none := by
  rwa [tmpl_trap hc hcode] at hf

end
end PTX.V5
