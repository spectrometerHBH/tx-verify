-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
import Kernels.InklingRelDecode.Proof.Common.BarPhasedW
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
import Kernels.InklingRelDecode.Proof.Cert.Shard4
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Lemmas.V5.Core.Exec
import Kernels.InklingRelDecode.Proof.Epilogue.Sites
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
import Kernels.InklingRelDecode.Proof.Ref.Epilogue
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Lemmas.V5.Cert.SymExec
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.Word32
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Softmax.Soft.WinIn
import Lemmas.V5.Core.Tmpl
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard5

/-! ## Common.Export.EpiEntry -/

section

public section

/-! # The entry of the epilogue, as importers see it -/

namespace PTX.Kernels.InklingRelDecode.Proof

/-- **The lane enters the epilogue typed** at its event `i` (`EpiAt`). -/
@[expose] def EpiEntry (Q : Params) (L : Launch) (X : Execution) (g i : Nat) : Prop :=
  EpiAt Q L X g i

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Export.LoaderWarp -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof

/-- An event strictly inside the loader routine comes from the loader warp: the MMA
fragment has no site there. -/
public theorem loader_warp_occ {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hF : Follow Q L X) (he : Occurs L X g k e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2344 < e.pc) (hh : e.pc < 2422) : g % L.block / 32 = 6 := by
  have hg := he.lt hX
  obtain ⟨σ,hs,hpc,-⟩ := he.site hp hX hF hu
  have hi := (hF g hg k).2 σ hs (prefix_ub_zero hs (he.noUb hX))
  obtain ⟨w,x,r,s,n,rfl⟩ := (hpc ▸ state_role σ).worker hl (by omega) (by omega)
  cases r with
  | loader => exact hi.2.1
  | mma =>
    exfalso
    change e.pc = s.site.pc at hpc
    rw [hpc] at hl hh
    generalize s.site = site at hl hh
    revert hl hh
    cases site <;> first | decide | (rename_i j; fin_cases j <;> decide)

public theorem loader_warp {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (hF : Follow Q L X) (he : X.get (g,k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hl : 2344 < e.pc) (hh : e.pc < 2422) : g % L.block / 32 = 6 :=
  loader_warp_occ hp hX hF (.inl he) hu hl hh

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.Export.PairAddress -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof

/-- The loader reads either word of the pair. MMA always reads the second.
The address and width hold before either control decision uses the bytes. -/
public theorem pair_address {Q L m X g k p a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨p,.rd a bs⟩)
    (site : p=2345 ∨ p=2423) :
    ∃ j : Fin 2, (p=2423 → j=1) ∧
      a.loc=⟨.shared,g/L.block,L.sharedBase+212992+4*j.val⟩ ∧ a.size=4 := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (by simp) ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
  change p=_ at pc
  obtain ⟨w,x,r,d,n,rfl⟩ := (pc ▸ state_role s).worker (by omega) (by omega) (by omega)
  obtain ⟨t,ins,o,ht,_,hc,fire⟩ := thread_fired hp hX he hs (by simp)
  rw [←pc] at hc fire
  have fetch : kernel.code[p]?=some ⟨none,.mem (Lib.countLoad p)⟩ := by
    rcases site with rfl|rfl
    · exact (code_at% 2345)
    · exact (code_at% 2423)
  obtain rfl := Option.some.inj (hc.symm.trans fetch)
  have ⟨addr,size⟩ := Lib.count_load_shape hp site fire
  cases r with
  | loader =>
    change p=d.site.pc at pc
    have ne (s : Loader.Site) : s.pc≠2423 := by
      cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
    have only : p=2345 := by have := ne d.site; omega
    obtain ⟨_,_,_,sub,_⟩ := ht
    change t.sub=(if d.site=.second then 1 else 0) at sub
    have small : t.sub<2 := by split at sub <;> omega
    exact ⟨⟨t.sub,small⟩,by omega,by simpa [only] using addr,size⟩
  | mma =>
    change p=d.site.pc at pc
    have ne (s : Mma.Site) : s.pc≠2345 := by
      cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
    have only : p=2423 := by have := ne d.site; omega
    obtain ⟨_,sub,_⟩ := ht
    change t.sub=0 at sub
    exact ⟨1,fun _ => rfl,by simpa [only,sub,Nat.add_assoc] using addr,size⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.Export.FinalSync -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5
variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem visits {g k e} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k)=some e) (hu : ∀ f, e.kind≠.ub f) :
    ((X.tr g).take k).countP (fun ev => Lib.finalSync ev.pc) = Lib.afterFinal e.pc := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f eq => hu f (congrArg Event.kind eq))
    ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  rw [Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu]
  exact final_prefix hp hX hg (Frame5.noUbBefore_of_get hX he) hs

theorem final_late {g j pc} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,j)=some ⟨pc,.bar 0 none .sync⟩) :
    Lib.finalSync pc=true ↔ 2≤((X.tr g).take j).countP (Execution.isBarId 0) := by
  change Lib.finalSync pc=true ↔ 2≤c0 X g j
  obtain ⟨_,bad|full|half⟩ := Lib.recorded_bar hX hp.block he
  · cases bad.1
  · have hg := V5.Frame.lt_of_get hX he
    rcases early hp hX j (noUb_before hX he) with miss|⟨dead,_⟩|⟨s,hs,pos⟩
    · obtain ⟨_,live,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp
        hg)
        hX he (by simp) ⟨control_tracked hp hX g j hg,fun _ _ => trivial⟩
      rw [miss] at live; cases live
    · obtain ⟨_,live,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp
        hg)
        hX he (by simp) ⟨control_tracked hp hX g j hg,fun _ _ => trivial⟩
      rw [dead] at live; cases live
    have cnt : s.2 (.bar 0)=c0 X g j := by rw [fcount hs,cls_bar0]
    have p := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
    change pc=_ at p
    have pcs := full.2.2
    simp only [BarRow.fullZeroSites,List.mem_cons,List.not_mem_nil,or_false] at pcs
    rcases pcs with rfl|rfl|rfl|rfl
    all_goals first
      | (obtain ⟨⟨site,t,x,w⟩,n,rfl⟩ := (p ▸ state_role s).startup (by decide)
         change _=site.pc at p
         cases site <;> first | contradiction | (rename_i r; cases r <;> contradiction) |
           (simp only [EarlyPos] at pos; change n (.bar 0)=_ at cnt; simp [Lib.finalSync]; omega))
      | (change true=true ↔ _; simp only [true_iff]; rcases s with ⟨s,n⟩
         rcases s with ⟨site,t,x,w⟩|r
         · change _=site.pc at p
           cases site <;> first | contradiction | (rename_i r; cases r <;> contradiction)
         · exact cnt ▸ pos)
  · have := half.2.1
    rw [hp.block] at this
    cases this

/-- A final rendezvous is the first of its lane. -/
theorem final_first {g j pc} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,j)=some ⟨pc,.bar 0 none .sync⟩) (site : Lib.finalSync pc=true) :
    ((X.tr g).take j).countP (fun ev => Lib.finalSync ev.pc)=0 := by
  rw [visits hp hX he (by simp)]
  simp only [Lib.finalSync,Bool.or_eq_true,beq_iff_eq] at site
  rcases site with rfl|rfl <;> rfl

/-- An event after the final rendezvous follows a final `bar.sync 0` of its lane, after both
startup arrivals. -/
theorem final_bar_before {g j e} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,j)=some e) (nu : ∀ f, e.kind≠.ub f) (late : Lib.afterFinal e.pc=1) :
    ∃ u p, u<j ∧ X.get (g,u)=some ⟨p,.bar 0 none .sync⟩ ∧ Lib.finalSync p=true ∧
      2≤((X.tr g).take u).countP (Execution.isBarId 0) := by
  have cnt := visits hp hX he nu
  rw [late] at cnt
  obtain ⟨u,ev,get,hit,_⟩ := MbarRing.Slot.exists_nth_countP
    (fun e : Event => Lib.finalSync e.pc) (c := 0) cnt.ge
  have uj : u<j := by
    have ub := (List.getElem?_eq_some_iff.mp get).1
    rw [List.length_take] at ub
    omega
  rw [List.getElem?_take_of_lt uj] at get
  have kind := Lib.final_kind hX (i := (g,u)) get hit (Frame5.noUbBefore_of_get hX he u uj ev get)
  rcases ev with ⟨p,kd⟩
  cases kind
  exact ⟨u,p,uj,get,hit,(final_late hp hX get).mp hit⟩

/-- An exit is preceded by a full barrier-0 event after both startup arrivals. -/
theorem exit_final_bar {g j pc} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,j)=some ⟨pc,.exit⟩) :
    ∃ u p, u<j ∧ X.get (g,u)=some ⟨p,.bar 0 none .sync⟩ ∧
      2≤((X.tr g).take u).countP (Execution.isBarId 0) := by
  have cnt := visits hp hX he (by simp)
  obtain ⟨_,bad⟩|⟨_,_,_,_,hc,fire⟩ := V5.Core.get_source hX he
  · cases bad
  have ret := Lib.ret_pc' hc fire rfl
  obtain rfl : pc=2855 := by simpa [Lib.retPcs] using ret
  obtain ⟨u,ev,get,hit,_⟩ := MbarRing.Slot.exists_nth_countP
    (fun e : Event => Lib.finalSync e.pc) (c := 0) cnt.ge
  have uj : u<j := by
    have ub := (List.getElem?_eq_some_iff.mp get).1
    rw [List.length_take] at ub
    omega
  rw [List.getElem?_take_of_lt uj] at get
  have kind := Lib.final_kind hX (i := (g,u)) get hit (Frame5.noUbBefore_of_get hX he u uj ev get)
  rcases ev with ⟨p,kd⟩
  cases kind
  exact ⟨u,p,uj,get,(final_late hp hX get).mp hit⟩

/-- Every event before the final-sync instruction in the control flow occurs
before any observed final rendezvous of its lane in the trace. -/
theorem before_final_sync {g j u p e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (last : X.get (g,u)=some ⟨p,.bar 0 none .sync⟩)
    (ord : 2≤((X.tr g).take u).countP (Execution.isBarId 0))
    (get : X.get (g,j)=some e) (nu : ∀ f, e.kind≠.ub f)
    (early : Lib.afterFinal e.pc=0) (other : Lib.finalSync e.pc=false) : j<u := by
  have hit := (final_late hp hX last).mpr ord
  have cnt := (visits hp hX get nu).trans early
  by_contra! le
  have ne : j≠u := by
    rintro rfl
    obtain rfl := Option.some.inj (get.symm.trans last)
    simp [hit] at other
  have mem : ⟨p,.bar 0 none .sync⟩ ∈ (X.tr g).take j :=
    List.mem_of_getElem? (by rw [List.getElem?_take_of_lt (by omega : u<j)]; exact last)
  exact List.countP_eq_zero.mp cnt _ mem hit

/-- All publication barriers come before the final barrier-0 rendezvous. -/
theorem final_after_b1 {g j u pc p c mode} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (last : X.get (g,u)=some ⟨p,.bar 0 none .sync⟩)
    (ord : 2≤((X.tr g).take u).countP (Execution.isBarId 0))
    (bar : X.get (g,j)=some ⟨pc,.bar 1 c mode⟩) : j<u := by
  obtain ⟨_,one|bad|bad⟩ := Lib.recorded_bar hX hp.block bar
  all_goals try cases bad.1
  have early : Lib.barOneSites.all (fun p => Lib.afterFinal p==0 && !Lib.finalSync p) = true :=
    by decide
  have facts := List.all_eq_true.mp early pc one.2.2
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at facts
  exact before_final_sync hp hX last ord bar (by simp) facts.1 facts.2

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.StoreAddress -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX.V5.Core (b32 b64)
open PTX PTX.Proof

private def gcheck (pc base src : Nat) : Bool := match kernel.code[pc]? with
  | some ⟨_, .mem a⟩ => decide (Export.V5Ops.GlobalStore a base src)
  | _ => false

private theorem gcheck_store :
    ∀ j : Fin 64, gcheck (Epilogue.storePc j) (2380+j.val) (1832+j.val) = true := by
  decide +kernel

private theorem gcheck_lse : gcheck 2682 2379 1831 = true := by decide +kernel

private theorem gstore_of {pc base src : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (h : gcheck pc base src = true) :
    ∃ m, ins.op = .mem m ∧ Export.V5Ops.GlobalStore m base src := by
  unfold gcheck at h
  rw [hc] at h
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [] at h <;> first | contradiction | exact ⟨_, rfl, of_decide_eq_true h⟩

private theorem mem_sites (s : Epilogue.Site) : s ∈ Epilogue.allSites := by
  cases s <;> simp [Epilogue.allSites]

private theorem site_inj {s s' : Epilogue.Site} (h : s.pc = s'.pc) : s = s' :=
  List.inj_on_of_nodup_map Epilogue.sites_nodup (mem_sites s) (mem_sites s') h

/-- The entry numbers of an epilogue state, from the launch (the numbers of `EntryNumbers`, with
the entry's validity facts read off the epilogue's own invariant). -/
private theorem entry_facts {Q L m g w} {e : Softmax.Control.Entry} (hp : Pre Q L m)
    (hg : g < L.threads) (nums : EntryNumbers Q L g w e) :
    e.split = (L.ctaidOf (g/L.block)).get .x ∧ e.head = (L.ctaidOf (g/L.block)).get .y * 6 ∧
      e.tokens = Q.nTok ∧ e.outBase = Q.oBase ∧ e.lseBase = Q.lseBase ∧
      (Ref.Mma.wordBits e.firstWord).isSome ∧ e.tokens * e.split + 11 < 2^31 := by
  obtain ⟨⟨d0,rfl⟩,first,_⟩ := nums
  have hx := (Lib.coordinate_bounds hp hg).1
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,Lib.split_index_small hp hx⟩
  rw [first]
  rfl

/-! ## The native store addresses as the legacy numbers -/

private theorem word_eq (v : Value) : Lib.word v = Ref.Epilogue.word v := by
  simp only [Lib.word, Ref.Epilogue.word, Epilogue.Control.bitsOf_eq_regBits]

private theorem tileW_eq (e : Epilogue.Control.Entry) (t : Nat) :
    Ref.Epilogue.tileW e t = BitVec.ofNat 64 (e.tile t) := by
  unfold Ref.Epilogue.tileW Ref.Epilogue.tokW Ref.Epilogue.rowW Ref.Epilogue.firstW
    Ref.Epilogue.w32 Ref.Epilogue.imm32 Epilogue.Control.Entry.tile
    Epilogue.Control.Entry.firstToken
  rw [word_eq]
  generalize Ref.Epilogue.word e.firstWord = f
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_add,
    BitVec.toNat_ofInt]
  have h1 : ∀ x : Nat, x % 2^64 % 2^32 = x % 2^32 := fun x => Nat.mod_mod_of_dvd x (by decide)
  have h2 : ∀ x : Nat, x % 2^32 % 2^64 = x % 2^32 := fun x =>
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
  have h3 : ∀ x : Nat, ((x % 2^64 : Nat) : ZMod (2^32)) = (x : ZMod (2^32)) := fun x =>
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (h1 x)
  have h4 : ∀ x : Nat, ((x % 18446744073709551616 : Nat) : ZMod (2^32)) = (x : ZMod (2^32)) :=
    h3
  have h5 : ∀ x : Nat, ((x % 4294967296 : Nat) : ZMod (2^32)) = (x : ZMod (2^32)) :=
    fun x => ZMod.natCast_mod x (2^32)
  simp only [h1, h2, show ((12 : Int) % ((2^64 : Nat) : Int)).toNat = 12 from rfl]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).1
  push_cast [h3, h4, h5, ZMod.natCast_mod]
  ring

private theorem madWide_eq (a c : Nat) :
    Ref.Epilogue.madWide (BitVec.ofNat 64 a) 4 (BitVec.ofNat 64 c) =
      BitVec.ofNat 64 ((Lib.sx a * 4 + c) % 2^64) := by
  have hi : Ref.Epilogue.imm32 4 = truncBits 32 (BitVec.ofNat 64 4) := rfl
  have hc : BitVec.ofNat 64 c = truncBits 64 (BitVec.ofNat 64 c) := by
    apply BitVec.eq_of_toNat_eq
    simp [truncBits]
  have h4 : Lib.sx 4 = 4 := Lib.sx_small (by norm_num)
  unfold Ref.Epilogue.madWide
  rw [hi, hc, Lib.madwide_s32, h4]

private theorem lse_bridge (e : Epilogue.Control.Entry) (t : Nat) :
    Value.bits 64 (Ref.Epilogue.lseAddrW e t) =
      Epilogue.Control.u64 (e.lseBase + Lib.sx (e.tile t) * 4) := by
  unfold Ref.Epilogue.lseAddrW
  rw [tileW_eq, madWide_eq]
  unfold Epilogue.Control.u64 b64
  rw [Nat.add_comm]

private theorem shift_eq (e : Epilogue.Control.Entry) (t : Nat) :
    truncBits 32 (truncBits 32 (Ref.Epilogue.tileW e t) <<< 7) =
      BitVec.ofNat 64 (e.tile t * 128 % 2^32) := by
  rw [tileW_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft]
  omega

private theorem half_eq (h : Nat) :
    truncBits 64 (truncBits 64 (BitVec.ofNat 64 (h * 64)) <<< 2) = BitVec.ofNat 64 (h * 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem sum_eq (a b : Nat) :
    truncBits 64 (truncBits 64 (BitVec.ofNat 64 a) + BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

private theorem row_eq (e : Epilogue.Control.Entry) (t : Nat) :
    Ref.Epilogue.rowAddrW e t = BitVec.ofNat 64 (e.rowAddr t + t/16%2*256) := by
  unfold Ref.Epilogue.rowAddrW
  rw [shift_eq, madWide_eq, half_eq, sum_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Epilogue.Control.Entry.rowAddr]
  omega

private theorem ofNat_mod (x : Nat) : BitVec.ofNat 64 (x % 2^64) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

private theorem step_eq (k : Nat) :
    truncBits 64 (BitVec.ofInt 64 (4 * (k : Int))) = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

private theorem word_bridge (e : Epilogue.Control.Entry) (t k : Nat) :
    Value.bits 64 (Ref.Epilogue.addrW e t k) =
      Epilogue.Control.u64 (e.rowAddr t + t/16%2*256 + 4*k) := by
  unfold Ref.Epilogue.addrW Epilogue.Control.u64 b64
  rw [row_eq, ofNat_mod]
  split
  · subst k
    rfl
  · rw [step_eq, sum_eq]

private theorem first_token {Q L m z} (hp : Pre Q L m) (hz : z < Q.b) :
    (Lib.word (b32 (Q.qStart z))).toNat = Q.qStart z := by
  have := Lib.qStart_mono hp (r := z) (r' := Q.b) hz.le le_rfl
  have := hp.cuEnd
  have := hp.nTokRange
  simp only [Lib.word, Ref.Mma.wordBits, b32, truncBits, Option.getD_some, BitVec.toNat_ofNat]
  omega

/-- The row of a valid thread: its token is inside the request. -/
private theorem valid_token {e : Softmax.Control.Entry} {t n : Nat}
    (h : Softmax.Control.validRow e t = true) (q : e.qlen = n) :
    Softmax.Control.token t < n := by
  simp only [Softmax.Control.validRow, Softmax.Control.tokenFits, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have := h.2.1
  omega

/-- **The location of an epilogue store.** The word store `j` of thread `t` writes the four
bytes of `OPart[split, first + token, 6 y + head in group, 64 (t / 16 % 2) + j]` and the LSE
store those of `LsePart[split, first + token, 6 y + head in group]`, for a row inside its
request. -/
public theorem store_address {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.wr a bs⟩)
    (site : pc = 2682 ∨ ∃ j : Fin 64, pc = 2751 + j.val + j.val/2) :
    g%L.block < 128 ∧
    Lib.tokM (g%L.block) < Q.qLen ((L.ctaidOf (g/L.block)).get .z) ∧ a.size = 4 ∧
    ((∃ j : Fin 64, pc = 2751 + j.val + j.val/2 ∧
      a.loc = oLoc Q ((L.ctaidOf (g/L.block)).get .x)
        (Q.qStart ((L.ctaidOf (g/L.block)).get .z) + Lib.tokM (g%L.block))
        ((L.ctaidOf (g/L.block)).get .y * 6 + Lib.rowM (g%L.block) % 6)
        (64 * (g%L.block/16%2) + j.val)) ∨
     (pc = 2682 ∧ g%L.block/16%2 = 0 ∧ a.loc = lseLoc Q ((L.ctaidOf (g/L.block)).get .x)
        (Q.qStart ((L.ctaidOf (g/L.block)).get .z) + Lib.tokM (g%L.block))
        ((L.ctaidOf (g/L.block)).get .y * 6 + Lib.rowM (g%L.block) % 6))) := by
  have hg := V5.Frame.lt_of_get hX he
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have range : 2565 ≤ pc ∧ pc < 2853 := by
    rcases site with rfl | ⟨j,rfl⟩
    · omega
    · have := j.isLt; omega
  obtain ⟨w,e,d,n,t,ins,u,hs,ht,inv,pce,hc,fire⟩ :=
    epilogue_event_entry hp hX hf he (by simp) range.1 range.2
  have lane := data_warp hp hX hk hs
  have nums := reached_numbers hp hX hg hk hs
  have qlen := nums.2.2
  have first := nums.2.1
  obtain ⟨hsplit,hhead,htok,hob,hlb,hbits,hrng⟩ := entry_facts hp hg nums
  have hentry := epiEntry_eq' ⟨hbits,hrng⟩ (g%L.block)
  have bz := (Lib.coordinate_bounds hp hg).2.2
  have bx := (Lib.coordinate_bounds hp hg).1
  have by_ : (L.ctaidOf (g/L.block)).get .y < 2 := (Lib.coordinate_bounds hp hg).2.1
  obtain ⟨_,sub,_,_,regs⟩ := ht
  have sub0 : t.sub = 0 := sub
  have tokEq : Softmax.Control.token (g%L.block) = Lib.tokM (g%L.block) := Lib.tokOf_eq _
  have remEq : Softmax.Control.headInGroup (g%L.block) = Lib.rowM (g%L.block) % 6 :=
    Lib.remOf_eq _
  have rowLt := Lib.rowM_lt (g%L.block)
  have firstEq : (Lib.word e.firstWord).toNat = Q.qStart ((L.ctaidOf (g/L.block)).get .z) := by
    rw [first]; exact first_token hp bz
  rcases site with rfl | ⟨j,rfl⟩
  · have hsite : d.site = .lse := site_inj (by rw [← pce]; rfl)
    have both : (epiEntry e (g%L.block)).valid = true ∧
        Epilogue.Control.lead (g%L.block) = true := by
      simpa [Epilogue.Control.Inv, hsite] using inv
    have iv : (epiEntry e (g%L.block)).valid = true := both.1
    have vt : Lib.tokM (g%L.block) < Q.qLen ((L.ctaidOf (g/L.block)).get .z) := by
      rw [← tokEq]
      exact valid_token (e := e) (by rw [hentry] at iv; exact iv) qlen
    have tn := Lib.token_lt hp bz vt
    unfold Ref.Epilogue.SiteRegs at regs
    rw [hsite] at regs
    obtain ⟨⟨-,-,-,-,-,-,reg⟩,-,-⟩ := regs
    rw [Ref.Epilogue.rLseAddr_eq, lse_bridge, hentry] at reg
    simp only [Epilogue.Control.Entry.tile, Epilogue.Control.Entry.firstToken,
      Epilogue.Control.u64] at reg
    change t.regs 2379 = some (b64 ((e.lseBase + Lib.sx ((((Lib.word e.firstWord).toNat +
      (e.tokens * e.split + Softmax.Control.token (g%L.block))) * 12 +
      (e.head + Softmax.Control.headInGroup (g%L.block))) % 2^32) * 4) % 2^64)) at reg
    rw [firstEq, hsplit, htok, hhead, hlb, tokEq, remEq] at reg
    obtain ⟨eqN,ltN,alN⟩ := Lib.lse_address hp (s := (L.ctaidOf (g/L.block)).get .x)
      (f := Q.qStart ((L.ctaidOf (g/L.block)).get .z)) (tok := Lib.tokM (g%L.block))
      (h := (L.ctaidOf (g/L.block)).get .y * 6 + Lib.rowM (g%L.block) % 6) bx (by omega) tn
    rw [eqN] at reg
    have chk : gcheck d.site.pc 2379 1831 = true := by rw [hsite]; exact gcheck_lse
    obtain ⟨m0,hop,hm⟩ := gstore_of hc chk
    rw [hop] at fire
    have loc := Export.V5Ops.fires_st_global (acc := a) (bs := bs) hm reg ltN alN sub0 fire rfl
    exact ⟨lane,vt,loc.2,Or.inr ⟨rfl,Epilogue.Control.lead_bit both.2,loc.1⟩⟩
  · have hsite : d.site = .store j := site_inj (by rw [← pce]; rfl)
    have iv : (epiEntry e (g%L.block)).valid = true := by
      simpa [Epilogue.Control.Inv, hsite] using inv
    have vt : Lib.tokM (g%L.block) < Q.qLen ((L.ctaidOf (g/L.block)).get .z) := by
      rw [← tokEq]
      exact valid_token (e := e) (by rw [hentry] at iv; exact iv) qlen
    have tn := Lib.token_lt hp bz vt
    have bd := Lib.output_word_small hp (h := ((L.ctaidOf (g/L.block)).get .y * 6 +
      Lib.rowM (g%L.block) % 6)) (d := 127) bx (by simp only [heads]; omega)
      (by simp only [headDim]; omega) tn
    simp only [heads, headDim] at bd
    unfold Ref.Epilogue.SiteRegs at regs
    rw [hsite] at regs
    obtain ⟨⟨-,-,addrs⟩,-⟩ := regs
    have reg := addrs j le_rfl
    rw [Ref.Epilogue.rAddr_eq, word_bridge, hentry] at reg
    simp only [Epilogue.Control.Entry.rowAddr, Epilogue.Control.Entry.tile,
      Epilogue.Control.Entry.firstToken, Epilogue.Control.u64] at reg
    change t.regs (2380 + j.val) = some (b64 ((e.outBase + Lib.sx (((((Lib.word e.firstWord).toNat +
      (e.tokens * e.split + Softmax.Control.token (g%L.block))) * 12 +
      (e.head + Softmax.Control.headInGroup (g%L.block))) % 2^32) * 128 % 2^32) * 4 +
      g%L.block/16%2*256 + 4*j.val) % 2^64)) at reg
    rw [firstEq, hsplit, htok, hhead, hob, tokEq, remEq] at reg
    obtain ⟨eqN,ltN,alN⟩ := Lib.word_address hp (s := (L.ctaidOf (g/L.block)).get .x)
      (f := Q.qStart ((L.ctaidOf (g/L.block)).get .z)) (tok := Lib.tokM (g%L.block))
      (h := (L.ctaidOf (g/L.block)).get .y * 6 + Lib.rowM (g%L.block) % 6)
      (hb := g%L.block/16%2) (j := j.val) bx (by omega) tn (by omega) j.isLt
    rw [eqN] at reg
    have chk : gcheck d.site.pc (2380 + j.val) (1832 + j.val) = true := by
      rw [hsite]; exact gcheck_store j
    obtain ⟨m0,hop,hm⟩ := gstore_of hc chk
    rw [hop] at fire
    have loc := Export.V5Ops.fires_st_global (acc := a) (bs := bs) hm reg ltN alN sub0 fire rfl
    exact ⟨lane,vt,loc.2,Or.inl ⟨j,rfl,loc.1⟩⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.Export.TcOperand -/

section

public section

/-! # What a collective `tcgen05` event shows, as the lanes of a warp must agree on it

A data lane's collective event is a function of the position, the round `i`, and the word its
warp's broadcast delivered (`Lib.opStatic`): the broadcast is the shuffle of the round (of the
epilogue) the lane made at the round's ordinal (`Lib.ShflAt`). The Tensor Memory object's base is
recorded as zero (`Iface.BaseRead`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX.V5.Cert (At)
open RegisterFacts (factsFrom holds_of_pointwise)
open LocalFacts (SegU)
open PhaseFacts (evAtB)
open PTX.V5.Core (b32)
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5 PTX.Proof PTX.Tmem.Pair
open PTX.V5.Domain (fires_tcWaitLd)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g j : Nat}

private theorem epi_base (b : Nat) (h : 256 + b < 2^32) :
    Lib.addBase (Lib.addBase (b32 0) 256) b = b32 (256+b) := by
  have e1 : Lib.addBase (b32 0) 256 = b32 256 := by
    simpa using Lib.addBase_bits 0 256
  rw [e1]
  have := Lib.addBase_bits 256 b
  rw [Nat.mod_eq_of_lt (by omega : 256 < 2^32)] at this
  rw [this,Nat.mod_eq_of_lt h]

private theorem offset_lt (w : Value) : Lib.bcastOffset w < 2^23 := by
  unfold Lib.bcastOffset
  omega

private theorem ld_static {A : List Assumption} {t : TState} {pc ta a : Nat} {o : Option TState}
    {ds : List Nat} {sh : TcShape} {kk : TcKind} (hr : t.regs ta = some (b32 a)) (ha : a < 2^32)
    (fire : Fires pc (eventTmpl A L g t (.tcLd ds ta sh)) ⟨pc,.tc kk⟩ o)
    (hd : V5.Domain.isTcData ⟨pc,.tc kk⟩ = true) (hw : A.any (·.tcLdWait t.pc) = false) :
    tcStatic kk = .ld a [] sh := by
  obtain ⟨vals,hev⟩ := TcOperands.fires_tcLd_addr hr ha fire hd hw
  simp only [Event.mk.injEq,Kind.tc.injEq,true_and] at hev
  subst hev
  rfl

private theorem st_static {A : List Assumption} {t : TState} {pc ta a : Nat} {o : Option TState}
    {ss : List Opnd} {sh : TcShape} {kk : TcKind} (hr : t.regs ta = some (b32 a)) (ha : a < 2^32)
    (fire : Fires pc (eventTmpl A L g t (.tcSt ta ss sh)) ⟨pc,.tc kk⟩ o)
    (hd : V5.Domain.isTcData ⟨pc,.tc kk⟩ = true) (hnp : ∀ s, sh ≠ .packed16 s)
    (hw : A.any (·.tcStWaitLd t.pc) = false) : tcStatic kk = .st a [] sh := by
  obtain ⟨vals,hev⟩ := TcOperands.fires_tcSt_addr hr ha fire hd hnp hw
  simp only [Event.mk.injEq,Kind.tc.injEq,true_and] at hev
  subst hev
  rfl

/-- The lane offset of the native softmax machine is that of the broadcast word. -/
private theorem soft_off (v : Value) : Ref.Softmax.offOf v = Lib.bcastOffset v := by
  have h : (Softmax.Control.bitsOf v).getD 0 = (Ref.Mma.wordBits v).getD 0 := by
    cases v <;> rfl
  unfold Ref.Softmax.offOf Lib.bcastOffset Lib.word
  rw [h]
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

private theorem site_of_pc (s : Softmax.Site) :
    (s.pc=1265 → s=.ldS) ∧ (s.pc=2260 → s=.ldO) ∧ (s.pc=2328 → s=.stO) ∧
      (s.pc=1009 → s=.tmemSt) := by
  cases s <;> first
    | (refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> first | rfl | (exfalso; revert h; decide +kernel))
    | (rename_i j; refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> exfalso <;> revert h <;> revert j <;>
        decide +kernel)

/-- The address a Softmax collective at an address position shows: the buffer offset of the round
and the broadcast word's offset. -/
private theorem soft_static {w n pc} {kk : TcKind} {ent : Softmax.Control.Entry}
    {d : Softmax.Control.D} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (base : Iface.BaseRead L X) (he : X.get (g,j) = some ⟨pc,.tc kk⟩)
    (tc : isTcColl ⟨pc,.tc kk⟩ = true)
    (hs : V5.Frame.stateAt (thread Q L) X g j = some (some (softState w ent d n)))
    (hk : j ≤ (X.tr g).length) (nub : NoUbBefore X g j) (hpc : pc = d.site.pc)
    (addr : pc = 1265 ∨ pc = 2260 ∨ pc = 2328 ∨ pc = 1009) :
    tcStatic kk = Lib.opStatic L (g/L.block) pc d.i d.held.base := by
  have zero : ent.base = b32 0 := recorded_zero hp hX base hk nub hs
  have nu := no_ub tc
  obtain ⟨t,ins,o,ht,-,hc,fire⟩ := thread_fired hp hX he hs nu
  obtain ⟨R0,-,hpcT,-,-,-,-,hC,-⟩ := ht
  have hd : V5.Domain.isTcData ⟨pc,.tc kk⟩ = true := by
    rw [Lib.tcdata_event hX he nu]
    simp only [Lib.dataPcs,List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq]
    omega
  obtain ⟨site,i,v⟩ := d
  obtain ⟨s1,s2,s3,s4⟩ := site_of_pc site
  rcases addr with rfl|rfl|rfl|rfl
  · obtain rfl := s1 hpc.symm
    change kernel.code[1265]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1265))
    have reg : t.regs 1676 = some (b32 (i%2*128 + Lib.bcastOffset v.base)) := by
      rw [← soft_off]; exact hC.2.2.2.2 zero
    have lt : i%2*128 + Lib.bcastOffset v.base < 2^32 := by
      unfold Lib.bcastOffset; omega
    have hw : Assumptions.all.any (·.tcLdWait t.pc) = false := by
      have : t.pc = 1265 := hpcT
      rw [this]; decide +kernel
    rw [ld_static reg lt fire hd hw]
    simp [Lib.opStatic]
  · obtain rfl := s2 hpc.symm
    change kernel.code[2260]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2260))
    have reg : t.regs 1611 = some (b32 (256 + Lib.bcastOffset v.base)) := by
      rw [← soft_off]; exact hC.2.2.2.2 zero
    have lt : 256 + Lib.bcastOffset v.base < 2^32 := by
      unfold Lib.bcastOffset; omega
    have hw : Assumptions.all.any (·.tcLdWait t.pc) = false := by
      have : t.pc = 2260 := hpcT
      rw [this]; decide +kernel
    rw [ld_static reg lt fire hd hw]
    simp [Lib.opStatic]
  · obtain rfl := s3 hpc.symm
    change kernel.code[2328]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2328))
    have reg : t.regs 1611 = some (b32 (256 + Lib.bcastOffset v.base)) := by
      rw [← soft_off]; exact hC.2.2.2.2 zero
    have lt : 256 + Lib.bcastOffset v.base < 2^32 := by
      unfold Lib.bcastOffset; omega
    have hw : Assumptions.all.any (·.tcStWaitLd t.pc) = false := by
      have : t.pc = 2328 := hpcT
      rw [this]; decide +kernel
    rw [st_static reg lt fire hd (fun _ => nofun) hw]
    simp [Lib.opStatic]
  · obtain rfl := s4 hpc.symm
    change kernel.code[1009]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1009))
    have reg : t.regs 1676 = some (b32 (i%2*128 + Lib.bcastOffset v.base)) := by
      rw [← soft_off]; exact hC.2.2.2.2 zero
    have lt : i%2*128 + Lib.bcastOffset v.base < 2^32 := by
      unfold Lib.bcastOffset; omega
    have hw : Assumptions.all.any (·.tcStWaitLd t.pc) = false := by
      have : t.pc = 1009 := hpcT
      rw [this]; decide +kernel
    rw [st_static reg lt fire hd (fun _ => nofun) hw]
    simp [Lib.opStatic]

private theorem wait_static {t : TState} {pc : Nat} {o : Option TState} {ins : Instr}
    {kk : TcKind} (hb : L.block % 32 = 0) (hc : kernel.code[pc]? = some ins)
    (fire : Fires pc (eventTmpl Assumptions.all L g t ins.op) ⟨pc,.tc kk⟩ o)
    (w : pc = 1298 ∨ pc = 2261 ∨ pc = 2608 ∨ pc = 2329 ∨ pc = 1010) :
    tcStatic kk = if pc = 2329 ∨ pc = 1010 then .waitSt else .waitLd := by
  rcases w with rfl|rfl|rfl|rfl|rfl
  · obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1298))
    have := fires_tcWaitLd hb fire
    simp only [Event.mk.injEq,Kind.tc.injEq,true_and] at this
    subst this; rfl
  · obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2261))
    have := fires_tcWaitLd hb fire
    simp only [Event.mk.injEq,Kind.tc.injEq,true_and] at this
    subst this; rfl
  · obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2608))
    have := fires_tcWaitLd hb fire
    simp only [Event.mk.injEq,Kind.tc.injEq,true_and] at this
    subst this; rfl
  · obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2329))
    have := TcOperands.fires_tcWaitSt_kind hb fire
    simp only [Event.mk.injEq,Kind.tc.injEq,true_and] at this
    subst this; rfl
  · obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1010))
    have := TcOperands.fires_tcWaitSt_kind hb fire
    simp only [Event.mk.injEq,Kind.tc.injEq,true_and] at this
    subst this; rfl

private theorem epi_site_of_pc (s : Epilogue.Site) :
    (s.pc=2607 → s=.load) ∧ (s.pc=2608 → s=.waitLd) ∧ (s.pc=2851 → s=.dealloc) := by
  cases s <;> first
    | (refine ⟨?_,?_,?_⟩ <;> intro h <;> first | rfl | (exfalso; revert h; decide +kernel))
    | (rename_i j; refine ⟨?_,?_,?_⟩ <;> intro h <;> exfalso <;> revert h <;> revert j <;>
        decide +kernel)

/-- The run of a thread up to and including an event that does not end it. -/
private theorem run_upto (hX : Consistent L kernel Assumptions.all m X) {e : Event}
    (he : X.get (g, j) = some e) (hne : ¬ V5.EventEnds e) :
    ∃ u, Run kernel Assumptions.all L g {} ((X.tr g).take (j + 1)) (some u) := by
  have hg := lt_of_get hX he
  have hk : (X.tr g)[j]? = some e := he
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨o, hr⟩ := hX.thr g hg
  have hsplit : (X.tr g).take (j + 1) ++ (X.tr g).drop (j + 1) = X.tr g :=
    List.take_append_drop _ _
  rw [← hsplit] at hr
  obtain ⟨o1, h1⟩ := V5.Core.run_prefix hr
  cases o1 with
  | none =>
    obtain ⟨e', hl, hend⟩ := V5.run_ended_last h1
    have : e' = e := by
      rw [List.getLast?_eq_getElem?, List.length_take_of_le (by omega)] at hl
      simp only [List.getElem?_take, Nat.add_sub_cancel, Nat.lt_succ_self, ↓reduceIte] at hl
      exact Option.some.inj (hl.symm.trans hk)
    subst this
    exact absurd hend hne
  | some u => exact ⟨u, h1⟩

/-- The lane's state that fires the event `j` is a concrete state of the thread's state there. -/
private theorem lane_fired (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {e : Event} {u : TState} {d : (thread Q L g).D} (he : X.get (g, j) = some e)
    (hr : Run kernel Assumptions.all L g {} ((X.tr g).take (j + 1)) (some u))
    (hs : stateAt (thread Q L) X g j = some (some d)) :
    ∃ s, Iface.LaneState L X g s ∧ (thread Q L g).AtD d s ∧
      EStep kernel Assumptions.all L g s e (some u) := by
  have hg := lt_of_get hX he
  have hk : (X.tr g)[j]? = some e := he
  rw [List.take_add_one, hk] at hr
  obtain ⟨u0, s, hru, hl0, hes⟩ := run_unsnoc _ e hr
  obtain ⟨s', hl, hgood⟩ := V5.SiteMachine.end_good (thread_sound hp hg) hru hs
  have hstop := V5.Core.stops_of_estep hes
  rcases hgood with ⟨hat, hi⟩ | ⟨f, hf⟩
  · obtain ⟨ins, -, ho⟩ := V5.SiteMachine.site_out (thread_sound hp hg) hat hi
    obtain rfl : s' = s := V5.Core.stop_unique hl hl0 ⟨_, ho⟩ hstop
    exact ⟨s', ⟨j, u0, hru, hl0⟩, hat, hes⟩
  · obtain rfl : s' = s := V5.Core.stop_unique hl hl0 ⟨_, hf⟩ hstop
    obtain ⟨mt, hm, hfire⟩ := hes
    rw [hf] at hm
    cases hm
    exact absurd hfire.2 (by simp)

private def ldWin : List (Nat × Nat) := [(2604, 2607)]

private theorem ld_fwd : Lib.fwdOk ldWin [491, 1828] = true := by decide +kernel
private theorem ld_enter : Lib.enterOk ldWin 0 = true := by decide +kernel
private theorem ld_zero : Lib.inS ldWin 0 = false := by decide +kernel
private theorem ld_events : ∀ q ∈ Lib.entryEvents ldWin, q = 2603 ∨ q = 2607 := by
  decide +kernel


/-- The registers of the steps from the epilogue's shuffle to its load: the TMEM column base
`b`, the received word `v`, its shifted and masked lane field, and the load's address. -/
private noncomputable def ldVal (b v : Value) (r : Nat) : Value :=
  if r = 1827 then Lib.addBase b (Lib.bcastOffset v)
  else if r = 1828 then v
  else if r = 1829 then b32 ((Lib.word v).toNat * 2097152 % 2^32)
  else if r = 1830 then b32 (Lib.bcastOffset v)
  else b

/-- **The address of the epilogue's load** (pcs 2604 to 2606): the column base plus the lane
field of the received word. -/
private theorem ld_seg (b v : Value) :
    SegU kernel Assumptions.all L g 2604 (factsFrom [491, 1828] (ldVal b v)) 2607
      (factsFrom [1827] (ldVal b v)) := by
  have hδ : Lib.bcastOffset v < 2^31 := by unfold Lib.bcastOffset; omega
  have sh : SegU kernel Assumptions.all L g 2604 (factsFrom [491, 1828] (ldVal b v)) 2605
      (factsFrom [491, 1829] (ldVal b v)) :=
    Lib.shiftLive (ldVal b v) (code_at% 2604) (by decide) (by simp)
      (Lib.shift_lane_word v).symm (by decide)
  have mask := Lib.lane_mask_step (L := L) (g := g) (ldVal b v) (Lib.word v).toNat
    (code_at% 2605) (by decide) (show 1829 ∈ [491, 1829] by simp) rfl
    (by simp [ldVal, Lib.bcastOffset])
    (rs' := [491, 1830]) (by decide)
  apply sh.comp (mask.comp _)
  exact Lib.sum_span true (δ := Lib.bcastOffset v) hδ (code_at% 2606) (by decide)
    (show 491 ∈ [491, 1830] by simp) rfl
    (fun _ h => Lib.delta_reg h (show 1830 ∈ [491, 1830] by simp) rfl (by omega))
    (by decide)

/-- **The TMEM address word of the epilogue's load** (pc 2607): the lane's state there holds the
column base and the received word (the thread's state), and the three local steps after the
shuffle of pc 2603 add the received lane field to the base. -/
private theorem epi_ld {w ent v n} {e : Event} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, j) = some e) (hne : ¬ V5.EventEnds e)
    (hs : stateAt (thread Q L) X g j = some (some (epiState w ent ⟨.load, v⟩ n))) :
    ∃ t ins o, t.pc = 2607 ∧
      t.regs 1827 = some (Lib.addBase (Ref.Epilogue.addBase ent.base 256) (Lib.bcastOffset v)) ∧
      kernel.code[2607]? = some ins ∧ Fires 2607 (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨u, hr⟩ := run_upto hX he hne
  obtain ⟨s, hl, hat, hes⟩ := lane_fired hp hX he hr hs
  have hat' : Ref.Epilogue.AtD (epiEntry ent (g % L.block)) L g ⟨.load, v⟩ s := hat
  obtain ⟨hpc, -, -, -, keep, hrecv⟩ := hat'
  have hpc' : s.pc = 2607 := hpc
  have h491 : s.regs 491 = some (Ref.Epilogue.addBase ent.base 256) := by
    have := keep.2.2.2.2.2.1
    rwa [Ref.Epilogue.rTmBase_eq] at this
  rw [Ref.Epilogue.rRecv_eq] at hrecv
  obtain ⟨ins, hc, -, fire⟩ := EventFrame.estep_event_source hes
  rw [hpc'] at hc fire
  refine ⟨s, ins, some u, hpc', ?_, hc, fire⟩
  have hin : Lib.inS ldWin s.pc = true := by simp [Lib.inS, ldWin, hpc']
  obtain ⟨k, e', t0, hk, hr1, ⟨s', hes'⟩, hev, hin0, hrt, hkeep⟩ :=
    Lib.lane_set ld_fwd ld_enter ld_zero hl hin
  have hspc := EventFrame.estep_source_pc hes'
  obtain ⟨ins', hc', -, fire'⟩ := EventFrame.estep_event_source hes'
  rcases ld_events e'.pc (by simpa [Lib.entryEvents] using hev) with h | h
  · have h' : s'.pc = 2603 := by omega
    rw [h', (show kernel.code[2603]? = _ from (code_at% 2603))] at hc'
    obtain rfl := (Option.some.inj hc').symm
    rw [h'] at fire'
    obtain ⟨_, _, _, _, _, _, rfl, -⟩ := fires_shfl_register fire'
    obtain ⟨w1, ent1, d1, n1, -, -, -, hs1, -⟩ :=
      epilogue_event_entry hp hX hf hk (fun f h => by cases h) (by simp) (by simp)
    obtain ⟨s2, -, hat2, hes2⟩ := lane_fired hp hX hk hr1 hs1
    have hat2' : Ref.Epilogue.AtD (epiEntry ent1 (g % L.block)) L g d1 s2 := hat2
    obtain ⟨-, sub2, acc2, fault2, -⟩ := hat2'
    have hs2 := EventFrame.estep_source_pc hes2
    obtain ⟨ins2, hc2, -, fire2⟩ := EventFrame.estep_event_source hes2
    rw [← hs2, show (2603 : Nat) = _ from h, (show kernel.code[2603]? = _ from (code_at% 2603))]
      at hc2
    obtain rfl := (Option.some.inj hc2).symm
    obtain ⟨_, _, _, recv, _, _, _, ht0⟩ := fires_shfl_register fire2
    have at0 : At t0 2604
        (factsFrom [491, 1828] (ldVal (Ref.Epilogue.addBase ent.base 256) v)) := by
      refine ⟨?_, ?_, ?_, ?_, holds_of_pointwise ?_⟩
      · simp [ht0, PTX.next, setReg]; omega
      · simpa [ht0, PTX.next, setReg] using sub2
      · simpa [ht0, PTX.next, setReg] using acc2
      · simpa [ht0, PTX.next, setReg] using fault2
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [← hkeep 491 (by simp), h491]; rfl
        · rw [← hkeep 1828 (by simp), hrecv]; rfl
    rcases ld_seg _ v _ at0 with ⟨u', hru, hu⟩ | hd
    · have : u' = s := by
        rcases V5.Core.rtg_tau_total hru hrt with h' | h'
        · rcases Relation.ReflTransGen.cases_head h' with h' | ⟨c, hc, -⟩
          · exact h'
          · exact absurd hc (no_tau_at_event (by rw [hu.1]; exact (code_at% 2607)) rfl)
        · rcases Relation.ReflTransGen.cases_head h' with h' | ⟨c, hc, -⟩
          · exact h'.symm
          · exact absurd hc (V5.Core.not_tau_of_stops (V5.Core.stops_of_estep hes))
      subst this
      exact hu.2.2.2.2.1
    · obtain ⟨f, hf'⟩ := hd.all hrt (V5.Core.stops_of_estep hes)
      obtain ⟨mt, hm, hfire⟩ := hes
      rw [hf'] at hm
      cases hm
      exact absurd hfire.2 (by simp)
  · exfalso
    rw [show s'.pc = 2607 by omega, (show kernel.code[2607]? = _ from (code_at% 2607))] at hc'
    obtain rfl := (Option.some.inj hc').symm
    obtain ⟨a, vals, hlen, rfl, ht0⟩ := V5.Core.fires_tcLd (fun s => by simp) fire'
      (by rw [show s'.pc = 2607 by omega]; decide +kernel)
    rw [ht0, EventFrame.setRegs_pc] at hin0
    simp [Lib.inS, ldWin, PTX.next, show s'.pc = 2607 by omega] at hin0

/-- What an epilogue collective shows: the load's address, the wait, or the deallocation. -/
private theorem epi_static {w n pc} {kk : TcKind} {ent : Softmax.Control.Entry}
    {d : Epilogue.Control.D} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) (he : X.get (g,j) = some ⟨pc,.tc kk⟩)
    (tc : isTcColl ⟨pc,.tc kk⟩ = true)
    (hs : V5.Frame.stateAt (thread Q L) X g j = some (some (epiState w ent d n)))
    (hk : j ≤ (X.tr g).length) (nub : NoUbBefore X g j) (hpc : pc = d.site.pc)
    (epi : pc = 2607 ∨ pc = 2608 ∨ pc = 2851) :
    tcStatic kk = Lib.opStatic L (g/L.block) pc ent.limit d.received := by
  have zero : ent.base = b32 0 := recorded_zero hp hX base hk nub hs
  have nu := no_ub tc
  have hg := lt_of_get hX he
  obtain ⟨t,ins,o,-,-,hc,fire⟩ := thread_fired hp hX he hs nu
  obtain ⟨site,v⟩ := d
  obtain ⟨s1,s2,s3⟩ := epi_site_of_pc site
  rcases epi with rfl|rfl|rfl
  · obtain rfl := s1 hpc.symm
    clear t ins o hc fire
    obtain ⟨t,ins,o,hpcT,reg,hc,fire⟩ := epi_ld hp hX hf he
      (fun h => by rcases h with ⟨f,h⟩|h <;> cases h) hs
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2607))
    have hd : V5.Domain.isTcData ⟨2607,.tc kk⟩ = true := by
      rw [Lib.tcdata_event hX he nu]
      simp [Lib.dataPcs]
    have lt : Lib.bcastOffset v < 2^23 := offset_lt v
    have b0 : Ref.Epilogue.addBase (b32 0) 256 = Lib.addBase (b32 0) 256 := rfl
    rw [zero,b0,epi_base _ (by omega)] at reg
    have hw : Assumptions.all.any (·.tcLdWait t.pc) = false := by
      have : t.pc = 2607 := hpcT
      rw [this]; decide +kernel
    rw [ld_static reg (by omega) fire hd hw]
    simp [Lib.opStatic,Lib.bcastOffset]
  · obtain rfl := s2 hpc.symm
    change kernel.code[2608]? = some ins at hc
    have := wait_static (hb := by simp [hp.block]) hc fire (by simp)
    rw [this]
    simp [Lib.opStatic]
  · obtain rfl := s3 hpc.symm
    have res : isTmemOp ⟨2851,.tc kk⟩ = true := by
      have := Lib.tcColl_event hX he nu
      rw [tc] at this
      simpa [Lib.dataPcs] using this.symm
    obtain ⟨_,grp,dst,act,eq⟩ := tmemOp_resource res
    simp only [Event.mk.injEq,Kind.tc.injEq] at eq
    obtain ⟨-,rfl⟩ := eq
    change kernel.code[2851]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2851))
    obtain ⟨a,h1,h2,h3,-⟩ := Epilogue.dealloc_kind fire rfl
    subst h1 h2 h3
    have zero := dealloc_zero hp hX hf base hg he
    simp [tcStatic,Lib.opStatic,zero]

private theorem wait_at {s : (thread Q L g).D} {pc : Nat} {kk : TcKind}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,j) = some ⟨pc,.tc kk⟩) (tc : isTcColl ⟨pc,.tc kk⟩ = true)
    (hs : V5.Frame.stateAt (thread Q L) X g j = some (some s)) (hpc : pc = (thread Q L g).pc s)
    (w : pc = 1298 ∨ pc = 2261 ∨ pc = 2608 ∨ pc = 2329 ∨ pc = 1010) :
    tcStatic kk = if pc = 2329 ∨ pc = 1010 then .waitSt else .waitLd := by
  obtain ⟨t,ins,o,-,-,hc,fire⟩ := thread_fired hp hX he hs (no_ub tc)
  rw [← hpc] at hc fire
  exact wait_static (by simp [hp.block]) hc fire w

/-- **What a collective `tcgen05` event shows.** The event's static part is a function of the
position, the round `i` and the word `w` of the broadcast; at an address position the broadcast is
the lane's shuffle of the round's ordinal. -/
public theorem tc_operand (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {pc : Nat} {kk : TcKind}
    (he : X.get (g,j) = some ⟨pc,.tc kk⟩) (tc : isTcColl ⟨pc,.tc kk⟩ = true) :
    ∃ i w, (∃ R e', Lib.dataPcs.map (fun P => ((X.tr g).take j).countP (fun x => x.pc == P)) =
        Lib.tcVec pc i R e') ∧
      (pc ∈ Lib.addrPcs → Lib.ShflAt X g (Lib.bcastPc pc)
        (1+Iface.preloadCount Q L (g/L.block)+Lib.shflBase i) w) ∧
      tcStatic kk = Lib.opStatic L (g/L.block) pc i w := by
  obtain ⟨s,hs,inv,hi,hk,nub,wh⟩ := tc_where hp hX hf he tc
  have nu := no_ub tc
  rcases wh with ⟨st,n',eq,hpc,res⟩|⟨w,ent,d,n',eq,hpc,loop⟩|⟨w,ent,d,n',eq,hpc,where_⟩
  · cases eq
    have cnt (P : Nat) : ((X.tr g).take j).countP (fun x => x.pc == P) = n' (.atPc P) :=
      (fcount hs (.atPc P)).symm
    change Zero n' at inv
    refine ⟨0,b32 0,⟨0,0,?_⟩,fun h => ?_,?_⟩
    · rw [Lib.tcVec_off (hpc ▸ startup_tc_pc st.site)]
      rw [List.map_congr_left (g := fun _ => 0) (fun P hP => by
        rw [cnt P]; exact inv P (List.mem_cons_of_mem _ hP))]
      simp [Lib.dataPcs]
    · exfalso
      simp only [Lib.addrPcs,List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    · have ev := start_ev hp hX he hs nu
      obtain ⟨site,t,x,w⟩ := st
      rcases res with rfl|rfl
      all_goals
        cases site <;> simp [Startup.Ev,Startup.Site.pc] at ev hpc
        all_goals first
          | (subst ev; simp [tcStatic,Lib.opStatic])
          | (rename_i r; cases r <;> simp [Startup.Entry.pc] at hpc)
  · cases eq
    obtain ⟨cntInv,vis⟩ := inv
    have cnt (P : Nat) : ((X.tr g).take j).countP (fun x => x.pc == P) = n' (.atPc P) :=
      (fcount hs (.atPc P)).symm
    refine ⟨d.i,d.held.base,⟨n' (.atPc 2326),0,?_⟩,fun h => ?_,?_⟩
    · rw [List.map_congr_left (g := Softmax.softCount d.site d.i (n' (.atPc 2326)))
        (fun P hP => by rw [cnt P]; exact cntInv P hP),hpc]
      exact soft_vec d.site _ _ (hpc ▸ loop)
    · obtain ⟨s1,s2,s3,s4⟩ := site_of_pc d.site
      simp only [Lib.addrPcs,List.mem_cons,List.not_mem_nil,or_false,Lib.loopTcPcs] at h loop
      have held : Softmax.held d.site = true := by
        rcases h with rfl|rfl|rfl|rfl|rfl
        · rw [s1 hpc.symm]; rfl
        · rw [s2 hpc.symm]; rfl
        · rw [s3 hpc.symm]; rfl
        · rw [s4 hpc.symm]; rfl
        · omega
      have := shfl_held hp hX hk hs nub held
      have b : Lib.bcastPc pc = 1261 := by
        simp only [Lib.bcastPc]
        split_ifs with e
        · omega
        · rfl
      rw [b]
      exact this
    · simp only [Lib.loopTcPcs,List.mem_cons,List.not_mem_nil,or_false] at loop
      by_cases a : pc = 1265 ∨ pc = 2260 ∨ pc = 2328 ∨ pc = 1009
      · rw [soft_static hp hX base he tc hs hk nub hpc a]
      · have w : pc = 1298 ∨ pc = 2261 ∨ pc = 2329 ∨ pc = 1010 := by omega
        rw [wait_at hp hX he tc hs hpc (by omega)]
        rcases w with rfl|rfl|rfl|rfl <;> simp [Lib.opStatic]
  · cases eq
    obtain ⟨cntInv,live⟩ := inv
    have cnt (P : Nat) : ((X.tr g).take j).countP (fun x => x.pc == P) = n' (.atPc P) :=
      (fcount hs (.atPc P)).symm
    refine ⟨ent.limit,d.received,
      ⟨n' (.atPc 2326),if (epiEntry ent (g%L.block)).skip then 0 else 1,?_⟩,fun h => ?_,?_⟩
    · rw [List.map_congr_left (g := fun P => Softmax.softCount .epilogue ent.limit
        (n' (.atPc 2326))
        P+Epilogue.epiCount (epiEntry ent (g%L.block)).skip d.site P)
        (fun P hP => by rw [cnt P]; exact cntInv P hP),hpc]
      exact epi_vec _ d.site _ _ (fun h => live (.inr (.inr h))) (hpc ▸ where_)
    · have p2607 : pc = 2607 := by
        simp only [Lib.addrPcs,List.mem_cons,List.not_mem_nil,or_false] at h
        omega
      subst p2607
      obtain ⟨s1,-,-⟩ := epi_site_of_pc d.site
      have site := s1 hpc.symm
      obtain ⟨-,load,-⟩ := shfl_epi hp hX hk hs nub
      have := load site
      simpa [Lib.bcastPc] using this
    · exact epi_static hp hX hf base he tc hs hk nub hpc where_

/-- **The round of a softmax tensor collective at an address position**: the loads of the score
and the accumulator (pc 1265, 2260) and the stores of the probabilities and the accumulator
(pc 1009, 2328) of round `i` follow `i + 1` successful polls of `s_ready`, `i` of `o_done` (`i - 1`
before the accumulator wait), and show the address of the round. -/
theorem soft_round (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {pc : Nat} {kk : TcKind}
    (he : X.get (g,j) = some ⟨pc,.tc kk⟩) (tc : isTcColl ⟨pc,.tc kk⟩ = true)
    (hpc : pc = 1265 ∨ pc = 2260 ∨ pc = 1009 ∨ pc = 2328) :
    ∃ i w, V5.pollRound 1257 ((X.tr g).take j) = i+1 ∧
      V5.pollRound 2239 ((X.tr g).take j) = (if pc = 1265 then i-1 else i) ∧
      Softmax.Export.mandatory ((X.tr g).take j) + 2 = 4*i + Lib.softPos pc i ∧
      tcStatic kk = Lib.opStatic L (g/L.block) pc i w ∧ ((pc = 2260 ∨ pc = 2328) → 0 < i) := by
  obtain ⟨s,hs,inv,hi,hk,nub,wh⟩ := tc_where hp hX hf he tc
  rcases wh with ⟨st,n',eq,hp',h1115⟩|⟨w,ent,d,n',eq,hp',loop⟩|⟨w,ent,d,n',eq,hp',h26⟩
  · omega
  swap
  · omega
  · cases eq
    have hg := V5.Frame.lt_of_get hX he
    have ref := (reached_table hf hg nub hs).2
    change Softmax.Ref _ d (softCounts n') at ref
    have cnt (key : Cls) : n' key = ((X.tr g).take j).countP (cls key) := fcount hs key
    have sc := congrArg Softmax.Cnt.s ref.ledger
    have oc := congrArg Softmax.Cnt.o ref.ledger
    change n' (.poll 1257) = d.i + d.site.afterS.toNat at sc
    change n' (.poll 2239) = (if d.site.afterO then d.i else d.i-1) at oc
    obtain ⟨s1,s2,s3,s4⟩ := site_of_pc d.site
    have site : d.site = .ldS ∨ d.site = .ldO ∨ d.site = .tmemSt ∨ d.site = .stO := by
      rcases hpc with h|h|h|h
      · exact .inl (s1 (hp'.symm.trans h))
      · exact .inr (.inl (s2 (hp'.symm.trans h)))
      · exact .inr (.inr (.inl (s4 (hp'.symm.trans h))))
      · exact .inr (.inr (.inr (s3 (hp'.symm.trans h))))
    have nz : ∀ x, x = d.site → d.site.afterS = true := fun x hx => by
      rcases site with h|h|h|h <;> rw [h] <;> rfl
    have aS := nz _ rfl
    rw [aS,cnt] at sc
    rw [cnt] at oc
    have fixed := soft_fixed_total hp hX hk hs nub
    simp only [cnt] at fixed
    have pos : Softmax.syncPosition d.site d.i = Lib.softPos pc d.i := by
      rcases hpc with h|h|h|h
      · rw [s1 (hp'.symm.trans h)]
        simp [h, Softmax.syncPosition, Lib.softPos]
      · rw [s2 (hp'.symm.trans h)]
        simp [h, Softmax.syncPosition, Lib.softPos]
      · rw [s4 (hp'.symm.trans h)]
        simp [h, Softmax.syncPosition, Lib.softPos]
      · rw [s3 (hp'.symm.trans h)]
        simp [h, Softmax.syncPosition, Lib.softPos]
    refine ⟨d.i,d.held.base,?_,?_,?_,?_,?_⟩
    · change V5.pollRound 1257 _ = _ at sc
      simpa using sc
    · change V5.pollRound 2239 _ = _ at oc
      rw [oc]
      rcases hpc with h|h|h|h
      · rw [s1 (hp'.symm.trans h)]; simp [h, Softmax.Site.afterO]
      · rw [s2 (hp'.symm.trans h)]; simp [h, Softmax.Site.afterO]
      · rw [s4 (hp'.symm.trans h)]; simp [h, Softmax.Site.afterO]
      · rw [s3 (hp'.symm.trans h)]; simp [h, Softmax.Site.afterO]
    · simp only [Softmax.fixedCount, pos] at fixed
      exact fixed
    · rw [soft_static hp hX base he tc hs hk nub hp' (by omega)]
    · intro h
      refine ref.late ?_
      rcases h with h|h
      · rw [s2 (hp'.symm.trans h)]; rfl
      · rw [s3 (hp'.symm.trans h)]; rfl

/-- **The round of a softmax store**: the probability store (pc 1009) and the rescale store
(pc 2328) of round `i` follow `i + 1` successful polls of `s_ready` and `i` of `o_done`, and show
the address of the round. -/
public theorem st_round (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {pc : Nat} {kk : TcKind}
    (he : X.get (g,j) = some ⟨pc,.tc kk⟩) (tc : isTcColl ⟨pc,.tc kk⟩ = true)
    (hpc : pc = 1009 ∨ pc = 2328) :
    ∃ i w, V5.pollRound 1257 ((X.tr g).take j) = i+1 ∧ V5.pollRound 2239 ((X.tr g).take j) = i ∧
      Softmax.Export.mandatory ((X.tr g).take j) + 2 = 4*i + (if pc = 1009 then 3 else 2) ∧
      tcStatic kk = Lib.opStatic L (g/L.block) pc i w := by
  obtain ⟨i,w,a,b,c,d,-⟩ := soft_round hp hX hf base he tc (by omega)
  refine ⟨i,w,a,?_,?_,d⟩
  · rw [b]; rcases hpc with rfl|rfl <;> simp
  · rw [c]; rcases hpc with rfl|rfl <;> simp [Lib.softPos]

/-- **The round of a softmax load**: the score load (pc 1265) of round `i` has the round's
polls, `i - 1` of `o_done`, and sits at `4 i - 2` mandatory rendezvous (none in round zero); the
accumulator load (pc 2260) at `4 i`. -/
public theorem ld_round (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {pc : Nat} {kk : TcKind}
    (he : X.get (g,j) = some ⟨pc,.tc kk⟩) (tc : isTcColl ⟨pc,.tc kk⟩ = true)
    (hpc : pc = 1265 ∨ pc = 2260) :
    ∃ i w, V5.pollRound 1257 ((X.tr g).take j) = i+1 ∧
      V5.pollRound 2239 ((X.tr g).take j) = (if pc = 1265 then i-1 else i) ∧
      Softmax.Export.mandatory ((X.tr g).take j) + 2 =
        4*i + (if pc = 1265 then (if i = 0 then 2 else 0) else 2) ∧
      tcStatic kk = Lib.opStatic L (g/L.block) pc i w ∧ (pc = 2260 → 0 < i) := by
  obtain ⟨i,w,a,b,c,d,e⟩ := soft_round hp hX hf base he tc (by omega)
  exact ⟨i,w,a,b,by rw [c]; simp [Lib.softPos]; rcases hpc with rfl|rfl <;> simp,d,
    fun h => e (.inl h)⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end
