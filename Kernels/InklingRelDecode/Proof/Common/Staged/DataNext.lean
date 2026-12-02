-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.EpilogueEvent
public import Kernels.InklingRelDecode.Proof.Lib.TcDataEvent
public import Kernels.InklingRelDecode.Proof.Softmax.EventKinds
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard4

/-! ## Common.Export.DataNext -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX.V5.Core (b32)
open PTX PTX.V5.Progress PTX.Proof

private theorem next_pc {L m X g p l q ok a sc}
    (hn : NextEv L kernel Assumptions.all m X g ⟨p,.wait l q ok a sc⟩) : p ∈ Lib.pollSites := by
  obtain ⟨_,hy,_,he⟩ := hn
  exact (Lib.poll_site hy he).1

public theorem prologue_next {L m X g ev} (hn : NextEv L kernel Assumptions.all m X g ev)
    (lo : 27≤ev.pc) (hi : ev.pc<574) : ∀ l q ok a sc, ev.kind ≠ .wait l q ok a sc := by
  obtain ⟨p,k⟩ := ev
  rintro l q ok a sc rfl
  have hs := next_pc hn
  simp only [Lib.pollSites,List.mem_cons,List.not_mem_nil,or_false] at hs
  change 27≤p at lo; change p<574 at hi; omega

/-- The mbarrier at a shared offset that a register holds. -/
private theorem shared_loc {Q L m g t r a} (hp : Pre Q L m)
    (h : t.regs r = some (b32 ((L.sharedBase + a) % 2^32))) (bound : a < sharedBytes)
    (aligned : a % 8 = 0) : mbarLoc L g t r 0 = .ok (MbarRow.loc L g a) := by
  have range := hp.sharedRange
  have align := hp.sharedAlignment
  have ha : L.sharedBase + a < 2^32 := by omega
  rw [Nat.mod_eq_of_lt ha] at h
  exact V5.Core.mbarLoc_b32 h ha (by omega)

private theorem poll {L g t ev o pc dst base par a q} (loc : mbarLoc L g t base 0 =
    .ok (MbarRow.loc L g a)) (reg : t.regs par = some (b32 q)) (small : q < 2)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarWait dst base 0 (.reg par) true .cta))
      ev o) : RowCert.Wait ev (MbarRow.loc L g a) q := by
  obtain ⟨ok,h⟩ :=
    Export.V5Ops.fires_wait_exact (by rfl) loc (V5.Core.readBits_b32 reg (by omega)) hf
  refine ⟨ok,?_⟩
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show q < 2^64 by omega),
    Nat.mod_eq_of_lt small] using h

/-- The `s_ready` poll of round `i` from the native softmax state. -/
private theorem waitS_shape {Q L m g e R0 i v t ins ev o} (hp : Pre Q L m)
    (ht : Ref.Softmax.AtD e L g R0 ⟨.waitS,i,v⟩ t) (hc : kernel.code[1257]? = some ins)
    (hf : Fires 1257 (eventTmpl Assumptions.all L g t ins.op) ev o) :
    Softmax.ObjectEv L g i .waitS ev := by
  obtain ⟨-,-,-,-,-,⟨-,-,⟨-,h874,h875⟩,-⟩,-⟩ := ht
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1257))
  apply poll (base := 874) (par := 875) _ h875 (by omega) hf
  apply shared_loc hp
  · rw [h874]
    rw [show L.sharedBase+i%2*8+213280 = L.sharedBase+(213280+8*(i%2)) by omega]
    rfl
  · change 213280 + 8*(i%2) < 213340; omega
  · change (213280 + 8*(i%2))%8=0; omega

/-- The `o_done` poll of round `i` from the native softmax state. -/
private theorem waitO_shape {Q L m g e R0 i v t ins ev o} (hp : Pre Q L m)
    (hK : EpiIn e L g R0) (ht : Ref.Softmax.AtD e L g R0 ⟨.waitO,i,v⟩ t)
    (hc : kernel.code[2239]? = some ins)
    (hf : Fires 2239 (eventTmpl Assumptions.all L g t ins.op) ev o) :
    Softmax.ObjectEv L g i .waitO ev := by
  obtain ⟨-,-,-,-,hF,⟨-,-,-,-,h1532⟩,-⟩ := ht
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2239))
  apply poll (base := 623) (par := 1532) _ h1532 (by omega) hf
  exact shared_loc hp ((hF 623 (Ref.Softmax.input_fresh (by simp))).trans hK.oDone)
    (by decide) (by decide)

public theorem softmax_next {Q L m X g pc l q ok a sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨pc,.wait l q ok a sc⟩)
    (reg : (574≤pc ∧ pc<2331) ∨ (2560≤pc ∧ pc<2565)) :
    a=true ∧ sc=.cta ∧
    ((pc=1257 ∧ l=MbarRow.loc L g (Iface.sReady ⟨V5.pollRound 1257 (X.tr g)%2,by omega⟩) ∧
      q=V5.pollRound 1257 (X.tr g)/2%2) ∨
     (pc=2239 ∧ l=MbarRow.loc L g Iface.oDone ∧ q=V5.pollRound 2239 (X.tr g)%2)) := by
  have sites := next_pc hn
  simp only [Lib.pollSites,List.mem_cons,List.not_mem_nil,or_false] at sites
  have pcs : pc=1257 ∨ pc=2239 := by omega
  obtain ⟨s,hs,inv,eq,t,ins,o,ht,hc,fire⟩ := next_state hp hf hn (fun _ => nofun)
  change pc=_ at eq
  obtain ⟨w,e,d,n,rfl⟩ := (eq ▸ state_role s).softmax (by omega) (by omega)
  change pc=d.site.pc at eq
  have ref : Softmax.Ref _ d (softCounts n) := inv.2
  have cnt (p) : n (.poll p) = V5.pollRound p (X.tr g) := by
    simpa only [List.take_length,cls,V5.pollRound] using fcount hs (.poll p)
  obtain ⟨s,i,v⟩ := d
  obtain ⟨R0,⟨-,hK⟩,hat⟩ := ht
  change pc=s.pc at eq
  have only (s : Softmax.Site) : (s.pc=1257 → s=.waitS) ∧ (s.pc=2239 → s=.waitO) := by
    cases s <;> first | decide | (rename_i j; revert j; decide +kernel)
  rcases pcs with rfl|rfl
  · obtain rfl := (only s).1 eq.symm
    have ord := (cnt 1257).symm.trans (congrArg Softmax.Cnt.s ref.ledger)
    change V5.pollRound 1257 (X.tr g)=i at ord
    obtain ⟨_,kind⟩ := waitS_shape hp hat hc fire
    obtain ⟨rfl,rfl,_,rfl,rfl⟩ := Kind.wait.inj kind
    exact ⟨rfl,rfl,.inl ⟨rfl,ord ▸ rfl,ord ▸ rfl⟩⟩
  · obtain rfl := (only s).2 eq.symm
    have ord := (cnt 2239).symm.trans (congrArg Softmax.Cnt.o ref.ledger)
    change V5.pollRound 2239 (X.tr g)=i-1 at ord
    have pos : 0 < i := ref.oWait rfl
    obtain ⟨_,kind⟩ := waitO_shape hp hK hat hc fire
    obtain ⟨rfl,rfl,_,rfl,rfl⟩ := Kind.wait.inj kind
    exact ⟨rfl,rfl,.inr ⟨rfl,rfl,by omega⟩⟩

public theorem epilogue_next {Q L m X g pc l q ok a sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨pc,.wait l q ok a sc⟩) (lo : 2565≤pc) :
    pc=2565 ∧ l=MbarRow.loc L g Iface.oFinal ∧ q=0 ∧ a=true ∧ sc=.cta := by
  have sites := next_pc hn
  simp only [Lib.pollSites,List.mem_cons,List.not_mem_nil,or_false] at sites
  have pc0 : pc=2565 := by omega
  obtain ⟨s,_,inv,eq,t,ins,o,ht,hc,fire⟩ := next_state hp hf hn (fun _ => nofun)
  change pc=_ at eq
  obtain ⟨w,e,d,n,rfl⟩ := (eq ▸ state_role s).epilogue lo (by omega) inv.1
  change pc=d.site.pc at eq
  subst pc0
  obtain ⟨_,kind⟩ := epilogue_wait_shape hp ht eq.symm hc fire
  obtain ⟨rfl,rfl,_,rfl,rfl⟩ := Kind.wait.inj kind
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Complete classification of a data role's witnessed next event. The ordinary
branch covers arithmetic segments' next observable instruction; the final ret
is exposed separately for progress assembly. -/
public theorem data_next {Q L m X g e} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g e)
    (region : (27≤e.pc ∧ e.pc<2331) ∨ (2560≤e.pc ∧ e.pc<2856)) :
    ((∀ l q ok a sc, e.kind ≠ .wait l q ok a sc) ∧ e.kind ≠ .exit) ∨
    (e.pc=2855 ∧ e.kind=.exit) ∨
    (∃ ok, e.pc=1257 ∧ e.kind=.wait
      (MbarRow.loc L g (Iface.sReady ⟨V5.pollRound 1257 (X.tr g)%2,by omega⟩))
      (V5.pollRound 1257 (X.tr g)/2%2) ok true .cta) ∨
    (∃ ok, e.pc=2239 ∧ e.kind=.wait (MbarRow.loc L g Iface.oDone)
      (V5.pollRound 2239 (X.tr g)%2) ok true .cta) ∨
    (∃ ok, e.pc=2565 ∧ e.kind=.wait (MbarRow.loc L g Iface.oFinal) 0 ok true .cta) := by
  obtain ⟨p,k⟩ := e
  change (27≤p ∧ p<2331) ∨ (2560≤p ∧ p<2856) at region
  cases k with
  | exit =>
    obtain ⟨_,hY,_,he⟩ := hn
    obtain ⟨_,bad⟩ | ⟨_,_,_,_,hc,fire⟩ := V5.Core.get_source hY he
    · cases bad
    exact .inr (.inl ⟨by simpa [Lib.retPcs] using Lib.ret_pc' hc fire rfl,rfl⟩)
  | wait l q ok a sc =>
    by_cases ep : 2565≤p
    · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := epilogue_next hp hf hn ep
      exact .inr (.inr (.inr (.inr ⟨_,rfl,rfl⟩)))
    by_cases pro : p<574
    · exact (prologue_next hn (by change 27≤p; omega) pro l q ok a sc rfl).elim
    obtain ⟨rfl,rfl,h⟩ := softmax_next hp hf hn (by omega)
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact .inr (.inr (.inl ⟨_,rfl,rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨_,rfl,rfl⟩)))
  | _ => exact .inl ⟨fun _ _ _ _ _ => nofun,nofun⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end

/-! ## Common.Export.Next -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.V5.Progress

@[expose] def FailsAt (L : Launch) (m : Mem0) (X : Execution) (g pc : Nat) : Prop :=
  ∃ l q sc, NextEv L kernel Assumptions.all m X g ⟨pc,.wait l q false true sc⟩

end PTX.Kernels.InklingRelDecode.Proof

end
end
