-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Cluster.Unit
import Kernels.InklingRelDecode.Proof.Common.RoleView.Mma
public import Kernels.InklingRelDecode.Proof.Mma.CommitHistory
public import Kernels.InklingRelDecode.Proof.Mma.CommitTrace
import Kernels.InklingRelDecode.Proof.Cert.Shard4

/-! ## Mma.Export.Operands -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.Proof
open PTX.V5.Core (countP_take_mono)

private def positions_Operands := (List.finRange 8).map qkPc ++ (List.finRange 8).map pvPc

private theorem checked_Operands :
    V5.Domain.OpPcsFast kernel.code (Export.OpClass.isClass .tcMma) positions_Operands=true := by
  decide +kernel

private theorem site_form_Operands (s : Site) (hit : s.pc ∈ positions_Operands) :
    (∃ j,s=.qk j) ∨ ∃ j,s=.pv j := by
  cases s <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩ | exact absurd hit (by decide +kernel)

private def InTile (L : Launch) (op : TcMma.Operand) (l : Loc) : Prop :=
  l.space=.shared ∧ match op with
    | .a => L.sharedBase+196608≤l.addr ∧ l.addr<L.sharedBase+212992
    | .b => L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+196608

private theorem q_tile {Q L m i s} (hp : Pre Q L m) (j : Fin 8)
    (desc : s.descriptor=Lib.qkDesc) (atmem : s.aTmem=none)
    (a : s.a=⟨qWord L j*16,0,1024,0,false,false,.b128⟩)
    (b : s.b=⟨kWord L i j*16,0,1024,0,false,false,.b128⟩)
    {op idx l} (atByte : TcMma.OperandSpec.byteLoc s op idx=some l) :
    InTile L op l ∧ l.cta=s.lowCta ∧ (op=.b → Iface.InSlot L (i%3) l.addr) := by
  have align := hp.sharedAlignment
  have bound := j.isLt
  cases op with
  | a =>
    let base := L.sharedBase+196608+8192*(j.val/4)
    have start : qWord L j*16=base+32*(j.val%4) := by dsimp [qWord,qLo,base]; omega
    rw [start] at a
    obtain ⟨sp,cta,lo,hi⟩ := Lib.qk_a_foot desc (B := base) (by dsimp [base]; omega)
      (by omega) a atmem atByte
    exact ⟨⟨sp,by dsimp [base] at lo hi; exact ⟨by omega,by omega⟩⟩,cta,fun h => by cases h⟩
  | b =>
    let base := L.sharedBase+32768*(i%3)+16384*(j.val/4)
    have start : kWord L i j*16=base+32*(j.val%4) := by dsimp [kWord,kLo,base]; omega
    rw [start] at b
    obtain ⟨sp,cta,lo,hi⟩ := Lib.qk_b_foot desc (B := base) (by dsimp [base]; omega)
      (by omega) b atByte
    refine ⟨⟨sp,by dsimp [base] at lo hi; exact ⟨by omega,by omega⟩⟩,cta,fun _ => ?_⟩
    dsimp [base] at lo hi
    unfold Iface.InSlot
    omega

private theorem v_tile {Q L m i s} (hp : Pre Q L m) (j : Fin 8)
    (desc : s.descriptor=Lib.pvDesc) (atmem : ∃ a,s.aTmem=some a)
    (b : s.b=⟨vWord L i j*16,16384,1024,0,false,false,.b128⟩)
    {op idx l} (atByte : TcMma.OperandSpec.byteLoc s op idx=some l) :
    InTile L op l ∧ l.cta=s.lowCta ∧ (op=.b → Iface.InSlot L ((i-1)%3) l.addr) := by
  cases op with
  | a =>
    obtain ⟨a,eq⟩ := atmem
    rw [Lib.pv_a_none eq] at atByte
    cases atByte
  | b =>
    have align := hp.sharedAlignment
    let base := L.sharedBase+98304+32768*((i-1)%3)
    have start : vWord L i j*16=base+2048*j.val := by dsimp [vWord,vLo,base]; omega
    rw [start] at b
    obtain ⟨sp,cta,lo,hi⟩ := Lib.pv_b_foot desc (B := base) (by dsimp [base]; omega) j.isLt b atByte
    refine ⟨⟨sp,by dsimp [base] at lo hi; exact ⟨by omega,by omega⟩⟩,cta,fun _ => ?_⟩
    dsimp [base] at lo hi
    unfold Iface.InSlot
    omega

public theorem owner {Q L m g ctas lo hi} (hp : Pre Q L m) (hg : g<L.threads)
    (grp : L.ctaGroup (g/L.block) .one=some ctas) (first : ctas.head?=some lo)
    (last : ctas.getLast?=some hi) : lo=g/L.block ∧ hi=g/L.block := by
  have hs : ∀ k, (L.clusterPlaces k).shape=⟨1,1,1⟩ := by
    intro k
    rw [hp.clusterPlaces,hp.clusterNctaid]
    rfl
  have cta : g/L.block<L.grid := by
    rw [Launch.threads,hp.block] at hg
    rw [hp.block]
    omega
  have hc : g/L.block<L.nclusters := hp.nclusters ▸ cta
  rw [Launch.ctaGroup_one,Launch.rankOfCta_unit hs hc,Launch.peerCta_unit hs hc cta] at grp
  obtain rfl : ctas=[g/L.block] := by simpa using grp.symm
  simp only [List.head?_cons,List.getLast?_singleton,Option.some.injEq] at first last
  exact ⟨first.symm,last.symm⟩

/-- Each QK or PV issue decodes a single-CTA descriptor and sits among the MMA sites after the
second publication. Its operand bytes lie in the issuer's CTA: shared B operands in the KV
rings and any shared A operand in the query tile. -/
public theorem operands_all {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩) :
    (s.descriptor=Lib.qkDesc ∨ s.descriptor=Lib.pvDesc) ∧ (2462≤pc ∧ pc≤2553) ∧
    ∀ op idx l, s.byteLoc op idx=some l → l.space=.shared ∧ l.cta=g/L.block ∧
      (match op with
        | .a => L.sharedBase+196608≤l.addr ∧ l.addr<L.sharedBase+212992
        | .b => L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+196608) := by
  obtain ⟨_,bad⟩|⟨_,_,_,_,code,fire⟩ := V5.Core.get_source hX he
  · cases bad
  have hit := V5.Domain.OpPcsFast.mem checked_Operands code (Export.OpClass.tcMma_of fire rfl)
  have range : ∀ p ∈ positions_Operands, 2422<p ∧ p<2557 := by decide +kernel
  have narrow : ∀ p ∈ positions_Operands, 2462≤p ∧ p≤2553 := by decide +kernel
  obtain ⟨d, hs, pcEq, -⟩ := Common.RoleView.mma_state_view hp hX hf he (fun _ => nofun)
    (range _ hit).1 (range _ hit).2
  obtain ⟨-, R, t, ins, o, ht, hc, ff⟩ :=
    Common.RoleView.atMma_fired hp hX hs he (fun _ => nofun)
  have hg := V5.Frame.lt_of_get hX he
  change pc=d.site.pc at pcEq
  subst pc
  obtain ⟨site,i,v⟩ := d
  change site.pc ∈ positions_Operands at hit
  suffices core : (s.descriptor=Lib.qkDesc ∨ s.descriptor=Lib.pvDesc) ∧
      ∀ op idx l, s.byteLoc op idx=some l → l.space=.shared ∧ l.cta=g/L.block ∧
        (match op with
          | .a => L.sharedBase+196608≤l.addr ∧ l.addr<L.sharedBase+212992
          | .b => L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+196608) from
    ⟨core.1,narrow _ hit,core.2⟩
  rcases site_form_Operands site hit with ⟨j,rfl⟩|⟨j,rfl⟩
  · obtain ⟨desc,atmem,a,b,ctas,grp,lo,hi⟩ := q_operands hp j ht hc ff
    obtain ⟨own,_⟩ := owner hp hg grp lo hi
    refine ⟨.inl desc,fun _ _ _ hb => ?_⟩
    obtain ⟨⟨sp,tile⟩,cta,_⟩ := q_tile hp j desc atmem a b hb
    exact ⟨sp,cta.trans own,tile⟩
  · obtain ⟨desc,atmem,-,b,ctas,grp,lo,hi⟩ := v_operands hp j ht hc ff
    obtain ⟨own,_⟩ := owner hp hg grp lo hi
    refine ⟨.inr desc,fun _ _ _ hb => ?_⟩
    obtain ⟨⟨sp,tile⟩,cta,_⟩ := v_tile hp j desc atmem b hb
    exact ⟨sp,cta.trans own,tile⟩

/-- Each QK or PV issue decodes a single-CTA descriptor. Shared B operands
read the KV rings, and any shared A operand reads the query tile. -/
public theorem operands {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩) :
    (s.descriptor=Lib.qkDesc ∨ s.descriptor=Lib.pvDesc) ∧
    ∀ op idx l, s.byteLoc op idx=some l → l.space=.shared ∧
      (match op with
        | .a => L.sharedBase+196608≤l.addr ∧ l.addr<L.sharedBase+212992
        | .b => L.sharedBase≤l.addr ∧ l.addr<L.sharedBase+196608) := by
  obtain ⟨desc,_,tile⟩ := operands_all hp hX hf he
  exact ⟨desc,fun op idx l hb => by
    obtain ⟨sp,_,rng⟩ := tile op idx l hb
    exact ⟨sp,rng⟩⟩

/-- **The slot an MMA reads**: the B operand bytes of a QK or PV issue lie in one ring slot
`σ` of the issuer's CTA, whose ready polls exceed its empty commits. A commit of ordinal at most
`T` precedes the issue, and a ready poll of slot `σ` is made at the issue's position `m ≥ T`:
with the commits' distinct ordinals this gives the issue's commits `+ 1 ≤` polls. -/
public theorem read_slot {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (he : X.get (g,k) = some ⟨pc,.tc (.mma dst s acc mask)⟩) :
    g%L.block/32 = 7 ∧ Elected ((X.tr g).take k) (laneOf L g) ∧ ∃ σ : Fin 3,
      (∀ idx l, s.byteLoc .b idx = some l → l.cta=g/L.block ∧ Iface.InSlot L σ.val l.addr) ∧
      ∃ T n, T ≤ n ∧ n < V5.pollRound 2462 ((X.tr g).take k) ∧ n%3 = σ.val ∧
        ∀ j, j<k → ∀ sp, X.get (g,j) = some ⟨2546,.tc (.commit sp)⟩ →
          V5.pollRound 2510 ((X.tr g).take j) ≤ T := by
  obtain ⟨_,bad⟩ | ⟨_,_,_,_,code,fire⟩ := V5.Core.get_source hX he
  · cases bad
  have hit := V5.Domain.OpPcsFast.mem checked_Operands code (Export.OpClass.tcMma_of fire rfl)
  have range : ∀ p ∈ positions_Operands, 2422<p ∧ p<2557 := by decide +kernel
  have hpc : 2422 < pc ∧ pc < 2557 := range _ hit
  have warp : g%L.block/32 = 7 :=
    Common.RoleView.mma_warp_of_range hp hX hf he (fun _ => nofun) hpc.1 hpc.2
  refine ⟨warp,elected_issue hp hX hf he (by
      have all : ∀ p ∈ positions_Operands, p ∈ [2483,2486,2488,2490,2492,2494,2496,2498,
          2530,2533,2535,2537,2539,2541,2543,2545] := by decide +kernel
      exact all _ hit),?_⟩
  obtain ⟨R,d,t,ins,o,ht,loop,pcEq,hc,ff,hq,hp'⟩ :=
    Common.RoleView.mma_event_view hp hX hf warp he
      (fun _ => nofun) (by change 2422 < pc; exact (range _ hit).1)
      (by change pc < 2557; exact (range _ hit).2)
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨site,i,v⟩ := d
  change pc = site.pc at pcEq
  subst pc
  change site.pc ∈ positions_Operands at hit
  have mono {T : Nat} (le : V5.pollRound 2510 ((X.tr g).take k) ≤ T) (j : Nat) (hj : j<k) :
      V5.pollRound 2510 ((X.tr g).take j) ≤ T :=
    (countP_take_mono (V5.okPollAt 2510) (X.tr g) hj.le).trans le
  rcases site_form_Operands site hit with ⟨j,rfl⟩|⟨j,rfl⟩
  · obtain ⟨desc,atmem,a,b,ctas,grp,lo,hi⟩ := q_operands hp j ht hc ff
    obtain ⟨own,_⟩ := owner hp hg grp lo hi
    change V5.pollRound 2462 _ = i+1 at hq
    change V5.pollRound 2510 _ = i-1 at hp'
    refine ⟨⟨i%3,Nat.mod_lt _ (by omega)⟩,fun idx l hb => ?_,i-1,i,by omega,by omega,rfl,
      fun j' hj' _ _ => mono hp'.le j' hj'⟩
    obtain ⟨_,cta,slot⟩ := q_tile hp j desc atmem a b hb
    exact ⟨cta.trans own,slot rfl⟩
  · obtain ⟨desc,atmem,-,b,ctas,grp,lo,hi⟩ := v_operands hp j ht hc ff
    obtain ⟨own,_⟩ := owner hp hg grp lo hi
    change V5.pollRound 2462 _ = min (i+1) (low v) at hq
    change V5.pollRound 2510 _ = i at hp'
    change 0 < i ∧ i ≤ low v ∧ _ at loop
    refine ⟨⟨(i-1)%3,Nat.mod_lt _ (by omega)⟩,fun idx l hb => ?_,i-1,i-1,le_rfl,by omega,rfl,
      fun j' hj' sp get => ?_⟩
    · obtain ⟨_,cta,slot⟩ := v_tile hp j desc atmem b hb
      exact ⟨cta.trans own,slot rfl⟩
    · have := Export.commit_ord_lt hp hX hf words warp get hj' he
        (by
          have all : ∀ j : Fin 8, pvPc j ∈ [2530,2533,2535,2537,2539,2541,2543,2545] := by
            decide +kernel
          exact all j)
      omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Row -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX MbarRow RowCert

private theorem commit_use {Q L m X g k pc l sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hw : g % L.block / 32 = 7) (he : X.get (g,k) = some ⟨pc,.tc (.commit sp)⟩)
    (hm : RowCert.MbarOf ⟨pc,.tc (.commit sp)⟩ l) :
    MmaUse L X g k ⟨pc,.tc (.commit sp)⟩ l := by
  obtain ⟨off,rfl,h⟩ := commit hp hX hf hw he
  obtain ⟨rank,ht⟩ := hm
  unfold TcCommit.target at ht
  split at ht <;> try contradiction
  rename_i hr
  have hz : rank.val = 0 := by have : rank.val < 1 := hr.1; omega
  have hl := (Option.some.inj ht).symm
  simp only [hz,Nat.add_zero] at hl
  subst l
  let sp : TcCommit.Spec := ⟨.one, loc L g off, 1, g / L.block, 1⟩
  have cm : Commit ⟨pc,.tc (.commit sp)⟩ (loc L g off) := ⟨_,rfl,rfl,rfl⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .sCommit rfl rfl cm
  · exact .emptyCommit rfl rfl cm
  · exact .doneCommit rfl rfl cm
  · exact .finalCommit rfl rfl cm

public theorem mbarRow {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : MbarRow.Mma Q L X := by
  intro g k e l _ he hat hm
  obtain ⟨hw,lo,hi⟩ := hat
  obtain ⟨s,hs,hpc,t,ins,u,ht,_,hop,fire⟩ := region_source mma_sites hX he hm lo hi
  rw [← ht] at fire
  have kinds : ∀ a ∈ mmaSites, a.shape = .commit ∨
      ((a.pc = 2462 ∨ a.pc = 2510) ∧
        (a.shape = .wait (.reg 545) ∨ a.shape = .wait (.reg 558))) := by decide
  obtain ⟨pc,kd⟩ := e
  rcases kinds s hs with h | ⟨hsite,h⟩
  · obtain ⟨sp,rfl⟩ := emits_commit (h ▸ hop) fire
    exact commit_use hp hX hf hw he hm
  · have hk : ∃ m q ok acq sc, kd = .wait m q ok acq sc := by
      rcases h with h | h <;> exact emits_wait (h ▸ hop) fire
    obtain ⟨obj,q,ok,acq,sc,rfl⟩ := hk
    obtain rfl : l = obj := hm
    change s.pc = pc at hpc
    obtain ⟨rfl,rfl,hp'⟩ := poll hp hX hf hw (hpc ▸ hsite) (.inl he)
    rcases hp' with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact .readyWait rfl rfl ⟨ok,rfl⟩
    · exact .pWait rfl rfl ⟨ok,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Broadcast -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem fires_shflTmpl {L : Launch} {g : Nat} {t : TState}
    {mode : ShflMode} {d : Nat} {p : Option Nat} {a b c mask : Opnd}
    {pc : Nat} {e : Event} {o : Option TState} {av : Value} {bv cv m : BitVec 64}
    (hm : readBits L g t 32 mask = .ok m) (ha : readValue L g t 32 a = .ok av)
    (hb : readBits L g t 32 b = .ok bv) (hc : readBits L g t 32 c = .ok cv)
    (hfull : m.toNat = 2 ^ 32 - 1) (hblk : L.block % 32 = 0) (hav : av.bytes = 4)
    (hf : Fires pc (shflTmpl L g t mode d p a b c mask) e o) :
    ∃ recv ok, e = ⟨pc, .shfl mode av bv.toNat cv.toNat recv ok⟩ := by
  simp only [shflTmpl, hm, ha, hb, hc, hfull, hblk, hav, and_self, ↓reduceIte, Fires] at hf
  obtain ⟨recv, ok, h, -⟩ := hf
  exact ⟨recv, ok, h⟩

private theorem sent {Q L m X g k pc md a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (warp : g%L.block/32=7)
    (he : X.get (g,k)=some ⟨pc,.shfl md a b c recv ok⟩) (sites : pc=2464 ∨ pc=2512) :
    a=b32 7 := by
  obtain ⟨d, t, ins, o, reg, pos, hc, fire⟩ :=
    Common.RoleView.mma_event_warp_reg hp hX hf warp he (by simp)
      (by change 2422<pc; omega) (by change pc<2557; omega)
  have only (s : Site) : (s.pc=2464 → s=.qkShfl) ∧ (s.pc=2512 → s=.pvShfl) := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain ⟨s,i,v⟩ := d
  change pc=s.pc at pos
  have hb : L.block%32=0 := by rw [hp.block]
  rcases sites with rfl|rfl
  · obtain rfl := (only s).1 pos.symm
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2464))
    rw [warp] at reg
    obtain ⟨_,_,eq⟩ := fires_shflTmpl (mode := .idx) (d := 546) (p := none)
      (a := .reg 464) (b := .imm 0) (c := .imm 31) (mask := .imm (-1))
      (g := g) (t := t) (av := b32 7) rfl
      (by simp [readValue,readReg,reg,pure,Except.pure]) rfl rfl rfl hb rfl fire
    exact (Kind.shfl.inj (congrArg Event.kind eq)).2.1
  · obtain rfl := (only s).2 pos.symm
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2512))
    rw [warp] at reg
    obtain ⟨_,_,eq⟩ := fires_shflTmpl (mode := .idx) (d := 563) (p := none)
      (a := .reg 464) (b := .imm 0) (c := .imm 31) (mask := .imm (-1))
      (g := g) (t := t) (av := b32 7) rfl
      (by simp [readValue,readReg,reg,pure,Except.pure]) rfl rfl rfl hb rfl fire
    exact (Kind.shfl.inj (congrArg Event.kind eq)).2.1

private theorem ordinal {Q L m X g k pc md a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (_warp : g%L.block/32=7)
    (he : X.get (g,k)=some ⟨pc,.shfl md a b c recv ok⟩) (site : pc=2464 ∨ pc=2512) :
    let ord := ((X.tr g).take k).countP Execution.isShfl
    0<ord ∧ ord<1+2*Lib.blocksOf Q L (g/L.block) := by
  obtain ⟨⟨s, i, v⟩, -, pcEq, -, loop, ref, q, p, bal⟩ :=
    Common.RoleView.mma_state_view hp hX hf he (by simp)
      (by change 2422 < pc; omega) (by change pc < 2557; omega)
  have only (s : Site) : (s.pc=2464 → s=.qkShfl) ∧ (s.pc=2512 → s=.pvShfl) := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  change pc = s.pc at pcEq
  rcases site with rfl|rfl
  · obtain rfl := (only _).1 pcEq.symm
    change i<low v ∧ _ at loop
    change V5.pollRound 2462 _=i+1 at q
    change V5.pollRound 2510 _=i-1 at p
    have lim : low v=Lib.blocksOf Q L (g/L.block) := ref_count ref rfl
    change ((X.tr g).take k).countP Execution.isShfl + 1 = _ at bal
    dsimp only; omega
  · obtain rfl := (only _).2 pcEq.symm
    change 0 < i ∧ i ≤ low v ∧ _ at loop
    change V5.pollRound 2462 _=min (i+1) (low v) at q
    change V5.pollRound 2510 _=i at p
    have lim : low v=Lib.blocksOf Q L (g/L.block) := ref_count ref rfl
    change ((X.tr g).take k).countP Execution.isShfl + 1 = _ at bal
    dsimp only; omega

public theorem broadcast_seven {Q L m X g k pc md a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (warp : g%L.block/32=7) (he : X.get (g,k)=some ⟨pc,.shfl md a b c recv ok⟩)
    (site : pc=2464 ∨ pc=2512) : recv=b32 7 := by
  let n := ((X.tr g).take k).countP Execution.isShfl
  have ⟨pos,lt⟩ := ordinal hp hX hf warp he site
  have hb : L.block%32=0 := by rw [hp.block]
  have src := Step.shflSource_lt md (show laneOf L g<32 from Nat.mod_lt _ (by decide)) b c
  obtain ⟨_,hw,cta,_,_⟩ := Proof.Export.V5Facts.lane_facts hb (lt_of_get hX he) warp src
  obtain ⟨_,hit|ex⟩ := hX.shfl _ _ n _ _ _ _ _ _ _ he ⟨⟨_,_,_,_,_,_,_,he⟩,rfl⟩
  · obtain ⟨j,p,b',c',r',o',rank,get⟩ := hit
    have pos' := rank.2
    apply sent hp hX hf hw get
    exact Common.RoleView.mma_shfl_region hp hX hf hw get (pos' ▸ pos)
  · obtain ⟨j,p,get,late⟩ := ex
    have total := exited_shuffles hp hX hf words (NoUbLane.of_exit hX get) hw get
    rw [cta] at total
    dsimp [n] at late
    omega

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end

/-! ## Mma.Export.Columns -/

section

/-! # The Tensor Memory columns of an MMA issue

Every MMA of the kernel names its destination and its Tensor Memory A operand by the recorded
allocation word, which is zero (the recorded base word): a QK issue writes the score buffer of its
parity (`128 (b % 2)`), a PV issue writes the accumulator at column 256 and reads the P columns
`128 ((b - 1) % 2) + 8 j` of its parity; the lane masks are zero. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.Proof

private def positions_Columns := (List.finRange 8).map qkPc ++ (List.finRange 8).map pvPc

private theorem qk_eq (j : Fin 8) : qkPc j = Lib.qkIssue j := by
  fin_cases j <;> rfl

private theorem pv_eq (j : Fin 8) : pvPc j = Lib.pvIssue j := by
  fin_cases j <;> rfl

private theorem checked_Columns :
    V5.Domain.OpPcsFast kernel.code (Export.OpClass.isClass .tcMma) positions_Columns=true := by
  decide +kernel

private theorem site_form_Columns (s : Site) (hit : s.pc ∈ positions_Columns) :
    (∃ j,s=.qk j) ∨ ∃ j,s=.pv j := by
  cases s <;> first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩ | exact absurd hit (by decide +kernel)

private theorem core_Columns {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩) :
    (mask=[0,0,0,0] ∧ s.lowCta=g/L.block ∧ s.highCta=g/L.block ∧
      ∃ b, (∃ j : Fin 8, pc=Lib.qkIssue j ∧ dst=128*(b%2) ∧ s.aTmem=none ∧
        s.descriptor=Lib.qkDesc) ∨
      ∃ j : Fin 8, pc=Lib.pvIssue j ∧ dst=256 ∧ s.aTmem=some (128*((b-1)%2)+8*j.val) ∧
        s.descriptor=Lib.pvDesc) ∧ TcMma.IssueShape L (g,k) dst s mask := by
  obtain ⟨_,bad⟩|⟨_,_,_,_,code,fire⟩ := V5.Core.get_source hX he
  · cases bad
  have hit := V5.Domain.OpPcsFast.mem checked_Columns code (Export.OpClass.tcMma_of fire rfl)
  have range : ∀ p ∈ positions_Columns, 2422<p ∧ p<2557 := by decide +kernel
  obtain ⟨d, hs, pcEq, -⟩ := Common.RoleView.mma_state_view hp hX hf he (fun _ => nofun)
    (range _ hit).1 (range _ hit).2
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, R, t, ins, o, ht, hz, hc, ff⟩ :=
    Common.RoleView.atMma_fired_zero hp hX base hs he (fun _ => nofun)
  change pc=d.site.pc at pcEq
  subst pc
  obtain ⟨site,i,v⟩ := d
  change site.pc ∈ positions_Columns at hit
  rcases site_form_Columns site hit with ⟨j,rfl⟩|⟨j,rfl⟩
  · obtain ⟨dstEq,ms,-⟩ := q_dst hz j ht hc ff
    obtain ⟨desc,atmem,sa,sb,ctas,grp,lo,hi⟩ := q_operands hp j ht hc ff
    obtain ⟨own,own'⟩ := owner hp hg grp lo hi
    have room := hp.sharedRange
    change L.sharedBase+213340≤2^18 at room
    have jq := j.isLt
    have qa : qWord L j * 16 < 2^18 := by dsimp [qWord,qLo]; omega
    have kb : kWord L i j * 16 < 2^18 := by dsimp [kWord,kLo]; omega
    have par : dst=0 ∨ dst=128 := by
      rw [dstEq]
      rcases Nat.mod_two_eq_zero_or_one i with h|h <;> simp [h]
    refine ⟨⟨ms,own,own',i,.inl ⟨j,qk_eq j,dstEq,atmem,desc⟩⟩,?_⟩
    refine Lib.qk_issueShape hg (by omega) (by omega) (by omega) (by omega) par ms desc atmem
      ?_ sa sb
    exact ⟨ctas,by simpa [desc,Lib.qkDesc] using grp,lo,hi⟩
  · obtain ⟨dstEq,aEq,ms,-⟩ := v_dst hz j ht hc ff
    obtain ⟨desc,-,same,sb,ctas,grp,lo,hi⟩ := v_operands hp j ht hc ff
    obtain ⟨own,own'⟩ := owner hp hg grp lo hi
    have room := hp.sharedRange
    change L.sharedBase+213340≤2^18 at room
    have jq := j.isLt
    have vb : vWord L i j * 16 < 2^18 := by dsimp [vWord,vLo]; omega
    have lt : 128*((i-1)%2)+8*j.val < 256 := by
      have := Nat.mod_lt (i-1) (show 0<2 by decide)
      omega
    refine ⟨⟨ms,own,own',i,.inr ⟨j,pv_eq j,dstEq,aEq,desc⟩⟩,?_⟩
    refine Lib.pv_issueShape hg (by omega) (by omega) dstEq ms desc aEq lt same ?_ sb
    exact ⟨ctas,by simpa [desc,Lib.pvDesc] using grp,lo,hi⟩

public theorem columns {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩) :
    mask=[0,0,0,0] ∧ s.lowCta=g/L.block ∧ s.highCta=g/L.block ∧
      ∃ b, (∃ j : Fin 8, pc=Lib.qkIssue j ∧ dst=128*(b%2) ∧ s.aTmem=none ∧
        s.descriptor=Lib.qkDesc) ∨
      ∃ j : Fin 8, pc=Lib.pvIssue j ∧ dst=256 ∧ s.aTmem=some (128*((b-1)%2)+8*j.val) ∧
        s.descriptor=Lib.pvDesc :=
  (core_Columns hp hX hf base he).1

/-- **Every MMA issue passes `TcMma.IssueShape`.** -/
public theorem issue_shape {Q L m X g k pc dst s acc mask} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (he : X.get (g,k)=some ⟨pc,.tc (.mma dst s acc mask)⟩) :
    TcMma.IssueShape L (g,k) dst s mask :=
  (core_Columns hp hX hf base he).2

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

end
