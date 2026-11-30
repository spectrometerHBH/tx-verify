-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.Consumer
public import Kernels.Fp16Gemm8192.Proof.Ref.ClcExitV5
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
public import Kernels.Fp16Gemm8192.Proof.Support.Cluster
public import Lemmas.V5.Cert.SymExec
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Lemmas.V5.Arith
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.Cert.UnrollCheck
import Lemmas.V5.SiteStep
import Tactics.PccClose
public section
/-! # Pure-PCC v5.3 consumer entry, CLC loop, and accumulator wait (`Ref/ConsumerV5Entry.lean`) -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.Consumer
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Arith Cert.Paths4 Cert.Shard4 Cert.Regs
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
  {e : Event} {ins : Instr}
set_option hygiene false -- local abbreviations below refer to binders (`d`, `L`, `hb`, ...)
local notation "XA " op:max => execLocalA Prod L g t op = execLocal L g t op
local notation "TS'" => (⟨pc', toRegsOver m t.regs, cf', sub', acc', fault'⟩ : TState)
local notation "HC" => kernel.code[Ref.refPcs.consPc d.site]? = some ins
local notation "HF" => Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)
local notation "CS" => ConsStep L g d e u
local notation "CA" => checkCodeTable_append
local notation "W4" => tidOf L g / 32 / 4
local notation "LD" => tidOf L g / 32 % 4 ||| tidOf L g % 32
local notation "SB" => L.sharedBase
local notation "RTG" => Relation.ReflTransGen (Tau kernel Prod L g)
local notation "notBase " r:max => r != 47 && r != 48 && r != 894
local notation "notLoop " r:max => r != 887 && r != 888 && r != 889 && r != 890 && r != 892 &&
  r != 891 && r != 143
theorem execLocalA_prod_nonFloat {op} (h : Assumption.FloatForm.ofOp op = none) : XA op :=
  ClcExitV5.local_core h
theorem execLocalA_prod_int {a} : XA (.int a) := ClcExitV5.local_core rfl
theorem execLocalA_prod_move {m} : XA (.move m) := ClcExitV5.local_core rfl
theorem execLocalA_prod_bra {tgt uni} : XA (.bra tgt uni) := ClcExitV5.local_core rfl
theorem execLocalA_prod_addr {c} : XA (.addr c) := ClcExitV5.local_core rfl
theorem state_toRegsOver {pc : Nat} (hpc : t.pc = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt :
    t.fault = none) : t = ⟨pc, toRegsOver [] t.regs, t.cf, 0, [], none⟩ := by
  cases t; subst hpc hsub hacc hflt; rfl
theorem inv_same {d' : D} (h : Inv d) (hm : d'.m = d.m := by rfl) (hn : d'.n = d.n := by rfl) (hm' :
    d'.m' = d.m' := by rfl) (hn' : d'.n' = d.n' := by rfl) (hcp : d'.cp = d.cp := by rfl) (hap :
    d'.ap = d.ap := by rfl) (hx : d'.x = d.x := by rfl) : Inv d' :=
  ⟨hm ▸ h.m, hn ▸ h.n, hm' ▸ h.m', hn' ▸ h.n', hcp ▸ h.cp, hap ▸ h.ap, hx ▸ h.x⟩
@[expose] def ConsStep [CodeParams] (L : Launch) (g : Nat) (d : D) (e : Event) (u : TState) :
    Prop := (Consumer.next L g d e = some none ∨ ∃ d' t', Consumer.next L g d e = some (some d') ∧
    RTG u t' ∧ AtD L g d' t' ∧ Inv d') ∨ (Consumer.next L g d e = none ∧ UbEnd kernel Prod L g u)
theorem cons_land [CodeParams] {d' t' p} (hn : Consumer.next L g d e = some (some d')) (hc :
    checkCodeTable kernel p) (hx : execPath Prod L g p u = some t') (ha : AtD L g d' t') (hi : Inv
    d') : ConsStep L g d e u := .inl (.inr ⟨d', t', hn, run_rtg (runPath_generic hc hx), ha, hi⟩)
theorem cons_land_ex [CodeParams] {d' p} (hn : Consumer.next L g d e = some (some d')) (hc :
    checkCodeTable kernel p) (hx : ∃ t', execPath Prod L g p u = some t' ∧ AtD L g d' t') (hi : Inv
    d') : ConsStep L g d e u := hx.elim fun _ h => cons_land hn hc h.1 h.2 hi
theorem checkCodeTable_take {p : List (Nat × Instr)} (h : checkCodeTable kernel p) (n : Nat) :
    checkCodeTable kernel (p.take n) := by
  unfold checkCodeTable at h ⊢; rw [List.map_take, List.map_take, h]
theorem checkCodeTable_drop {p : List (Nat × Instr)} (h : checkCodeTable kernel p) (n : Nat) :
    checkCodeTable kernel (p.drop n) := by
  unfold checkCodeTable at h ⊢; rw [List.map_drop, List.map_drop, h]
local notation "T32" => truncBits 32
local notation "N64" => BitVec.ofNat 64
local notation "I64" => BitVec.ofInt 64
local macro "prod_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| pcc_run
  [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra, execLocalA_prod_addr, $ts,*])
local macro "fdec" : tactic => `(tactic| (simp only [List.map_cons, List.map_nil]; decide))
local macro "rto" : tactic => `(tactic| simp only [PTX.V5.Tactics.reduceToRegsOver])
local macro "rtob" : tactic => `(tactic| simp only [PTX.V5.Tactics.reduceToRegsOver, b32])
local macro "land" d':term "," hn:term "," hc:term "," hi:term : tactic => `(tactic|
  (refine cons_land_ex (d' := $d') $hn $hc ?_ $hi; apply Exists.intro; refine ⟨?_, ?_⟩))
private theorem regAt_shard {pc : Nat} {f : Instr → Nat} {r : Nat}
    (h : (shardInstr shardCode basePc pc).map f = some r) : regAt pc f = r := by
  unfold regAt; cases hi : shardInstr shardCode basePc pc with
  | none => simp [hi] at h | some ins => rw [shard_code shardCode_ok hi]; simpa [hi] using h
local macro "rw_r" r:term "," n:term loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| rw [show $r = $n from regAt_shard (by decide +kernel)] $[$loc]?)
local macro "rgx" r:term "," n:term "," h:term : term => `(by rw_r $r, $n; rto; exact $h)
local macro "sbl" k:term : term => `(by rtob; exact sb_add_k $k (by omega))
local macro "sbk" r:term "," n:term "," k:term : term => `(by rw_r $r, $n; exact sbl $k)
local macro "cpin" c:term : tactic => `(tactic| obtain rfl := Option.some.inj (hc.symm.trans $c))
local macro "sr" : tactic => `(tactic| (have hbr := hpre.sharedRange; unfold sharedBytes at hbr))
local macro "dcases" : tactic => `(tactic|
  (rcases d with ⟨_, m, n, m', n', cp, ap, resp, x, acc, base⟩; simp only at *; subst hs))
local macro "atd" x:term:max "," r:term,* : term => `(⟨rfl, rfl, rfl, rfl, baseRegs_frame hb
  (by fdec), setupRegs_frame hs (by fdec), loopRegs_frame hl (by fdec) rfl rfl rfl rfl rfl rfl rfl
  $x, $r,*⟩)
local macro "atdp" r:term,* : term => `(⟨rfl, rfl, rfl, rfl, baseRegs_frame hb (by fdec),
  setupRegs_frame hs (by fdec), loopRegs_preBar_frame hl (by fdec) rfl rfl rfl rfl rfl, $r,*⟩)
local macro "nfr" "[" s:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp; refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [$s,*] at hr))
local macro "gskip" : tactic =>
  `(tactic| apply execPath_step rfl (execInstr_guarded_skip rfl (by rto; congr 2)))
local macro "gtake" : tactic => `(tactic| exact execPath_step rfl (execInstr_guarded_take rfl
  (by rto; congr 2) rfl (by rw [execLocalA_prod_bra, execLocal_bra]; rfl)) (by prod_run [hlead]))
private theorem rTcAddr_eq (j : Fin 16) : rTcAddr j = 159 + 17 * j.val :=
  regAt_shard (by revert j; decide +kernel)
private theorem rStoreAddr_eq (b : Fin 2) (i : Fin 4) :
    rStoreAddr b i = 573 + 28 * b.val + 5 * i.val := regAt_shard (by revert b i; decide +kernel)
theorem regs_frame_keys {m : List (Nat × Value)} {base : Nat → Option Value} {r : Nat} (h : (m.map
    Prod.fst).all (fun k => k != r) = true) : toRegsOver m base r = base r := toRegsOver_of_fresh
    (List.all_eq_true.mpr fun k hk => bne_iff_ne.mpr (bne_iff_ne.mp (List.all_eq_true.mp h k
    hk)).symm)
@[expose] def notSetupReg (r : Nat) : Bool := r != 53 && r != 145 && r != 435 && r != 157 && r !=
  431 && r != 54 && r != 596 && r != 624 && !(159 ≤ r && r ≤ 414 && (r - 159) % 17 == 0) && !(573 ≤
  r && r ≤ 588 && (r - 573) % 5 == 0) && !(601 ≤ r && r ≤ 616 && (r - 601) % 5 == 0)
private theorem over_eq_of_pred {m : List (Nat × Value)} {base : Nat → Option Value} {p : Nat →
    Bool} (hd : (m.map Prod.fst).all p = true) {r : Nat} (hr : p r = false) : toRegsOver m base r =
    base r :=
  regs_frame_keys (List.all_eq_true.mpr fun k hk => bne_iff_ne.mpr fun heq => by
    rw [heq] at hk; exact absurd (List.all_eq_true.mp hd r hk) (by rw [hr]; decide))
private theorem reg_of_eq {t' : TState} {p : Nat → Bool} {r : Nat} (n : Nat) {v : Value}
    (hf : ∀ r, p r = false → t'.regs r = t.regs r) (h : t.regs r = some v) (he : r = n)
    (hp : p n = false) : t'.regs r = some v := by subst he; exact (hf _ hp).trans h
local macro "rq" n:num "," hf:term "," h:term : tactic =>
  `(tactic| exact reg_of_eq $n $hf $h (regAt_shard (by decide +kernel)) (by decide))
theorem baseRegs_of_eq {t' : TState} (h : BaseRegs L g t) (hf : ∀ r, (notBase r) = false → t'.regs r
    = t.regs r) : BaseRegs L g t' :=
  ⟨by rq 47, hf, h.1, by rq 48, hf, h.2.1, by rq 894, hf, h.2.2⟩
theorem setupRegs_of_eq {t' : TState} (h : SetupRegs L g t)
    (hf : ∀ r, notSetupReg r = false → t'.regs r = t.regs r) : SetupRegs L g t' :=
  ⟨by rq 53, hf, h.1, by rq 145, hf, h.2.1, by rq 435, hf, h.2.2.1, by rq 157, hf, h.2.2.2.1,
   by rq 431, hf, h.2.2.2.2.1, by rq 54, hf, h.2.2.2.2.2.1, by rq 596, hf, h.2.2.2.2.2.2.1,
   by rq 624, hf, h.2.2.2.2.2.2.2.1, fun j => reg_of_eq _ hf (h.2.2.2.2.2.2.2.2.1 j) (rTcAddr_eq j)
     (by revert j; decide +kernel), fun b i => reg_of_eq _ hf (h.2.2.2.2.2.2.2.2.2 b i)
     (rStoreAddr_eq b i) (by revert b i; decide +kernel)⟩
theorem loopRegs_of_eq {d' : D} {t' : TState} (h : LoopRegs d t) (hf : ∀ r, (notLoop r) = false →
    t'.regs r = t.regs r) (hm : d'.m = d.m) (hn : d'.n = d.n) (hcp : d'.cp = d.cp) (hap : d'.ap =
    d.ap) (hm' : d'.m' = d.m') (hn' : d'.n' = d.n') (hx : d'.x = d.x) (hab : d'.afterBar = true →
    d.afterBar = true) : LoopRegs d' t' :=
  ⟨by rw [hm]; rq 887, hf, h.1, by rw [hn]; rq 888, hf, h.2.1, by rw [hcp]; rq 889, hf, h.2.2.1,
   by rw [hap]; rq 890, hf, h.2.2.2.1, fun hab' => let ⟨ha, hb, hc⟩ := h.2.2.2.2 (hab hab')
     ⟨by rw [hm']; rq 892, hf, ha, by rw [hn']; rq 891, hf, hb, by rw [hx]; rq 143, hf, hc⟩⟩
theorem loopRegs_preBar_frame {d' : D} {m pc' cf' sub' acc' fault'} (h : LoopRegs d t) (hd : (m.map
    Prod.fst).all (fun r => r != 887 && r != 888 && r != 889 && r != 890) = true) (hm : d'.m = d.m)
    (hn : d'.n = d.n) (hcp : d'.cp = d.cp) (hap : d'.ap = d.ap) (hab : d'.afterBar = false) :
    LoopRegs d' TS' :=
  have hf := fun r hr => over_eq_of_pred hd (base := t.regs) (r := r) hr
  ⟨by rw [hm]; rq 887, hf, h.1, by rw [hn]; rq 888, hf, h.2.1, by rw [hcp]; rq 889, hf, h.2.2.1,
   by rw [hap]; rq 890, hf, h.2.2.2.1, fun h => by simp [hab] at h⟩
theorem baseRegs_frame {m pc' cf' sub' acc' fault'} (h : BaseRegs L g t) (hd : (m.map Prod.fst).all
    (fun r => notBase r) = true) : BaseRegs L g TS' := baseRegs_of_eq h fun _ hr => over_eq_of_pred
    hd hr
theorem setupRegs_frame {m pc' cf' sub' acc' fault'} (h : SetupRegs L g t) (hd : (m.map
    Prod.fst).all notSetupReg = true) : SetupRegs L g TS' := setupRegs_of_eq h fun _ hr =>
    over_eq_of_pred hd hr
theorem loopRegs_frame {d' : D} {m pc' cf' sub' acc' fault'} (h : LoopRegs d t) (hd : (m.map
    Prod.fst).all (fun r => notLoop r) = true) (hm : d'.m = d.m) (hn : d'.n = d.n) (hcp : d'.cp =
    d.cp) (hap : d'.ap = d.ap) (hm' : d'.m' = d.m') (hn' : d'.n' = d.n') (hx : d'.x = d.x) (hab :
    d'.afterBar = true → d.afterBar = true) : LoopRegs d' TS' := loopRegs_of_eq h (fun _ hr =>
    over_eq_of_pred hd hr) hm hn hcp hap hm' hn' hx hab
theorem baseRegs_setReg {r v} (h : BaseRegs L g t) (hr : (notBase r) = true) : BaseRegs L g (setReg
    t r v) :=
  baseRegs_of_eq h fun _ hk => setReg_ne fun heq => by rw [heq] at hk; simp [hr] at hk
theorem setupRegs_setReg {r v} (h : SetupRegs L g t) (hr : notSetupReg r = true) : SetupRegs L g
    (setReg t r v) :=
  setupRegs_of_eq h fun _ hk => setReg_ne fun heq => by rw [heq] at hk; simp [hr] at hk
theorem loopRegs_setReg {r v} (h : LoopRegs d t) (hr : (notLoop r) = true) :
    LoopRegs d (setReg t r v) := loopRegs_of_eq h (fun _ hk => setReg_ne fun heq => by
      rw [heq] at hk; simp [hr] at hk) rfl rfl rfl rfl rfl rfl rfl id
theorem baseRegs_next (h : BaseRegs L g t) : BaseRegs L g (PTX.next t) := h
theorem setupRegs_next (h : SetupRegs L g t) : SetupRegs L g (PTX.next t) := h
theorem loopRegs_next (h : LoopRegs d t) : LoopRegs d (PTX.next t) := h
theorem claimM_lt (x : Nat) : Loader.claimM x < 16 := by unfold Loader.claimM; split_ifs <;> omega
theorem claimN_lt (x : Nat) : Loader.claimN x < 32 := by unfold Loader.claimN; split_ifs <;> omega
theorem stage_lt (tid : Nat) (htid : tid < 256) (i : Nat) (hi : i < 4) : stage tid i < 16384 := by
  revert tid htid i hi; decide +kernel
private abbrev t32n (n : Nat) := T32 (N64 n)
private abbrev t32i (k : Int) := T32 (I64 k)
private abbrev shl32 (x : BitVec 64) (k : Int) :=
  if 32 ≤ (t32i k).toNat then 0 else T32 (T32 x <<< (t32i k).toNat)
private abbrev shr32 (x : BitVec 64) (k : Int) :=
  if 32 ≤ (t32i k).toNat then 0 else T32 x >>> (t32i k).toNat
private theorem bv_add32 {a b : Nat} (h : a + b < 2 ^ 32) :
    T32 (T32 (N64 a) + T32 (N64 b)) = N64 (a + b) := by
  rw [trunc32_ofNat_lt (by omega), trunc32_ofNat_lt (by omega), add_b32_lt h]
private theorem bv_add32_k {a : Nat} (k : Nat) (h : a + k < 2 ^ 32) : T32 (T32 (N64 a) +
    T32 (I64 (k : Int))) = N64 (a + k) := by rw [BitVec.ofInt_natCast]; exact bv_add32 h
private theorem sb_add_k {a : Nat} (k : Nat) (h : a + k < 2 ^ 32) : some (Value.bits 32 (T32 (T32
    (N64 a) + T32 (I64 (k : Int))))) = some (b32 (a + k)) := congrArg some (congrArg (Value.bits 32)
    (bv_add32_k k h))
private theorem bv_claim (c : Nat) (hc : c < 1024) : (T32 (T32 (shr32 (N64 c) 6) &&& t32i 33554424)
    ||| T32 (T32 (shr32 (N64 c) 1) &&& t32i 7) = N64 (Loader.claimM c)) ∧ (T32 (T32 (shr32 (N64 c)
    6) &&& t32i 8) ||| T32 (T32 (shr32 (N64 c) 1) &&& t32i 7) = N64 (Loader.claimM c)) ∧ (T32 (shr32
    (N64 c) 4) &&& t32i 31 = N64 (Loader.claimN c)) := by revert c hc; decide +kernel
private theorem bv_tid_setup (tid : Nat) (htid : tid < 256) : let w := tid / 32; let lead := (w % 4)
    ||| (tid % 32); (T32 (t32n w &&& t32i 3) ||| T32 (t32n tid &&& t32i 31) = N64 lead) ∧ (decide
    ((t32n lead).toNat ≠ (t32i 0).toNat) = decide (lead ≠ 0)) ∧ ((if (t32i 2).toNat ≥ 32 then 0 else
    t32n w >>> (t32i 2).toNat) = N64 (w / 4)) ∧ (shl32 (N64 (w / 4)) 3 = N64 (8 * (w / 4))) ∧ (T32
    (shl32 (N64 w) 5) &&& t32i 128 = N64 (128 * (w / 4))) ∧ (T32 (shl32 (N64 w) 6) &&& t32i 256 =
    N64 (256 * (w / 4))) ∧ (T32 (shl32 (N64 w) 12) &&& t32i 16384 = N64 (16384 * (w / 4))) := by
  revert tid htid; decide +kernel
private theorem bv_tc_or (k : Nat) (hk : k < 2) (n : Nat) (hn : n < 256) :
    t32n (256 * k) ||| t32i n = N64 (256 * k + n) := by revert k hk n hn; decide +kernel
private theorem bv_stage_parts (tid : Nat) (htid : tid < 256) : let w := tid / 32; let hi := 1024 *
    (w % 4) + 64 * (tid % 32 / 2) + 8192 * (w / 4); let d0 := 32 * (tid % 2); let e0 := 8 * (tid / 2
    % 4); (T32 (shl32 (N64 w) 11) &&& t32i 8192 = N64 (8192 * (w / 4))) ∧ (T32 (shl32 (N64 w) 10)
    &&& t32i 3072 = N64 (1024 * (w % 4))) ∧ (T32 (shl32 (N64 tid) 5) &&& t32i 960 = N64 (64 * (tid %
    32 / 2))) ∧ (T32 (shl32 (N64 tid) 5) &&& t32i 32 = N64 d0) ∧ (T32 (shl32 (N64 tid) 2) &&& t32i
    24 = N64 e0) ∧ (T32 (t32n (1024 * (w % 4)) ||| t32n (64 * (tid % 32 / 2))) ||| t32n (8192 * (w /
    4)) = N64 hi) ∧ (shl32 (t32n hi ||| T32 (t32n d0 ||| t32n e0)) 1 = N64 (2 * stage tid 0)) ∧
    (shl32 (t32n hi ||| T32 (T32 (t32n d0 ||| t32i 8) ^^^ t32n e0)) 1 = N64 (2 * stage tid 1)) ∧
    (shl32 (t32n hi ||| T32 (T32 (t32n d0 ||| t32i 16) ^^^ t32n e0)) 1 = N64 (2 * stage tid 2)) ∧
    (shl32 (t32n hi ||| T32 (T32 (t32n d0 ||| t32i 24) ^^^ t32n e0)) 1 = N64 (2 * stage tid
    3)) := by
  revert tid htid; decide +kernel
private theorem next_set {pc r : Nat} {v : Value} (hat : AtD L g d t) (hp : Ref.refPcs.consPc d.site
    + 1 = pc) (hs : d.site.sub = 0) : PTX.next (setReg t r v) = ⟨pc, toRegsOver [(r, v)] t.regs,
    t.cf, 0, [], none⟩ ∧ PTX.next t = ⟨pc, toRegsOver [] t.regs, t.cf, 0, [], none⟩ := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hat; cases t; subst hp; simp only at h1 h2 h3 h4; rw [hs] at h2
  subst h1 h2 h3 h4; refine ⟨?_, rfl⟩; simp only [PTX.next, setReg]; congr; funext k
  by_cases hk : k = r <;> simp [hk]
private theorem wait_at {pc ra rp dst a q : Nat} {sc : MbarScope} (hpre : Pre P L mem0) (ha : t.regs
    ra = some (b32 (SB + a))) (hq : t.regs rp = some (b32 q)) (hq2 : q < 2) (h8 : a % 8 = 0) (hlt :
    a < 2 ^ 16) (hc : kernel.code[pc]? = some ins) (hcode : kernel.code[pc]? = some ⟨none, .mbarWait
    dst ra 0 (.reg rp) true sc⟩) : ∃ sc', eventTmpl Prod L g t ins.op = .wait ⟨.shared, g / L.block,
    SB + a⟩ q (fun ok => PTX.next (setReg t dst (.pred ok))) true sc' := by
  sr; have hal := hpre.sharedAlignment; have h := tmpl_mbar_wait_at (A := Prod) hc hcode
    (mbarLoc_b32 ha (by omega) (by omega)) (readBits_b32 (L := L) (g := g) hq (by omega))
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.mod_eq_of_lt hq2] at h
theorem tmpl_setMaxReg (hc : kernel.code[Ref.refPcs.consPc .setMaxReg]? = some ins) : eventTmpl Prod
    L g t ins.op = .setMaxReg true 224 (PTX.next t) := by cpin code_setMaxReg_1; rfl
theorem tmpl_clcWait (hpre : Pre P L mem0) (hs : d.site = .clcWait) (hi : Inv d) (hat : AtD L g d t)
    (hc : HC) : ∃ k sc, eventTmpl Prod L g t ins.op = .wait (clcResp L g) d.cp k true sc := by
  cases d; dsimp only at hs hat hc ⊢; subst hs; obtain ⟨-, -, -, -, -, -, hl, ha, -⟩ := hat
  rw_r rClcWaitAddr, 140 at ha; have hq := hl.2.2.1; rw_r rCp, 889 at hq
  obtain ⟨sc, h⟩ := wait_at hpre ha hq hi.cp (by decide) (by decide) hc code_mbarWait_21
  exact ⟨_, sc, clcResp_loc L g ▸ h⟩
theorem tmpl_clcLoad (hpre : Pre P L mem0) (hs : d.site = .clcLoad) (hat : AtD L g d t) (hc : HC) :
    ∃ k, eventTmpl Prod L g t ins.op =
    .read { loc := ⟨.shared, g / L.block, SB + 144⟩, size := 16, acquire := true } k := by
  cases d; dsimp only at hs hat hc ⊢; subst hs; obtain ⟨-, h2, -, -, -, -, -, ha, -⟩ := hat
  rw_r rClcLoadAddr, 142 at ha; exact ⟨_, ClcExitV5.load_template hpre ha h2 hc code_load_3
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl⟩
theorem tmpl_clcStatus {r : ClcResponse} (hs : d.site = .clcStatus) (hr : d.resp = .clc r) (hat :
    AtD L g d t) (hc : HC) : ∃ t', eventTmpl Prod L g t ins.op = .clcQuery .isCanceled r t' := by
  cases d; dsimp only at hs hr hat hc ⊢; subst hs hr; cpin code_clc_7; have v := hat.2.2.2.2.2.2.2.1
  rw_r rClcResp, 969 at v; exact ⟨_, by simp [eventTmpl, clcTmpl, instr_clc_7, readValue, readReg,
    v, clcQueryValue, ofExec, bind, Except.bind, pure, Except.pure]; rfl⟩
theorem tmpl_clcFirst {r : ClcResponse} {c : BitVec 32 × BitVec 32 × BitVec 32} (hs : d.site =
    .clcFirst) (hr : d.resp = .clc r) (hcf : r.firstCta = some c) (hat : AtD L g d t) (hc : HC) : ∃
    t', eventTmpl Prod L g t ins.op = .clcQuery (.first .x) r t' := by
  cases d; dsimp only at hs hr hat hc ⊢; subst hs hr; cpin code_clc_8; have v := hat.2.2.2.2.2.2.2.1
  rw_r rClcResp, 969 at v; exact ⟨_, by simp [eventTmpl, clcTmpl, instr_clc_8, readValue, readReg,
    v, clcQueryValue, hcf, ofExec, bind, Except.bind, pure, Except.pure]; rfl⟩
theorem tmpl_clcFence (hc : kernel.code[Ref.refPcs.consPc .clcFence]? = some ins) : eventTmpl Prod L
    g t ins.op = .fenceProxy (.async (some (.shared .cta))) none (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans code_fence_5); rfl
theorem tmpl_clcBar (hpre : Pre P L mem0) (hs : d.site = .clcBar) (htid : tidOf L g < 256) (hat :
    AtD L g d t) (hc : HC) : eventTmpl Prod L g t ins.op = .bar (W4 + 1) (PTX.next t) (some
    128) := by
  cases d; dsimp only at hs hat hc ⊢; subst hs; have hid := hat.2.2.2.2.2.1.2.1
  rw_r rClcBarId, 145 at hid; simpa [hpre.block, toNat_ofNat_of_lt (show W4 + 1 < 2 ^ 64 by omega),
    toNat_ofNat_of_lt (show (128 : Nat) < 2 ^ 64 by decide)] using tmpl_bar_sync_n (A := Prod) hc
    code_bar_3 (readBits_b32 (L := L) (g := g) hid (by omega)) (by pcc_norm; omega)
    (readBits_imm (n := 128) (by decide)) (by decide)
theorem tmpl_ack (hpre : Pre P L mem0) (hg : g < L.threads) (hs : d.site = .ack) (hat : AtD L g d t)
    (hc : HC) : ∃ sc, eventTmpl Prod L g t ins.op = .arrive (clcAck L g) 0 (PTX.next t) 1 true
    sc := by
  cases d; dsimp only at hs hat hc ⊢; subst hs; have hcta := cta_lt hpre hg
  sr; have hal := hpre.sharedAlignment
  have hpeer : 2 * (g / L.block / 2) < L.grid := by rw [hpre.grid] at hcta ⊢; omega
  have hsame : L.clusterOfCta (g / L.block) = L.clusterOfCta (2 * (g / L.block / 2)) := by
    rw [clusterOfCta_eq hpre, clusterOfCta_eq hpre]; omega
  have ha := hat.2.2.2.2.2.2.2.2.1; rw_r rAckAddr, reg_mbarArrive_12_addr at ha
  have hm : mbarClusterLoc L g t reg_mbarArrive_12_addr 0 = .ok (clcAck L g) := by
    simp [mbarClusterLoc, sharedEffAddr, readSharedAddress, readValue, readReg, ha, clcAck, Bar.loc,
      Bar.off, trunc32_ofNat_lt (n := SB + 128) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (show SB + 128 < 18446744073709551616 by omega), show SB + 128 < 4294967296 by omega,
      show (SB + 128) % 8 = 0 by omega, hg, hpeer, hsame, bind, Except.bind, pure, Except.pure]
  obtain ⟨sc, htmpl⟩ := tmpl_mbar_arrive_at (A := Prod) hc code_mbarArrive_12
    (by simpa using hm) (readBits_imm (n := 0) (by decide)) (readBits_imm (n := 1) (by decide))
  simpa [mbarStateDest] using ⟨sc, htmpl⟩
theorem tmpl_accWait (hpre : Pre P L mem0) (hs : d.site = .accWait) (hi : Inv d) (htid : tidOf L g <
    256) (hat : AtD L g d t) (hc : HC) : ∃ k sc, eventTmpl Prod L g t ins.op = .wait (Bar.loc L (g /
    L.block) ⟨.acc, W4, true⟩) d.ap k true sc := by
  cases d; dsimp only at hs hat hc ⊢; subst hs; obtain ⟨-, -, -, -, -, hs, hl, -⟩ := hat
  have ha := hs.2.2.2.1; rw_r rAccWaitAddr, 157 at ha; have hq := hl.2.2.2.1; rw_r rAp, 890 at hq
  obtain ⟨sc, h⟩ := wait_at hpre (by rwa [Nat.add_assoc] at ha) hq hi.ap (by omega) (by omega) hc
    code_mbarWait_22
  rw [show Bar.loc L (g / L.block) ⟨.acc, W4, true⟩ = ⟨.shared, g / L.block, SB + (8 * W4 + 72)⟩ by
    simp [Bar.loc, Bar.off]; omega]; exact ⟨_, sc, h⟩
private abbrev dAcc (d : D) : D :=
  { d with site := .accWait, m' := (nextTile d).1, n' := (nextTile d).2 }
private theorem run_to_accWait (htid : tidOf L g < 256) (hi : Inv d) (hpc : t.pc = 729) (hsub :
    t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none) (hbase : BaseRegs L g t) (hsetup :
    SetupRegs L g t) (hl : LoopRegs d t) (hx : t.regs rX = some (b32 d.x)) : ∃ t', RTG t t' ∧ AtD L
    g (dAcc d) t' ∧ Inv (dAcc d) := by
  have hlead := hsetup.1; rw_r rLead, 53 at hlead; have hm := hl.1; rw_r rM, 887 at hm
  have hn := hl.2.1; rw_r rN, 888 at hn; rw_r rX, 143 at hx; have hxd : d.x < 2 ^ 32 := hi.x
  have hne : decide (((t32n LD).toNat : Int) ≠ ((t32i 0).toNat : Int)) = decide (LD ≠ 0) := by
    simpa [Int.ofNat_inj] using (bv_tid_setup (tidOf L g) htid).2.1
  have heq : decide (((T32 (N64 d.x)).toNat : Int) = ((T32 (I64 (-1))).toNat : Int)) =
      decide (d.x = Loader.none32) := by pcc_norm [Loader.none32, Int.ofNat_inj]
  have hgt : decide ((T32 (I64 1023)).toNat < (T32 (N64 d.x)).toNat) = decide (d.x > 1023) := by
    pcc_norm
  have hinv : Inv (dAcc d) :=
    ⟨hi.m, hi.n, by simp only [nextTile]; split_ifs; exact hi.m; exact claimM_lt d.x,
     by simp only [nextTile]; split_ifs; exact hi.n; exact claimN_lt d.x, hi.cp, hi.ap, hi.x⟩
  have finish : ∀ {p ms}, checkCodeTable kernel p → execPath Prod L g p t = some ⟨746, toRegsOver ms
      t.regs, t.cf, 0, [], none⟩ → ((ms.map Prod.fst).all (fun r => notBase r && notSetupReg r && r
      != 887 && r != 888 && r != 889 && r != 890 && r != 143) = true ∧ toRegsOver ms t.regs 892 =
      some (b32 (nextTile d).1) ∧ toRegsOver ms t.regs 891 = some (b32 (nextTile d).2) ∧ toRegsOver
      ms t.regs 11 = some (.pred (decide (LD ≠ 0)))) → ∃ t', RTG t t' ∧ AtD L g (dAcc d) t' ∧ Inv
      (dAcc d) :=
    fun hp hev ⟨hq, h5, h6, h8⟩ => have hf := fun r => over_eq_of_pred hq (base := t.regs) (r := r)
    ⟨_, run_rtg (runPath_generic hp hev), ⟨rfl, rfl, rfl, rfl, baseRegs_of_eq hbase (fun r hr =>
      hf r (by simp [hr])), setupRegs_of_eq hsetup (fun r hr => hf r (by simp [hr])),
      ⟨by rw_r rM, 887; exact (hf 887 (by decide)).trans hm,
       by rw_r rN, 888; exact (hf 888 (by decide)).trans hn,
       (hf rCp (by rw_r rCp, 889; decide)).trans hl.2.2.1, (hf rAp (by rw_r rAp, 890; decide)).trans
       hl.2.2.2.1, fun _ => ⟨by rw_r rM', 892; exact h5, by rw_r rN', 891; exact h6,
       by rw_r rX, 143; exact (hf 143 (by decide)).trans hx⟩⟩,
      by rw_r rEpiLeadPred 0, 11; exact h8⟩, hinv⟩
  have P200 := path_entry_200_ok; have P201 := path_entry_201_ok; have P202 := path_entry_202_ok
  have P203 := path_entry_203_ok; have hts := state_toRegsOver hpc hsub hacc hflt
  by_cases hxn : d.x = Loader.none32
  · have hp := heq.trans (decide_eq_true hxn); apply finish (CA P200 P203)
    · rw [hts]; dsimp only [path_entry_200, path_entry_203, List.cons_append, List.nil_append]
      prod_run [hx, hn, hm]; gtake
    · rw [show nextTile d = (d.m, d.n) by simp [nextTile, hxn]]
      exact ⟨by fdec, by rtob, by rtob, by rto; congr 2⟩
  have hp := heq.trans (decide_eq_false hxn); by_cases hx1023 : d.x > 1023
  · have hpg := hgt.trans (decide_eq_true hx1023); apply finish (CA (CA P200 P201) P203)
    · rw [hts]; dsimp only [path_entry_200, path_entry_201, path_entry_203, List.cons_append,
        List.nil_append]; prod_run [hx, hn, hm]; gskip; prod_run [hx]; gtake
    · rw [show nextTile d = (0, 0) by simp [nextTile, hxn, Loader.claimM, Loader.claimN, hx1023]]
      exact ⟨by fdec, by rtob; rfl, by rtob; rfl, by rto; congr 2⟩
  · have hpg := hgt.trans (decide_eq_false hx1023); have hcl := bv_claim d.x (by omega)
    apply finish (CA (CA (CA P200 P201) P202) P203)
    · rw [hts]; dsimp only [path_entry_200, path_entry_201, path_entry_202, path_entry_203,
        List.cons_append, List.nil_append]; prod_run [hx, hn, hm]; gskip; prod_run [hx]; gskip
      prod_run [hx, hlead]
    · rw [show nextTile d = (Loader.claimM d.x, Loader.claimN d.x) by simp [nextTile, hxn]]
      exact ⟨by fdec, by rtob; congr 2; exact hcl.2.1, by rtob; congr 2; exact hcl.2.2,
        by rto; congr 2⟩
private abbrev Setup1Post (L : Launch) (g : Nat) (t1 : TState) : Prop := t1.pc = 656 ∧ t1.sub = 0 ∧
  t1.acc = [] ∧ t1.fault = none ∧ BaseRegs L g t1 ∧ t1.regs 887 = some (b32 (Loader.claimM (g /
  L.block))) ∧ t1.regs 888 = some (b32 (Loader.claimN (g / L.block))) ∧ t1.regs 53 = some (b32 (LD))
  ∧ t1.regs 145 = some (b32 (W4 + 1)) ∧ t1.regs 435 = some (b32 (W4 + 10)) ∧ t1.regs 157 = some (b32
  (SB + 8 * W4 + 72)) ∧ t1.regs 431 = some (b32 (SB + 8 * W4 + 88)) ∧ (∀ j : Fin 16, t1.regs
  (rTcAddr j) = some (b32 (256 * W4 + 16 * j.val))) ∧ t1.regs 103 = some (b32 SB)
private theorem setup_part1 (hpre : Pre P L mem0) (hg : g < L.threads) (htid : tidOf L g < 256) (hpc
    : t.pc = 620) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none) (hbase : BaseRegs L
    g t) : ∃ t1, RTG t t1 ∧ Setup1Post L g t1 := by
  sr; have hcta : g / L.block < 1024 := hpre.grid ▸ cta_lt hpre hg; have hw2 : W4 < 2 := by omega
  have hb1 := hbase.1; rw_r rTid, 47 at hb1; have hb2 := hbase.2.1; rw_r rWarp, 48 at hb2
  have hsr_cta : sregValue L g { name := .ctaid, dim := some .x } = some (g / L.block) := by
    simp [sregValue, Launch.oneDim_ctaidOf hpre.oneDimLaunch.1, Dim3.get]
  have hsu := bv_tid_setup (tidOf L g) htid; have hcl := bv_claim (g / L.block) hcta
  have hsb8 : T32 (t32n SB + t32n (8 * W4)) = N64 (SB + 8 * W4) := bv_add32 (by omega)
  suffices ∃ t1, execPath Prod L g (path_entry_191.take 36) t = some t1 ∧ Setup1Post L g t1 from
    this.elim fun t1 h => ⟨t1, run_rtg (runPath_generic (checkCodeTable_take path_entry_191_ok 36)
    h.1), h.2⟩; apply Exists.intro; refine ⟨?_, ?_⟩
  · rw [state_toRegsOver hpc hsub hacc hflt]; dsimp only [path_entry_191, List.take_succ_cons,
      List.take_zero]; prod_run [hsr_cta, hb1, hb2, Nat.add_zero, truncBits_idem, hsu.1, hsu.2.2.1,
      hsu.2.2.2.1, hsu.2.2.2.2.2.1, hcl.1, hcl.2.2, hsb8]
  · refine ⟨rfl, rfl, rfl, rfl, baseRegs_frame hbase (by fdec), by rtob, by rtob, by rtob, sbl 1,
      sbl 10, sbl 72, sbl 88, (fun j => by
        rw [rTcAddr_eq j]; fin_cases j; all_goals (rtob; first | rfl |
          exact congrArg (some ∘ Value.bits 32) (bv_tc_or _ hw2 _ (by decide)))),
      by rtob; rw [trunc32_ofNat_lt (n := SB) (by omega)]⟩
theorem step_setMaxReg [CodeParams] (hpre : Pre P L mem0) (hg : g < L.threads) (htid : tidOf L g <
    256) (hs : d.site = .setMaxReg) (hi : Inv d) (hat : AtD L g d t) (hc : HC) (hf : HF) : CS := by
  dcases; rw [tmpl_setMaxReg hc] at hf; obtain ⟨_, rfl, hu⟩ := hf; cases hu; sr
  obtain ⟨t1, hr1, hp1, hs1, ha1, hf1, hB, hm1, hn1, hl1, hcb1, hob1, hw1, hab1, htc1, h103⟩ :=
    setup_part1 (t := PTX.next t) hpre hg htid (by simp [PTX.next, hat.1, Ref.refPcs])
    (by simp [PTX.next, hat.2.1, Site.sub]) hat.2.2.1 hat.2.2.2.1 hat.2.2.2.2.1
  have hb1 := hB.1; rw_r rTid, 47 at hb1; have hb2 := hB.2.1; rw_r rWarp, 48 at hb2
  have hsu := bv_tid_setup (tidOf L g) htid; have hst := bv_stage_parts (tidOf L g) htid
  have hsb16 : T32 (t32n SB + t32n (16384 * W4)) = N64 (SB + 16384 * W4) := bv_add32 (by omega)
  have h197 : I64 197632 = N64 197632 := rfl; have h205 : I64 205824 = N64 205824 := rfl
  let d' : D := ⟨.clcWait, Loader.claimM (g / L.block), Loader.claimN (g / L.block), m', n', 0, 0,
    resp, x, acc, base⟩
  suffices ∃ t', execPath Prod L g (path_entry_191.drop 36 ++ path_entry_192) t1 = some t' ∧
      AtD L g d' t' from this.elim fun t' h => .inl (.inr ⟨d', t', by simp [next, d'],
    hr1.trans (run_rtg (runPath_generic (CA (checkCodeTable_drop path_entry_191_ok 36)
      path_entry_192_ok) h.1)), h.2, claimM_lt _, claimN_lt _, hi.m', hi.n', show (0 : Nat) < 2 by
      decide, show (0 : Nat) < 2 by decide, hi.x⟩); apply Exists.intro; refine ⟨?_, ?_⟩
  · rw [state_toRegsOver hp1 hs1 ha1 hf1]; dsimp only [path_entry_191, path_entry_192,
      List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
    prod_run [hb1, hb2, hl1, h103, Nat.add_zero, truncBits_idem, hsu.2.2.1, hsu.2.2.2.2.1,
      hsu.2.2.2.2.2.2, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1,
      hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2, hsb16]
  · have hbi : ∀ (s k : Nat), s < 16384 → k ≤ 205824 → T32 (T32 (T32 (N64 SB) + T32 (N64 (2 * s))) +
        T32 (N64 k)) = N64 (SB + k + 2 * s) := fun s k _ _ => by
      rw [bv_add32 (by omega), ← trunc32_ofNat_lt (n := SB + 2 * s) (by omega),
        bv_add32 (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hac := Nat.add_right_comm SB (16384 * W4)
    refine ⟨rfl, rfl, rfl, rfl, baseRegs_frame hB (by fdec), ⟨rgx rLead, 53, hl1,
      rgx rClcBarId, 145, hcb1, rgx rOutBarId, 435, hob1, rgx rAccWaitAddr, 157, hw1,
      rgx rAccArrBase, 431, hab1, by rw_r rRowOff, 54; rtob,
      by rw_r rStageBase 0, 596; rtob; rw [h197, bv_add32 (by omega), hac],
      by rw_r rStageBase 1, 624; rtob; rw [h205, bv_add32 (by omega), hac],
      fun j => by
        rw [rTcAddr_eq j]; dsimp only; rw [regs_frame_keys (by
          simp only [List.map_cons, List.map_nil]; revert j; decide +kernel)]
        exact rTcAddr_eq j ▸ htc1 j,
      fun b i => by
        rw [rStoreAddr_eq b i]; fin_cases b <;> fin_cases i <;> exact congrArg some (congrArg
        (Value.bits 32) (by simp only [h197, h205]; exact ((hbi _ _ (stage_lt _ htid _ (by decide))
          (by omega)).trans (congrArg N64 (by omega)))))⟩,
      ⟨rgx rM, 887, hm1, rgx rN, 888, hn1, by rw_r rCp, 889; rtob; rfl, by rw_r rAp, 890; rtob; rfl,
       fun h => by simp [d', D.afterBar] at h⟩, sbk rClcWaitAddr, 140, 104,
      by rw_r rSharedBase, 146; rtob; rw [trunc32_ofNat_lt (n := SB) (by omega)],
      by rw_r rLeadPred0, 8; rto; exact congrArg some (congrArg Value.pred (by simpa [Int.ofNat_inj,
        t32n, t32i] using hsu.2.1))⟩
theorem step_clcWait [CodeParams] (hpre : Pre P L mem0) (hs : d.site = .clcWait) (hi : Inv d) (hat :
    AtD L g d t) (hc : HC) (hf : HF) : CS := by
  dcases; sr; obtain ⟨-, -, -, -, hb, hs, hl, ha, hsb, h8⟩ := id hat
  have hq := hl.2.2.1; rw_r rCp, 889 at hq; rw_r rClcWaitAddr, 140 at ha
  rw_r rSharedBase, 146 at hsb; rw_r rLeadPred0, 8 at h8
  obtain ⟨ok, -, rfl, hu⟩ := ClcExitV5.poll hpre hi.cp ha hq hc code_mbarWait_21 hf
  rw [Option.some.inj hu, (next_set hat rfl rfl).1]
  let d0 : D := ⟨.clcWait, m, n, m', n', cp, ap, resp, x, acc, base⟩; cases ok
  · land d0, (by simp [next, d0]), (checkCodeTable_append path_entry_193_ok path_entry_194_ok), hi
    · dsimp only [path_entry_193, path_entry_194, List.cons_append, List.nil_append]; prod_run []
    · exact atd id, rgx rClcWaitAddr, 140, ha, rgx rSharedBase, 146, hsb, rgx rLeadPred0, 8, h8
  · land { d0 with site := .clcLoad }, (by simp [next, d0]),
      (checkCodeTable_append path_entry_193_ok path_entry_195_ok), (inv_same hi)
    · dsimp only [path_entry_193, path_entry_195, List.cons_append, List.nil_append]; prod_run [hsb]
    · exact atd (by simp [D.afterBar]), sbk rClcLoadAddr, 142, 144, rgx rLeadPred0, 8, h8
theorem step_clcLoad [CodeParams] (hpre : Pre P L mem0) (hs : d.site = .clcLoad) (hi : Inv d) (hat :
    AtD L g d t) (hc : HC) (hf : HF) : CS := by
  dcases; obtain ⟨-, -, -, -, hb, hs, hl, ha, h8⟩ := id hat; rw_r rClcLoadAddr, 142 at ha
  rw [ClcExitV5.load_template hpre ha hat.2.1 hc code_load_3 (by decide) rfl rfl rfl rfl rfl rfl rfl
    rfl] at hf; obtain ⟨bs, _, rfl, hu⟩ := hf; cases hu
  have hr := ClcExitV5.decode_response (L := L) (g := g) (bs := bs) (by decide)
    (codeTable_at path_entry_196_ok (i := 0) rfl) (codeTable_at path_entry_196_ok (i := 1) rfl)
    code_clc_7 hat.1 hat.2.1 hat.2.2.1 hat.2.2.2.1
  rcases hq : responseOf bs with _ | rr
  · exact .inr ⟨by simp [next, hq], hr.2 hq⟩
  · obtain ⟨t', hl', hpc', hsub', hacc', hflt', hd, hfr⟩ := hr.1 rr hq
    exact .inl (.inr ⟨⟨.clcStatus, m, n, m', n', cp, ap, .clc rr, x, acc, base⟩, t',
      by simp [next, hq], hl', ⟨by rw [hpc']; rfl, hsub', hacc', hflt',
       baseRegs_of_eq hb fun r hr => hfr r (by nfr []), setupRegs_of_eq hs fun r hr => hfr r
       (by nfr [notSetupReg]), loopRegs_of_eq hl (fun r hr => hfr r (by nfr [])) rfl rfl rfl rfl rfl
       rfl rfl (by simp [D.afterBar]), by rw_r rClcResp, 969; exact hd,
       by rw_r rLeadPred0, 8 at h8 ⊢; exact (hfr _ (by decide)).trans h8⟩, inv_same hi⟩)
theorem step_clcStatus [CodeParams] (hs : d.site = .clcStatus) (hi : Inv d) (hat : AtD L g d t) (hc
    : HC) (hf : HF) : CS := by
  dcases; cpin code_clc_7; obtain ⟨-, -, -, -, hb, hs, hl, hresp, h8⟩ := id hat
  rw_r rClcResp, 969 at hresp; rw_r rLeadPred0, 8 at h8
  obtain ⟨r, w, rfl, hw, rfl, rfl⟩ := ClcExitV5.query_value hresp hf
  obtain rfl : w = .pred r.firstCta.isSome := by simp [clcQueryValue] at hw; exact hw.symm
  rw [(next_set hat rfl rfl).1]; have hix : Loader.none32 < 2 ^ 32 := by decide
  let d0 : D := ⟨.clcStatus, m, n, m', n', cp, ap, .clc r, x, acc, base⟩; cases hcf : r.firstCta
  · land { d0 with site := .clcFence, x := Loader.none32 }, (by simp [next, hcf, d0]),
      (checkCodeTable_append path_entry_197_ok (Step.checkCodeTable_cons code_clc_8
        Step.checkCodeTable_nil)), ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hix⟩
    · dsimp only [path_entry_197, instr_clc_8, List.cons_append, List.nil_append]; prod_run [hcf]
    · exact atdp by rw_r rX, 143; rtob; exact congrArg some (congrArg (Value.bits 32) (by decide)),
        rgx rLeadPred0, 8, h8
  · land { d0 with site := .clcFirst, x := Loader.none32 }, (by simp [next, hcf, d0]),
      path_entry_197_ok, ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hix⟩
    · dsimp only [path_entry_197]; prod_run [hcf]
    · exact atdp rgx rClcResp, 969, hresp, by rw_r rClcFirstGuard, reg_clc_8_guard; rto; rfl,
        rgx rLeadPred0, 8, h8
theorem step_clcFirst [CodeParams] (hs : d.site = .clcFirst) (hi : Inv d) (hat : AtD L g d t) (hc :
    HC) (hf : HF) : CS := by
  dcases; cpin code_clc_8
  obtain ⟨-, -, -, -, hb, hs, ⟨lm, ln, lcp, lap, -⟩, hresp, -, h8⟩ := id hat
  rw_r rClcResp, 969 at hresp; obtain ⟨r, w, rfl, hw, rfl, rfl⟩ := ClcExitV5.query_value hresp hf
  rcases hcf : r.firstCta with _ | c
  · simp [clcQueryValue, hcf] at hw
  · obtain ⟨-, hu⟩ := ClcExitV5.firstX hresp hcf hc code_clc_8 hf; rw [Option.some.inj hu]
    have hk : ∀ r, r ≠ 143 → (PTX.next (setReg t 143 (b32 c.1.toNat))).regs r = t.regs r :=
      fun _ h => setReg_ne h
    exact .inl (.inr ⟨⟨.clcFence, m, n, m', n', cp, ap, .clc r, c.1.toNat, acc, base⟩,
      _, by simp [next, hcf], .refl, ⟨by simp [PTX.next, setReg, hat.1, Ref.refPcs],
       by simp [PTX.next, setReg, hat.2.1, Site.sub], hat.2.2.1, hat.2.2.2.1,
       baseRegs_next (baseRegs_setReg hb (by decide)), setupRegs_next (setupRegs_setReg hs
       (by decide)), ⟨(hk _ (by rw_r rM, 887; decide)).trans lm,
        (hk _ (by rw_r rN, 888; decide)).trans ln, (hk _ (by rw_r rCp, 889; decide)).trans lcp,
        (hk _ (by rw_r rAp, 890; decide)).trans lap, by simp [D.afterBar]⟩,
       by rw_r rX, 143; simp [PTX.next, setReg, b32], (hk _ (by rw_r rLeadPred0, 8; decide)).trans
       h8⟩, ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, c.1.isLt⟩⟩)
theorem step_clcFence [CodeParams] (hs : d.site = .clcFence) (hi : Inv d) (hat : AtD L g d t) (hc :
    HC) (hf : HF) : CS := by
  dcases; rw [tmpl_clcFence hc] at hf; obtain ⟨rfl, hu⟩ := hf; cases hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := id hat
  exact .inl (.inr ⟨⟨.clcBar, m, n, m', n', cp, ap, resp, x, acc, base⟩, PTX.next t, by simp [next],
    .refl, ⟨by simp [PTX.next, h1, Ref.refPcs], by simp [PTX.next, h2, Site.sub], h3, h4, h5, h6,
    loopRegs_of_eq h7 (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl (by simp [D.afterBar]), h8, h9⟩,
    inv_same hi⟩)
theorem step_clcBar [CodeParams] (hpre : Pre P L mem0) (hg : g < L.threads) (htid : tidOf L g < 256)
    (hs : d.site = .clcBar) (hi : Inv d) (hat : AtD L g d t) (hc : HC) (hf : HF) : CS := by
  dcases; rw [tmpl_clcBar hpre rfl htid hat hc] at hf; obtain ⟨rfl, hu⟩ := hf; cases hu; sr
  obtain ⟨-, -, -, -, hb, hs, hl, hx, h8⟩ := id hat; rw_r rLeadPred0, 8 at h8
  have ht := (next_set (r := 0) (v := .pred true) hat rfl rfl).2; by_cases h1st : first L g = true
  · have hp8 : decide (LD ≠ 0) = false := by simp [show LD = 0 by simpa [first] using h1st]
    have hsb128 : SB + 128 < 2 ^ 32 := by omega
    have hadd : T32 (t32n SB + t32i 128) = N64 (SB + 128) := bv_add32_k 128 hsb128
    land ⟨.ack, m, n, m', n', cp, ap, resp, x, acc, base⟩, (by simp [next, h1st]),
      (checkCodeTable_append path_entry_198_ok path_entry_199_ok), (inv_same hi)
    · rw [ht]; dsimp only [path_entry_198, path_entry_199, List.cons_append, List.nil_append]
      prod_run [h8, hp8, Nat.add_zero, truncBits_idem, hadd, readSharedAddress, hg, cta_lt hpre hg,
        hsb128, and_self, or_self, true_or, ↓reduceIte, trunc32_ofNat_lt hsb128,
        show (t32i 0).toNat = 0 by decide, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show SB + 128 < 2 ^ 64 by omega), map_zero hpre hg (SB + 128)]
    · exact atd (by simp [D.afterBar]), by rw_r rX, 143 at hx ⊢; rto; exact hx,
        by rw_r rAckAddr, reg_mbarArrive_12_addr; rto,
        by rw_r rAckGuard, reg_mbarArrive_12_guard; rto; rfl
  · have hp8 : decide (LD ≠ 0) = true := by simp [show LD ≠ 0 by simpa [first] using h1st]
    have hbr : execPath Prod L g path_entry_198 (PTX.next t) =
        some ⟨729, t.regs, t.cf, 0, [], none⟩ := by
      rw [ht]; dsimp only [path_entry_198]; prod_run [h8, hp8]
    exact (run_to_accWait htid hi (t := ⟨729, t.regs, t.cf, 0, [], none⟩) rfl rfl rfl rfl hb hs hl
      hx).elim fun t' h => .inl (.inr ⟨_, t', by simp [next, h1st],
      (run_rtg (runPath_generic path_entry_198_ok hbr)).trans h.1, h.2⟩)
theorem step_ack [CodeParams] (hpre : Pre P L mem0) (hg : g < L.threads) (htid : tidOf L g < 256)
    (hs : d.site = .ack) (hi : Inv d) (hat : AtD L g d t) (hc : HC) (hf : HF) : CS := by
  cases d; dsimp only at hs hi hat hc hf ⊢; subst hs
  obtain ⟨_, htmpl⟩ := tmpl_ack hpre hg rfl hat hc; rw [htmpl] at hf; obtain ⟨rfl, hu⟩ := hf
  cases hu; exact (run_to_accWait htid hi (t := PTX.next t) (by simp [PTX.next, hat.1, Ref.refPcs])
    (by simp [PTX.next, hat.2.1, Site.sub]) hat.2.2.1 hat.2.2.2.1 hat.2.2.2.2.1 hat.2.2.2.2.2.1
    hat.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.1).elim fun t' h => .inl (.inr ⟨_, t', by simp [next], h⟩)
theorem step_accWait [CodeParams] (hpre : Pre P L mem0) (htid : tidOf L g < 256) (hs : d.site =
    .accWait) (hi : Inv d) (hat : AtD L g d t) (hc : HC) (hf : HF) : CS := by
  dcases; obtain ⟨-, -, -, -, hb, hs, hl, h11⟩ := id hat; rw_r rEpiLeadPred 0, 11 at h11
  have ha := hs.2.2.2.1; rw_r rAccWaitAddr, 157 at ha; have hq := hl.2.2.2.1; rw_r rAp, 890 at hq
  obtain ⟨_, htmpl⟩ := wait_at hpre (by rwa [Nat.add_assoc] at ha) hq hi.ap (by omega) (by omega)
    hc code_mbarWait_22
  rw [htmpl] at hf; obtain ⟨ok, rfl, hu⟩ := hf; cases hu; beta_reduce; rw [(next_set hat rfl rfl).1]
  let d0 : D := ⟨.accWait, m, n, m', n', cp, ap, resp, x, acc, base⟩; cases ok
  · land d0, (by simp [next, d0]), (checkCodeTable_append path_entry_204_ok path_entry_205_ok), hi
    · dsimp only [path_entry_204, path_entry_205, List.cons_append, List.nil_append]; prod_run []
    · exact atd id, rgx rEpiLeadPred 0, 11, h11
  · land { d0 with site := .load 0 }, (by simp [next, d0]), path_entry_204_ok, (inv_same hi)
    · dsimp only [path_entry_204]; prod_run []
    · exact atd (fun _ => rfl), rgx rEpiLeadPred 0, 11, h11, fun _ h => by omega
end
end PTX.Kernels.Fp16Gemm8192.Proof.Consumer
