-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.UbCons
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Entry
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Load
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Epilogue
import Lemmas.Flow.UbStop
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerOut
import Kernels.Fp16Gemm8192.Proof.Ref.PollRead
import Kernels.Fp16Gemm8192.Proof.Ref.UbLoader
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst

public section

/-! # No site of a consumer has an undefined-behaviour template

The consumer's sites, one by one (`Consumer.tmpl_ok`): the polls, arrivals and named barriers name
their barriers (the sites' event lemmas), the loads, stores and TMA stores are the epilogue's
(`Consumer.load_ok`, `store_ok`, `tma_ok`), and the remaining instructions are fences, waits,
cluster operations and the return. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.Flow

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}

namespace Consumer

/-- **No site of a consumer has an undefined-behaviour template**, given the values its state
holds (`Held`). -/
theorem tmpl_ok (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {ins : Instr} (hi : Inv d)
    (htid : tidOf L g < 256) (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins) (hh : Held d) (f : Fault) :
    eventTmpl Prod L g t ins.op ≠ .ub f := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site with
  | setMaxReg => rw [tmpl_setMaxReg hc]; simp
  | clcWait => exact not_ub_of_fires (pc := Site.clcWait.pc) (fun f hf => by
      obtain ⟨_, _, _, _, -, he⟩ := clcWait_event hpre rfl hat hc hf; cases he) f
  | clcLoad => exact not_ub_of_fires (pc := Site.clcLoad.pc) (fun f hf => by
      obtain ⟨_, _, he, -⟩ := clcLoad_read hpre rfl hat hc hf; cases he) f
  | clcStatus =>
    obtain ⟨rr, hr⟩ := hh.1 rfl
    obtain ⟨_, htm⟩ := tmpl_clcStatus rfl hr hat hc
    rw [htm]; simp
  | clcFirst =>
    obtain ⟨rr, hr, hs⟩ := hh.2.1 rfl
    obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨_, htm⟩ := tmpl_clcFirst rfl hr hc' hat hc
    rw [htm]; simp
  | clcFence => rw [tmpl_clcFence hc]; simp
  | clcBar => exact not_ub_of_fires (pc := Site.clcBar.pc) (fun f hf => by
      cases clcBar_event hpre hat hc hf rfl) f
  | ack => exact not_ub_of_fires (pc := Site.ack.pc) (fun f hf => by
      obtain ⟨_, _, _, _, he⟩ := ack_arrive hpre hg rfl hat hc hf; cases he) f
  | accWait => exact not_ub_of_fires (pc := Site.accWait.pc) (fun f hf => by
      obtain ⟨_, _, _, he⟩ := accWait_event hpre rfl hi hat hc hf; cases he) f
  | load j => exact load_ok hpre htid rfl hat hc f
  | loadWait j => rw [tmpl_loadWait j hpre rfl hc]; simp
  | accArrive => exact not_ub_of_fires (pc := Site.accArrive.pc) (fun f hf => by
      obtain ⟨_, _, he⟩ := accArrive_event hpre hg rfl hat hc hf; cases he) f
  | drain k => rw [tmpl_drain k hc]; simp
  | barA k => rw [tmpl_barA k hpre htid rfl hat hc]; simp
  | store k i el => exact store_ok hpre htid rfl hat hc f
  | barB k => rw [tmpl_barB k hpre htid rfl hat hc]; simp
  | fence k => rw [tmpl_fence k hc]; simp
  | tma k => exact tma_ok hpre hi htid rfl hat hc f
  | commit k => rw [tmpl_commit k hc]; simp
  | finalDrain => rw [tmpl_finalDrain hc]; simp
  | exitArrive => rw [tmpl_exitArrive hc]; simp
  | exitWait => rw [tmpl_exitWait hc]; simp
  | relinquish => rw [tmpl_relinquish hpre hc]; simp
  | ldBase => obtain ⟨k, hk⟩ := tmpl_ldBase hpre rfl hat hc; rw [hk]; simp
  | dealloc =>
    obtain ⟨w, bv, hb⟩ := hh.2.2 rfl
    rw [tmpl_dealloc hpre rfl hb hat hc]; simp
  | exit => rw [tmpl_exit hc]; simp

end Consumer

end

end PTX.Kernels.Fp16Gemm8192.Proof
