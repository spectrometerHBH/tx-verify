-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.Thread_Sound
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
public import Kernels.FlashKdaFwd.Proof.Ref.Epilogue_Inv
import Kernels.FlashKdaFwd.Proof.Ref.TransitionEquationsV5
import Kernels.FlashKdaFwd.Proof.Ref.PointerRunProofsV5
public import Kernels.FlashKdaFwd.Proof.Ref.Compute_Interface
public import Kernels.FlashKdaFwd.Proof.Ref.TensorLoad
public import Kernels.FlashKdaFwd.Proof.Ref.Store_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
public import Kernels.FlashKdaFwd.Proof.Protocol.Layout
public import Lemmas.Hw.Async.BulkCommitted
import Lemmas.Hw.Step.ExitLast
public import Lemmas.V5.Progress.Warp
public import Kernels.FlashKdaFwd.Proof.Protocol.UnionClass
public import Kernels.FlashKdaFwd.Proof.Values.Ends.Defs

open PTX.V5 (okPoll arrivesOn arrivals okPoll_wait arrivesOn_arrive)

/-! # Epilogue event and value facts -/

section

public section

/-! # Epilogue phase: the 128 stores and the 16 tensor stores, site by site

For store `j` (site `store_<18 + j>`) and tensor store `i` (site `tensorCopy_<242 + i>`): the
exact event of the site (`ev_st_<j>`, `ev_ts_<i>`: the generic lemmas `ev_st`, `ev_ts` of
`Shapes.lean` with the decoded instruction of the site and the liveness of its operand
registers) and the successor state (`next_st_<j>`, `next_ts_<i>`: the generic lemmas `st_next`,
`ts_next` of `Steps.lean` with the site's transition function and, for a store, the thread
layer's lemma `r<pc>_ptr` of the pointer run that follows it). The four theorems at the end
(`ev_st_at`, `next_st_at`, `ev_ts_at`, `next_ts_at`) are the same for a position variable, by
cases. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ### The stores -/

theorem ev_st_0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 0) ⟨.store 18, w, p, x⟩) (hat : (code L g).AtD ⟨.store 18, w, p, x⟩ t)
    (hc : kernel.code[3132]? = some ins)
    (hf : Fires 3132 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 0) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3132))
  exact ev_st hpre hg (j := 0) (r := 2901) (src := 2213) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_0 (hpre : Pre P L mem0) (h : RefAt P g (.st 0) ⟨.store 18, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 18, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 0)) d' := by
  rw [nxt_st (j' := 1) rfl, Thread.next_store_18]
  exact st_next hpre (j := 0) (j' := 1) (site' := .store 19)
    (cond := Run.r3133_cond (valueOf ⟨.store 18, w, p, x⟩))
    (facts := Run.r3133_facts1 (valueOf ⟨.store 18, w, p, x⟩))
    (r := 2905) (k := 32800) (K := 32800) rfl rfl rfl rfl
    (fun _ hV hk => r3133_ptr hV hk) h

theorem ev_st_1 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 1) ⟨.store 19, w, p, x⟩) (hat : (code L g).AtD ⟨.store 19, w, p, x⟩ t)
    (hc : kernel.code[3137]? = some ins)
    (hf : Fires 3137 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 1) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3137))
  exact ev_st hpre hg (j := 1) (r := 2905) (src := 2212) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_1 (hpre : Pre P L mem0) (h : RefAt P g (.st 1) ⟨.store 19, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 19, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 1)) d' := by
  rw [nxt_st (j' := 2) rfl, Thread.next_store_19]
  exact st_next hpre (j := 1) (j' := 2) (site' := .store 20)
    (cond := Run.r3138_cond (valueOf ⟨.store 19, w, p, x⟩))
    (facts := Run.r3138_facts1 (valueOf ⟨.store 19, w, p, x⟩))
    (r := 2909) (k := 36864) (K := 36864) rfl rfl rfl rfl
    (fun _ hV hk => r3138_ptr hV hk) h

theorem ev_st_2 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 2) ⟨.store 20, w, p, x⟩) (hat : (code L g).AtD ⟨.store 20, w, p, x⟩ t)
    (hc : kernel.code[3142]? = some ins)
    (hf : Fires 3142 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 2) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3142))
  exact ev_st hpre hg (j := 2) (r := 2909) (src := 2211) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_2 (hpre : Pre P L mem0) (h : RefAt P g (.st 2) ⟨.store 20, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 20, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 2)) d' := by
  rw [nxt_st (j' := 3) rfl, Thread.next_store_20]
  exact st_next hpre (j := 2) (j' := 3) (site' := .store 21)
    (cond := Run.r3143_cond (valueOf ⟨.store 20, w, p, x⟩))
    (facts := Run.r3143_facts1 (valueOf ⟨.store 20, w, p, x⟩))
    (r := 2913) (k := 36896) (K := 36896) rfl rfl rfl rfl
    (fun _ hV hk => r3143_ptr hV hk) h

theorem ev_st_3 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 3) ⟨.store 21, w, p, x⟩) (hat : (code L g).AtD ⟨.store 21, w, p, x⟩ t)
    (hc : kernel.code[3147]? = some ins)
    (hf : Fires 3147 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 3) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3147))
  exact ev_st hpre hg (j := 3) (r := 2913) (src := 2210) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_3 (hpre : Pre P L mem0) (h : RefAt P g (.st 3) ⟨.store 21, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 21, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 3)) d' := by
  rw [nxt_st (j' := 4) rfl, Thread.next_store_21]
  exact st_next hpre (j := 3) (j' := 4) (site' := .store 22)
    (cond := Run.r3148_cond (valueOf ⟨.store 21, w, p, x⟩))
    (facts := Run.r3148_facts1 (valueOf ⟨.store 21, w, p, x⟩))
    (r := 2917) (k := 33024) (K := 33024) rfl rfl rfl rfl
    (fun _ hV hk => r3148_ptr hV hk) h

theorem ev_st_4 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 4) ⟨.store 22, w, p, x⟩) (hat : (code L g).AtD ⟨.store 22, w, p, x⟩ t)
    (hc : kernel.code[3152]? = some ins)
    (hf : Fires 3152 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 4) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3152))
  exact ev_st hpre hg (j := 4) (r := 2917) (src := 2209) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_4 (hpre : Pre P L mem0) (h : RefAt P g (.st 4) ⟨.store 22, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 22, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 4)) d' := by
  rw [nxt_st (j' := 5) rfl, Thread.next_store_22]
  exact st_next hpre (j := 4) (j' := 5) (site' := .store 23)
    (cond := Run.r3153_cond (valueOf ⟨.store 22, w, p, x⟩))
    (facts := Run.r3153_facts1 (valueOf ⟨.store 22, w, p, x⟩))
    (r := 2921) (k := 33056) (K := 33056) rfl rfl rfl rfl
    (fun _ hV hk => r3153_ptr hV hk) h

theorem ev_st_5 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 5) ⟨.store 23, w, p, x⟩) (hat : (code L g).AtD ⟨.store 23, w, p, x⟩ t)
    (hc : kernel.code[3157]? = some ins)
    (hf : Fires 3157 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 5) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3157))
  exact ev_st hpre hg (j := 5) (r := 2921) (src := 2208) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_5 (hpre : Pre P L mem0) (h : RefAt P g (.st 5) ⟨.store 23, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 23, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 5)) d' := by
  rw [nxt_st (j' := 6) rfl, Thread.next_store_23]
  exact st_next hpre (j := 5) (j' := 6) (site' := .store 24)
    (cond := Run.r3158_cond (valueOf ⟨.store 23, w, p, x⟩))
    (facts := Run.r3158_facts1 (valueOf ⟨.store 23, w, p, x⟩))
    (r := 2925) (k := 37120) (K := 37120) rfl rfl rfl rfl
    (fun _ hV hk => r3158_ptr hV hk) h

theorem ev_st_6 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 6) ⟨.store 24, w, p, x⟩) (hat : (code L g).AtD ⟨.store 24, w, p, x⟩ t)
    (hc : kernel.code[3162]? = some ins)
    (hf : Fires 3162 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 6) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3162))
  exact ev_st hpre hg (j := 6) (r := 2925) (src := 2207) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_6 (hpre : Pre P L mem0) (h : RefAt P g (.st 6) ⟨.store 24, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 24, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 6)) d' := by
  rw [nxt_st (j' := 7) rfl, Thread.next_store_24]
  exact st_next hpre (j := 6) (j' := 7) (site' := .store 25)
    (cond := Run.r3163_cond (valueOf ⟨.store 24, w, p, x⟩))
    (facts := Run.r3163_facts1 (valueOf ⟨.store 24, w, p, x⟩))
    (r := 2929) (k := 37152) (K := 37152) rfl rfl rfl rfl
    (fun _ hV hk => r3163_ptr hV hk) h

theorem ev_st_7 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 7) ⟨.store 25, w, p, x⟩) (hat : (code L g).AtD ⟨.store 25, w, p, x⟩ t)
    (hc : kernel.code[3167]? = some ins)
    (hf : Fires 3167 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 7) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3167))
  exact ev_st hpre hg (j := 7) (r := 2929) (src := 2206) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_7 (hpre : Pre P L mem0) (h : RefAt P g (.st 7) ⟨.store 25, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 25, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 7)) d' := by
  rw [nxt_st (j' := 8) rfl, Thread.next_store_25]
  exact st_next hpre (j := 7) (j' := 8) (site' := .store 26)
    (cond := Run.r3168_cond (valueOf ⟨.store 25, w, p, x⟩))
    (facts := Run.r3168_facts1 (valueOf ⟨.store 25, w, p, x⟩))
    (r := 2933) (k := 33280) (K := 33280) rfl rfl rfl rfl
    (fun _ hV hk => r3168_ptr hV hk) h

theorem ev_st_8 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 8) ⟨.store 26, w, p, x⟩) (hat : (code L g).AtD ⟨.store 26, w, p, x⟩ t)
    (hc : kernel.code[3172]? = some ins)
    (hf : Fires 3172 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 8) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3172))
  exact ev_st hpre hg (j := 8) (r := 2933) (src := 2205) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_8 (hpre : Pre P L mem0) (h : RefAt P g (.st 8) ⟨.store 26, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 26, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 8)) d' := by
  rw [nxt_st (j' := 9) rfl, Thread.next_store_26]
  exact st_next hpre (j := 8) (j' := 9) (site' := .store 27)
    (cond := Run.r3173_cond (valueOf ⟨.store 26, w, p, x⟩))
    (facts := Run.r3173_facts1 (valueOf ⟨.store 26, w, p, x⟩))
    (r := 2937) (k := 33312) (K := 33312) rfl rfl rfl rfl
    (fun _ hV hk => r3173_ptr hV hk) h

theorem ev_st_9 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 9) ⟨.store 27, w, p, x⟩) (hat : (code L g).AtD ⟨.store 27, w, p, x⟩ t)
    (hc : kernel.code[3177]? = some ins)
    (hf : Fires 3177 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 9) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3177))
  exact ev_st hpre hg (j := 9) (r := 2937) (src := 2204) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_9 (hpre : Pre P L mem0) (h : RefAt P g (.st 9) ⟨.store 27, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 27, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 9)) d' := by
  rw [nxt_st (j' := 10) rfl, Thread.next_store_27]
  exact st_next hpre (j := 9) (j' := 10) (site' := .store 28)
    (cond := Run.r3178_cond (valueOf ⟨.store 27, w, p, x⟩))
    (facts := Run.r3178_facts1 (valueOf ⟨.store 27, w, p, x⟩))
    (r := 2941) (k := 37376) (K := 37376) rfl rfl rfl rfl
    (fun _ hV hk => r3178_ptr hV hk) h

theorem ev_st_10 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 10) ⟨.store 28, w, p, x⟩) (hat : (code L g).AtD ⟨.store 28, w, p, x⟩ t)
    (hc : kernel.code[3182]? = some ins)
    (hf : Fires 3182 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 10) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3182))
  exact ev_st hpre hg (j := 10) (r := 2941) (src := 2203) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_10 (hpre : Pre P L mem0) (h : RefAt P g (.st 10) ⟨.store 28, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 28, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 10)) d' := by
  rw [nxt_st (j' := 11) rfl, Thread.next_store_28]
  exact st_next hpre (j := 10) (j' := 11) (site' := .store 29)
    (cond := Run.r3183_cond (valueOf ⟨.store 28, w, p, x⟩))
    (facts := Run.r3183_facts1 (valueOf ⟨.store 28, w, p, x⟩))
    (r := 2945) (k := 37408) (K := 37408) rfl rfl rfl rfl
    (fun _ hV hk => r3183_ptr hV hk) h

theorem ev_st_11 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 11) ⟨.store 29, w, p, x⟩) (hat : (code L g).AtD ⟨.store 29, w, p, x⟩ t)
    (hc : kernel.code[3187]? = some ins)
    (hf : Fires 3187 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 11) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3187))
  exact ev_st hpre hg (j := 11) (r := 2945) (src := 2202) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_11 (hpre : Pre P L mem0) (h : RefAt P g (.st 11) ⟨.store 29, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 29, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 11)) d' := by
  rw [nxt_st (j' := 12) rfl, Thread.next_store_29]
  exact st_next hpre (j := 11) (j' := 12) (site' := .store 30)
    (cond := Run.r3188_cond (valueOf ⟨.store 29, w, p, x⟩))
    (facts := Run.r3188_facts1 (valueOf ⟨.store 29, w, p, x⟩))
    (r := 2949) (k := 33536) (K := 33536) rfl rfl rfl rfl
    (fun _ hV hk => r3188_ptr hV hk) h

theorem ev_st_12 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 12) ⟨.store 30, w, p, x⟩) (hat : (code L g).AtD ⟨.store 30, w, p, x⟩ t)
    (hc : kernel.code[3192]? = some ins)
    (hf : Fires 3192 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 12) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3192))
  exact ev_st hpre hg (j := 12) (r := 2949) (src := 2201) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_12 (hpre : Pre P L mem0) (h : RefAt P g (.st 12) ⟨.store 30, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 30, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 12)) d' := by
  rw [nxt_st (j' := 13) rfl, Thread.next_store_30]
  exact st_next hpre (j := 12) (j' := 13) (site' := .store 31)
    (cond := Run.r3193_cond (valueOf ⟨.store 30, w, p, x⟩))
    (facts := Run.r3193_facts1 (valueOf ⟨.store 30, w, p, x⟩))
    (r := 2953) (k := 33568) (K := 33568) rfl rfl rfl rfl
    (fun _ hV hk => r3193_ptr hV hk) h

theorem ev_st_13 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 13) ⟨.store 31, w, p, x⟩) (hat : (code L g).AtD ⟨.store 31, w, p, x⟩ t)
    (hc : kernel.code[3197]? = some ins)
    (hf : Fires 3197 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 13) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3197))
  exact ev_st hpre hg (j := 13) (r := 2953) (src := 2200) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_13 (hpre : Pre P L mem0) (h : RefAt P g (.st 13) ⟨.store 31, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 31, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 13)) d' := by
  rw [nxt_st (j' := 14) rfl, Thread.next_store_31]
  exact st_next hpre (j := 13) (j' := 14) (site' := .store 32)
    (cond := Run.r3198_cond (valueOf ⟨.store 31, w, p, x⟩))
    (facts := Run.r3198_facts1 (valueOf ⟨.store 31, w, p, x⟩))
    (r := 2957) (k := 37632) (K := 37632) rfl rfl rfl rfl
    (fun _ hV hk => r3198_ptr hV hk) h

theorem ev_st_14 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 14) ⟨.store 32, w, p, x⟩) (hat : (code L g).AtD ⟨.store 32, w, p, x⟩ t)
    (hc : kernel.code[3202]? = some ins)
    (hf : Fires 3202 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 14) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3202))
  exact ev_st hpre hg (j := 14) (r := 2957) (src := 2199) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_14 (hpre : Pre P L mem0) (h : RefAt P g (.st 14) ⟨.store 32, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 32, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 14)) d' := by
  rw [nxt_st (j' := 15) rfl, Thread.next_store_32]
  exact st_next hpre (j := 14) (j' := 15) (site' := .store 33)
    (cond := Run.r3203_cond (valueOf ⟨.store 32, w, p, x⟩))
    (facts := Run.r3203_facts1 (valueOf ⟨.store 32, w, p, x⟩))
    (r := 2961) (k := 37664) (K := 37664) rfl rfl rfl rfl
    (fun _ hV hk => r3203_ptr hV hk) h

theorem ev_st_15 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 15) ⟨.store 33, w, p, x⟩) (hat : (code L g).AtD ⟨.store 33, w, p, x⟩ t)
    (hc : kernel.code[3207]? = some ins)
    (hf : Fires 3207 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 15) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3207))
  exact ev_st hpre hg (j := 15) (r := 2961) (src := 2198) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_15 (hpre : Pre P L mem0) (h : RefAt P g (.st 15) ⟨.store 33, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 33, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 15)) d' := by
  rw [nxt_st (j' := 16) rfl, Thread.next_store_33]
  exact st_next hpre (j := 15) (j' := 16) (site' := .store 34)
    (cond := Run.r3208_cond (valueOf ⟨.store 33, w, p, x⟩))
    (facts := Run.r3208_facts1 (valueOf ⟨.store 33, w, p, x⟩))
    (r := 2965) (k := 40960) (K := 40960) rfl rfl rfl rfl
    (fun _ hV hk => r3208_ptr hV hk) h

theorem ev_st_16 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 16) ⟨.store 34, w, p, x⟩) (hat : (code L g).AtD ⟨.store 34, w, p, x⟩ t)
    (hc : kernel.code[3212]? = some ins)
    (hf : Fires 3212 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 16) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3212))
  exact ev_st hpre hg (j := 16) (r := 2965) (src := 2197) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_16 (hpre : Pre P L mem0) (h : RefAt P g (.st 16) ⟨.store 34, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 34, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 16)) d' := by
  rw [nxt_st (j' := 17) rfl, Thread.next_store_34]
  exact st_next hpre (j := 16) (j' := 17) (site' := .store 35)
    (cond := Run.r3213_cond (valueOf ⟨.store 34, w, p, x⟩))
    (facts := Run.r3213_facts1 (valueOf ⟨.store 34, w, p, x⟩))
    (r := 2969) (k := 40992) (K := 40992) rfl rfl rfl rfl
    (fun _ hV hk => r3213_ptr hV hk) h

theorem ev_st_17 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 17) ⟨.store 35, w, p, x⟩) (hat : (code L g).AtD ⟨.store 35, w, p, x⟩ t)
    (hc : kernel.code[3217]? = some ins)
    (hf : Fires 3217 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 17) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3217))
  exact ev_st hpre hg (j := 17) (r := 2969) (src := 2196) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_17 (hpre : Pre P L mem0) (h : RefAt P g (.st 17) ⟨.store 35, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 35, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 17)) d' := by
  rw [nxt_st (j' := 18) rfl, Thread.next_store_35]
  exact st_next hpre (j := 17) (j' := 18) (site' := .store 36)
    (cond := Run.r3218_cond (valueOf ⟨.store 35, w, p, x⟩))
    (facts := Run.r3218_facts1 (valueOf ⟨.store 35, w, p, x⟩))
    (r := 2973) (k := 45056) (K := 45056) rfl rfl rfl rfl
    (fun _ hV hk => r3218_ptr hV hk) h

theorem ev_st_18 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 18) ⟨.store 36, w, p, x⟩) (hat : (code L g).AtD ⟨.store 36, w, p, x⟩ t)
    (hc : kernel.code[3222]? = some ins)
    (hf : Fires 3222 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 18) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3222))
  exact ev_st hpre hg (j := 18) (r := 2973) (src := 2195) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_18 (hpre : Pre P L mem0) (h : RefAt P g (.st 18) ⟨.store 36, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 36, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 18)) d' := by
  rw [nxt_st (j' := 19) rfl, Thread.next_store_36]
  exact st_next hpre (j := 18) (j' := 19) (site' := .store 37)
    (cond := Run.r3223_cond (valueOf ⟨.store 36, w, p, x⟩))
    (facts := Run.r3223_facts1 (valueOf ⟨.store 36, w, p, x⟩))
    (r := 2977) (k := 45088) (K := 45088) rfl rfl rfl rfl
    (fun _ hV hk => r3223_ptr hV hk) h

theorem ev_st_19 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 19) ⟨.store 37, w, p, x⟩) (hat : (code L g).AtD ⟨.store 37, w, p, x⟩ t)
    (hc : kernel.code[3227]? = some ins)
    (hf : Fires 3227 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 19) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3227))
  exact ev_st hpre hg (j := 19) (r := 2977) (src := 2194) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_19 (hpre : Pre P L mem0) (h : RefAt P g (.st 19) ⟨.store 37, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 37, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 19)) d' := by
  rw [nxt_st (j' := 20) rfl, Thread.next_store_37]
  exact st_next hpre (j := 19) (j' := 20) (site' := .store 38)
    (cond := Run.r3228_cond (valueOf ⟨.store 37, w, p, x⟩))
    (facts := Run.r3228_facts1 (valueOf ⟨.store 37, w, p, x⟩))
    (r := 2981) (k := 41216) (K := 41216) rfl rfl rfl rfl
    (fun _ hV hk => r3228_ptr hV hk) h

theorem ev_st_20 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 20) ⟨.store 38, w, p, x⟩) (hat : (code L g).AtD ⟨.store 38, w, p, x⟩ t)
    (hc : kernel.code[3232]? = some ins)
    (hf : Fires 3232 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 20) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3232))
  exact ev_st hpre hg (j := 20) (r := 2981) (src := 2193) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_20 (hpre : Pre P L mem0) (h : RefAt P g (.st 20) ⟨.store 38, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 38, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 20)) d' := by
  rw [nxt_st (j' := 21) rfl, Thread.next_store_38]
  exact st_next hpre (j := 20) (j' := 21) (site' := .store 39)
    (cond := Run.r3233_cond (valueOf ⟨.store 38, w, p, x⟩))
    (facts := Run.r3233_facts1 (valueOf ⟨.store 38, w, p, x⟩))
    (r := 2985) (k := 41248) (K := 41248) rfl rfl rfl rfl
    (fun _ hV hk => r3233_ptr hV hk) h

theorem ev_st_21 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 21) ⟨.store 39, w, p, x⟩) (hat : (code L g).AtD ⟨.store 39, w, p, x⟩ t)
    (hc : kernel.code[3237]? = some ins)
    (hf : Fires 3237 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 21) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3237))
  exact ev_st hpre hg (j := 21) (r := 2985) (src := 2192) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_21 (hpre : Pre P L mem0) (h : RefAt P g (.st 21) ⟨.store 39, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 39, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 21)) d' := by
  rw [nxt_st (j' := 22) rfl, Thread.next_store_39]
  exact st_next hpre (j := 21) (j' := 22) (site' := .store 40)
    (cond := Run.r3238_cond (valueOf ⟨.store 39, w, p, x⟩))
    (facts := Run.r3238_facts1 (valueOf ⟨.store 39, w, p, x⟩))
    (r := 2989) (k := 45312) (K := 45312) rfl rfl rfl rfl
    (fun _ hV hk => r3238_ptr hV hk) h

theorem ev_st_22 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 22) ⟨.store 40, w, p, x⟩) (hat : (code L g).AtD ⟨.store 40, w, p, x⟩ t)
    (hc : kernel.code[3242]? = some ins)
    (hf : Fires 3242 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 22) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3242))
  exact ev_st hpre hg (j := 22) (r := 2989) (src := 2191) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_22 (hpre : Pre P L mem0) (h : RefAt P g (.st 22) ⟨.store 40, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 40, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 22)) d' := by
  rw [nxt_st (j' := 23) rfl, Thread.next_store_40]
  exact st_next hpre (j := 22) (j' := 23) (site' := .store 41)
    (cond := Run.r3243_cond (valueOf ⟨.store 40, w, p, x⟩))
    (facts := Run.r3243_facts1 (valueOf ⟨.store 40, w, p, x⟩))
    (r := 2993) (k := 45344) (K := 45344) rfl rfl rfl rfl
    (fun _ hV hk => r3243_ptr hV hk) h

theorem ev_st_23 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 23) ⟨.store 41, w, p, x⟩) (hat : (code L g).AtD ⟨.store 41, w, p, x⟩ t)
    (hc : kernel.code[3247]? = some ins)
    (hf : Fires 3247 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 23) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3247))
  exact ev_st hpre hg (j := 23) (r := 2993) (src := 2190) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_23 (hpre : Pre P L mem0) (h : RefAt P g (.st 23) ⟨.store 41, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 41, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 23)) d' := by
  rw [nxt_st (j' := 24) rfl, Thread.next_store_41]
  exact st_next hpre (j := 23) (j' := 24) (site' := .store 42)
    (cond := Run.r3248_cond (valueOf ⟨.store 41, w, p, x⟩))
    (facts := Run.r3248_facts1 (valueOf ⟨.store 41, w, p, x⟩))
    (r := 2997) (k := 41472) (K := 41472) rfl rfl rfl rfl
    (fun _ hV hk => r3248_ptr hV hk) h

theorem ev_st_24 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 24) ⟨.store 42, w, p, x⟩) (hat : (code L g).AtD ⟨.store 42, w, p, x⟩ t)
    (hc : kernel.code[3252]? = some ins)
    (hf : Fires 3252 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 24) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3252))
  exact ev_st hpre hg (j := 24) (r := 2997) (src := 2189) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_24 (hpre : Pre P L mem0) (h : RefAt P g (.st 24) ⟨.store 42, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 42, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 24)) d' := by
  rw [nxt_st (j' := 25) rfl, Thread.next_store_42]
  exact st_next hpre (j := 24) (j' := 25) (site' := .store 43)
    (cond := Run.r3253_cond (valueOf ⟨.store 42, w, p, x⟩))
    (facts := Run.r3253_facts1 (valueOf ⟨.store 42, w, p, x⟩))
    (r := 3001) (k := 41504) (K := 41504) rfl rfl rfl rfl
    (fun _ hV hk => r3253_ptr hV hk) h

theorem ev_st_25 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 25) ⟨.store 43, w, p, x⟩) (hat : (code L g).AtD ⟨.store 43, w, p, x⟩ t)
    (hc : kernel.code[3257]? = some ins)
    (hf : Fires 3257 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 25) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3257))
  exact ev_st hpre hg (j := 25) (r := 3001) (src := 2188) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_25 (hpre : Pre P L mem0) (h : RefAt P g (.st 25) ⟨.store 43, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 43, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 25)) d' := by
  rw [nxt_st (j' := 26) rfl, Thread.next_store_43]
  exact st_next hpre (j := 25) (j' := 26) (site' := .store 44)
    (cond := Run.r3258_cond (valueOf ⟨.store 43, w, p, x⟩))
    (facts := Run.r3258_facts1 (valueOf ⟨.store 43, w, p, x⟩))
    (r := 3005) (k := 45568) (K := 45568) rfl rfl rfl rfl
    (fun _ hV hk => r3258_ptr hV hk) h

theorem ev_st_26 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 26) ⟨.store 44, w, p, x⟩) (hat : (code L g).AtD ⟨.store 44, w, p, x⟩ t)
    (hc : kernel.code[3262]? = some ins)
    (hf : Fires 3262 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 26) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3262))
  exact ev_st hpre hg (j := 26) (r := 3005) (src := 2187) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_26 (hpre : Pre P L mem0) (h : RefAt P g (.st 26) ⟨.store 44, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 44, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 26)) d' := by
  rw [nxt_st (j' := 27) rfl, Thread.next_store_44]
  exact st_next hpre (j := 26) (j' := 27) (site' := .store 45)
    (cond := Run.r3263_cond (valueOf ⟨.store 44, w, p, x⟩))
    (facts := Run.r3263_facts1 (valueOf ⟨.store 44, w, p, x⟩))
    (r := 3009) (k := 45600) (K := 45600) rfl rfl rfl rfl
    (fun _ hV hk => r3263_ptr hV hk) h

theorem ev_st_27 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 27) ⟨.store 45, w, p, x⟩) (hat : (code L g).AtD ⟨.store 45, w, p, x⟩ t)
    (hc : kernel.code[3267]? = some ins)
    (hf : Fires 3267 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 27) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3267))
  exact ev_st hpre hg (j := 27) (r := 3009) (src := 2186) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_27 (hpre : Pre P L mem0) (h : RefAt P g (.st 27) ⟨.store 45, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 45, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 27)) d' := by
  rw [nxt_st (j' := 28) rfl, Thread.next_store_45]
  exact st_next hpre (j := 27) (j' := 28) (site' := .store 46)
    (cond := Run.r3268_cond (valueOf ⟨.store 45, w, p, x⟩))
    (facts := Run.r3268_facts1 (valueOf ⟨.store 45, w, p, x⟩))
    (r := 3013) (k := 41728) (K := 41728) rfl rfl rfl rfl
    (fun _ hV hk => r3268_ptr hV hk) h

theorem ev_st_28 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 28) ⟨.store 46, w, p, x⟩) (hat : (code L g).AtD ⟨.store 46, w, p, x⟩ t)
    (hc : kernel.code[3272]? = some ins)
    (hf : Fires 3272 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 28) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3272))
  exact ev_st hpre hg (j := 28) (r := 3013) (src := 2185) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_28 (hpre : Pre P L mem0) (h : RefAt P g (.st 28) ⟨.store 46, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 46, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 28)) d' := by
  rw [nxt_st (j' := 29) rfl, Thread.next_store_46]
  exact st_next hpre (j := 28) (j' := 29) (site' := .store 47)
    (cond := Run.r3273_cond (valueOf ⟨.store 46, w, p, x⟩))
    (facts := Run.r3273_facts1 (valueOf ⟨.store 46, w, p, x⟩))
    (r := 3017) (k := 41760) (K := 41760) rfl rfl rfl rfl
    (fun _ hV hk => r3273_ptr hV hk) h

theorem ev_st_29 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 29) ⟨.store 47, w, p, x⟩) (hat : (code L g).AtD ⟨.store 47, w, p, x⟩ t)
    (hc : kernel.code[3277]? = some ins)
    (hf : Fires 3277 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 29) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3277))
  exact ev_st hpre hg (j := 29) (r := 3017) (src := 2184) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_29 (hpre : Pre P L mem0) (h : RefAt P g (.st 29) ⟨.store 47, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 47, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 29)) d' := by
  rw [nxt_st (j' := 30) rfl, Thread.next_store_47]
  exact st_next hpre (j := 29) (j' := 30) (site' := .store 48)
    (cond := Run.r3278_cond (valueOf ⟨.store 47, w, p, x⟩))
    (facts := Run.r3278_facts1 (valueOf ⟨.store 47, w, p, x⟩))
    (r := 3021) (k := 45824) (K := 45824) rfl rfl rfl rfl
    (fun _ hV hk => r3278_ptr hV hk) h

theorem ev_st_30 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 30) ⟨.store 48, w, p, x⟩) (hat : (code L g).AtD ⟨.store 48, w, p, x⟩ t)
    (hc : kernel.code[3282]? = some ins)
    (hf : Fires 3282 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 30) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3282))
  exact ev_st hpre hg (j := 30) (r := 3021) (src := 2183) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_30 (hpre : Pre P L mem0) (h : RefAt P g (.st 30) ⟨.store 48, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 48, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 30)) d' := by
  rw [nxt_st (j' := 31) rfl, Thread.next_store_48]
  exact st_next hpre (j := 30) (j' := 31) (site' := .store 49)
    (cond := Run.r3283_cond (valueOf ⟨.store 48, w, p, x⟩))
    (facts := Run.r3283_facts1 (valueOf ⟨.store 48, w, p, x⟩))
    (r := 3025) (k := 45856) (K := 45856) rfl rfl rfl rfl
    (fun _ hV hk => r3283_ptr hV hk) h

theorem ev_st_31 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 31) ⟨.store 49, w, p, x⟩) (hat : (code L g).AtD ⟨.store 49, w, p, x⟩ t)
    (hc : kernel.code[3287]? = some ins)
    (hf : Fires 3287 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 31) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3287))
  exact ev_st hpre hg (j := 31) (r := 3025) (src := 2182) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_31 (hpre : Pre P L mem0) (h : RefAt P g (.st 31) ⟨.store 49, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 49, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 31)) d' := by
  rw [nxt_st (j' := 32) rfl, Thread.next_store_49]
  exact st_next hpre (j := 31) (j' := 32) (site' := .store 50)
    (cond := Run.r3288_cond (valueOf ⟨.store 49, w, p, x⟩))
    (facts := Run.r3288_facts1 (valueOf ⟨.store 49, w, p, x⟩))
    (r := 3029) (k := 49152) (K := 49152) rfl rfl rfl rfl
    (fun _ hV hk => r3288_ptr hV hk) h

theorem ev_st_32 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 32) ⟨.store 50, w, p, x⟩) (hat : (code L g).AtD ⟨.store 50, w, p, x⟩ t)
    (hc : kernel.code[3292]? = some ins)
    (hf : Fires 3292 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 32) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3292))
  exact ev_st hpre hg (j := 32) (r := 3029) (src := 2181) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_32 (hpre : Pre P L mem0) (h : RefAt P g (.st 32) ⟨.store 50, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 50, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 32)) d' := by
  rw [nxt_st (j' := 33) rfl, Thread.next_store_50]
  exact st_next hpre (j := 32) (j' := 33) (site' := .store 51)
    (cond := Run.r3293_cond (valueOf ⟨.store 50, w, p, x⟩))
    (facts := Run.r3293_facts1 (valueOf ⟨.store 50, w, p, x⟩))
    (r := 3033) (k := 49184) (K := 49184) rfl rfl rfl rfl
    (fun _ hV hk => r3293_ptr hV hk) h

theorem ev_st_33 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 33) ⟨.store 51, w, p, x⟩) (hat : (code L g).AtD ⟨.store 51, w, p, x⟩ t)
    (hc : kernel.code[3297]? = some ins)
    (hf : Fires 3297 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 33) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3297))
  exact ev_st hpre hg (j := 33) (r := 3033) (src := 2180) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_33 (hpre : Pre P L mem0) (h : RefAt P g (.st 33) ⟨.store 51, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 51, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 33)) d' := by
  rw [nxt_st (j' := 34) rfl, Thread.next_store_51]
  exact st_next hpre (j := 33) (j' := 34) (site' := .store 52)
    (cond := Run.r3298_cond (valueOf ⟨.store 51, w, p, x⟩))
    (facts := Run.r3298_facts1 (valueOf ⟨.store 51, w, p, x⟩))
    (r := 3037) (k := 53248) (K := 53248) rfl rfl rfl rfl
    (fun _ hV hk => r3298_ptr hV hk) h

theorem ev_st_34 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 34) ⟨.store 52, w, p, x⟩) (hat : (code L g).AtD ⟨.store 52, w, p, x⟩ t)
    (hc : kernel.code[3302]? = some ins)
    (hf : Fires 3302 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 34) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3302))
  exact ev_st hpre hg (j := 34) (r := 3037) (src := 2179) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_34 (hpre : Pre P L mem0) (h : RefAt P g (.st 34) ⟨.store 52, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 52, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 34)) d' := by
  rw [nxt_st (j' := 35) rfl, Thread.next_store_52]
  exact st_next hpre (j := 34) (j' := 35) (site' := .store 53)
    (cond := Run.r3303_cond (valueOf ⟨.store 52, w, p, x⟩))
    (facts := Run.r3303_facts1 (valueOf ⟨.store 52, w, p, x⟩))
    (r := 3041) (k := 53280) (K := 53280) rfl rfl rfl rfl
    (fun _ hV hk => r3303_ptr hV hk) h

theorem ev_st_35 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 35) ⟨.store 53, w, p, x⟩) (hat : (code L g).AtD ⟨.store 53, w, p, x⟩ t)
    (hc : kernel.code[3307]? = some ins)
    (hf : Fires 3307 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 35) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3307))
  exact ev_st hpre hg (j := 35) (r := 3041) (src := 2178) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_35 (hpre : Pre P L mem0) (h : RefAt P g (.st 35) ⟨.store 53, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 53, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 35)) d' := by
  rw [nxt_st (j' := 36) rfl, Thread.next_store_53]
  exact st_next hpre (j := 35) (j' := 36) (site' := .store 54)
    (cond := Run.r3308_cond (valueOf ⟨.store 53, w, p, x⟩))
    (facts := Run.r3308_facts1 (valueOf ⟨.store 53, w, p, x⟩))
    (r := 3045) (k := 49408) (K := 49408) rfl rfl rfl rfl
    (fun _ hV hk => r3308_ptr hV hk) h

theorem ev_st_36 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 36) ⟨.store 54, w, p, x⟩) (hat : (code L g).AtD ⟨.store 54, w, p, x⟩ t)
    (hc : kernel.code[3312]? = some ins)
    (hf : Fires 3312 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 36) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3312))
  exact ev_st hpre hg (j := 36) (r := 3045) (src := 2177) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_36 (hpre : Pre P L mem0) (h : RefAt P g (.st 36) ⟨.store 54, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 54, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 36)) d' := by
  rw [nxt_st (j' := 37) rfl, Thread.next_store_54]
  exact st_next hpre (j := 36) (j' := 37) (site' := .store 55)
    (cond := Run.r3313_cond (valueOf ⟨.store 54, w, p, x⟩))
    (facts := Run.r3313_facts1 (valueOf ⟨.store 54, w, p, x⟩))
    (r := 3049) (k := 49440) (K := 49440) rfl rfl rfl rfl
    (fun _ hV hk => r3313_ptr hV hk) h

theorem ev_st_37 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 37) ⟨.store 55, w, p, x⟩) (hat : (code L g).AtD ⟨.store 55, w, p, x⟩ t)
    (hc : kernel.code[3317]? = some ins)
    (hf : Fires 3317 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 37) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3317))
  exact ev_st hpre hg (j := 37) (r := 3049) (src := 2176) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_37 (hpre : Pre P L mem0) (h : RefAt P g (.st 37) ⟨.store 55, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 55, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 37)) d' := by
  rw [nxt_st (j' := 38) rfl, Thread.next_store_55]
  exact st_next hpre (j := 37) (j' := 38) (site' := .store 56)
    (cond := Run.r3318_cond (valueOf ⟨.store 55, w, p, x⟩))
    (facts := Run.r3318_facts1 (valueOf ⟨.store 55, w, p, x⟩))
    (r := 3053) (k := 53504) (K := 53504) rfl rfl rfl rfl
    (fun _ hV hk => r3318_ptr hV hk) h

theorem ev_st_38 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 38) ⟨.store 56, w, p, x⟩) (hat : (code L g).AtD ⟨.store 56, w, p, x⟩ t)
    (hc : kernel.code[3322]? = some ins)
    (hf : Fires 3322 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 38) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3322))
  exact ev_st hpre hg (j := 38) (r := 3053) (src := 2175) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_38 (hpre : Pre P L mem0) (h : RefAt P g (.st 38) ⟨.store 56, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 56, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 38)) d' := by
  rw [nxt_st (j' := 39) rfl, Thread.next_store_56]
  exact st_next hpre (j := 38) (j' := 39) (site' := .store 57)
    (cond := Run.r3323_cond (valueOf ⟨.store 56, w, p, x⟩))
    (facts := Run.r3323_facts1 (valueOf ⟨.store 56, w, p, x⟩))
    (r := 3057) (k := 53536) (K := 53536) rfl rfl rfl rfl
    (fun _ hV hk => r3323_ptr hV hk) h

theorem ev_st_39 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 39) ⟨.store 57, w, p, x⟩) (hat : (code L g).AtD ⟨.store 57, w, p, x⟩ t)
    (hc : kernel.code[3327]? = some ins)
    (hf : Fires 3327 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 39) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3327))
  exact ev_st hpre hg (j := 39) (r := 3057) (src := 2174) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_39 (hpre : Pre P L mem0) (h : RefAt P g (.st 39) ⟨.store 57, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 57, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 39)) d' := by
  rw [nxt_st (j' := 40) rfl, Thread.next_store_57]
  exact st_next hpre (j := 39) (j' := 40) (site' := .store 58)
    (cond := Run.r3328_cond (valueOf ⟨.store 57, w, p, x⟩))
    (facts := Run.r3328_facts1 (valueOf ⟨.store 57, w, p, x⟩))
    (r := 3061) (k := 49664) (K := 49664) rfl rfl rfl rfl
    (fun _ hV hk => r3328_ptr hV hk) h

theorem ev_st_40 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 40) ⟨.store 58, w, p, x⟩) (hat : (code L g).AtD ⟨.store 58, w, p, x⟩ t)
    (hc : kernel.code[3332]? = some ins)
    (hf : Fires 3332 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 40) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3332))
  exact ev_st hpre hg (j := 40) (r := 3061) (src := 2173) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_40 (hpre : Pre P L mem0) (h : RefAt P g (.st 40) ⟨.store 58, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 58, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 40)) d' := by
  rw [nxt_st (j' := 41) rfl, Thread.next_store_58]
  exact st_next hpre (j := 40) (j' := 41) (site' := .store 59)
    (cond := Run.r3333_cond (valueOf ⟨.store 58, w, p, x⟩))
    (facts := Run.r3333_facts1 (valueOf ⟨.store 58, w, p, x⟩))
    (r := 3065) (k := 49696) (K := 49696) rfl rfl rfl rfl
    (fun _ hV hk => r3333_ptr hV hk) h

theorem ev_st_41 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 41) ⟨.store 59, w, p, x⟩) (hat : (code L g).AtD ⟨.store 59, w, p, x⟩ t)
    (hc : kernel.code[3337]? = some ins)
    (hf : Fires 3337 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 41) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3337))
  exact ev_st hpre hg (j := 41) (r := 3065) (src := 2172) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_41 (hpre : Pre P L mem0) (h : RefAt P g (.st 41) ⟨.store 59, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 59, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 41)) d' := by
  rw [nxt_st (j' := 42) rfl, Thread.next_store_59]
  exact st_next hpre (j := 41) (j' := 42) (site' := .store 60)
    (cond := Run.r3338_cond (valueOf ⟨.store 59, w, p, x⟩))
    (facts := Run.r3338_facts1 (valueOf ⟨.store 59, w, p, x⟩))
    (r := 3069) (k := 53760) (K := 53760) rfl rfl rfl rfl
    (fun _ hV hk => r3338_ptr hV hk) h

theorem ev_st_42 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 42) ⟨.store 60, w, p, x⟩) (hat : (code L g).AtD ⟨.store 60, w, p, x⟩ t)
    (hc : kernel.code[3342]? = some ins)
    (hf : Fires 3342 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 42) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3342))
  exact ev_st hpre hg (j := 42) (r := 3069) (src := 2171) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_42 (hpre : Pre P L mem0) (h : RefAt P g (.st 42) ⟨.store 60, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 60, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 42)) d' := by
  rw [nxt_st (j' := 43) rfl, Thread.next_store_60]
  exact st_next hpre (j := 42) (j' := 43) (site' := .store 61)
    (cond := Run.r3343_cond (valueOf ⟨.store 60, w, p, x⟩))
    (facts := Run.r3343_facts1 (valueOf ⟨.store 60, w, p, x⟩))
    (r := 3073) (k := 53792) (K := 53792) rfl rfl rfl rfl
    (fun _ hV hk => r3343_ptr hV hk) h

theorem ev_st_43 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 43) ⟨.store 61, w, p, x⟩) (hat : (code L g).AtD ⟨.store 61, w, p, x⟩ t)
    (hc : kernel.code[3347]? = some ins)
    (hf : Fires 3347 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 43) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3347))
  exact ev_st hpre hg (j := 43) (r := 3073) (src := 2170) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_43 (hpre : Pre P L mem0) (h : RefAt P g (.st 43) ⟨.store 61, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 61, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 43)) d' := by
  rw [nxt_st (j' := 44) rfl, Thread.next_store_61]
  exact st_next hpre (j := 43) (j' := 44) (site' := .store 62)
    (cond := Run.r3348_cond (valueOf ⟨.store 61, w, p, x⟩))
    (facts := Run.r3348_facts1 (valueOf ⟨.store 61, w, p, x⟩))
    (r := 3077) (k := 49920) (K := 49920) rfl rfl rfl rfl
    (fun _ hV hk => r3348_ptr hV hk) h

theorem ev_st_44 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 44) ⟨.store 62, w, p, x⟩) (hat : (code L g).AtD ⟨.store 62, w, p, x⟩ t)
    (hc : kernel.code[3352]? = some ins)
    (hf : Fires 3352 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 44) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3352))
  exact ev_st hpre hg (j := 44) (r := 3077) (src := 2169) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_44 (hpre : Pre P L mem0) (h : RefAt P g (.st 44) ⟨.store 62, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 62, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 44)) d' := by
  rw [nxt_st (j' := 45) rfl, Thread.next_store_62]
  exact st_next hpre (j := 44) (j' := 45) (site' := .store 63)
    (cond := Run.r3353_cond (valueOf ⟨.store 62, w, p, x⟩))
    (facts := Run.r3353_facts1 (valueOf ⟨.store 62, w, p, x⟩))
    (r := 3081) (k := 49952) (K := 49952) rfl rfl rfl rfl
    (fun _ hV hk => r3353_ptr hV hk) h

theorem ev_st_45 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 45) ⟨.store 63, w, p, x⟩) (hat : (code L g).AtD ⟨.store 63, w, p, x⟩ t)
    (hc : kernel.code[3357]? = some ins)
    (hf : Fires 3357 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 45) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3357))
  exact ev_st hpre hg (j := 45) (r := 3081) (src := 2168) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_45 (hpre : Pre P L mem0) (h : RefAt P g (.st 45) ⟨.store 63, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 63, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 45)) d' := by
  rw [nxt_st (j' := 46) rfl, Thread.next_store_63]
  exact st_next hpre (j := 45) (j' := 46) (site' := .store 64)
    (cond := Run.r3358_cond (valueOf ⟨.store 63, w, p, x⟩))
    (facts := Run.r3358_facts1 (valueOf ⟨.store 63, w, p, x⟩))
    (r := 3085) (k := 54016) (K := 54016) rfl rfl rfl rfl
    (fun _ hV hk => r3358_ptr hV hk) h

theorem ev_st_46 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 46) ⟨.store 64, w, p, x⟩) (hat : (code L g).AtD ⟨.store 64, w, p, x⟩ t)
    (hc : kernel.code[3362]? = some ins)
    (hf : Fires 3362 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 46) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3362))
  exact ev_st hpre hg (j := 46) (r := 3085) (src := 2167) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_46 (hpre : Pre P L mem0) (h : RefAt P g (.st 46) ⟨.store 64, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 64, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 46)) d' := by
  rw [nxt_st (j' := 47) rfl, Thread.next_store_64]
  exact st_next hpre (j := 46) (j' := 47) (site' := .store 65)
    (cond := Run.r3363_cond (valueOf ⟨.store 64, w, p, x⟩))
    (facts := Run.r3363_facts1 (valueOf ⟨.store 64, w, p, x⟩))
    (r := 3089) (k := 54048) (K := 54048) rfl rfl rfl rfl
    (fun _ hV hk => r3363_ptr hV hk) h

theorem ev_st_47 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 47) ⟨.store 65, w, p, x⟩) (hat : (code L g).AtD ⟨.store 65, w, p, x⟩ t)
    (hc : kernel.code[3367]? = some ins)
    (hf : Fires 3367 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 47) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3367))
  exact ev_st hpre hg (j := 47) (r := 3089) (src := 2166) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_47 (hpre : Pre P L mem0) (h : RefAt P g (.st 47) ⟨.store 65, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 65, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 47)) d' := by
  rw [nxt_st (j' := 48) rfl, Thread.next_store_65]
  exact st_next hpre (j := 47) (j' := 48) (site' := .store 66)
    (cond := Run.r3368_cond (valueOf ⟨.store 65, w, p, x⟩))
    (facts := Run.r3368_facts1 (valueOf ⟨.store 65, w, p, x⟩))
    (r := 3093) (k := 57344) (K := 57344) rfl rfl rfl rfl
    (fun _ hV hk => r3368_ptr hV hk) h

theorem ev_st_48 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 48) ⟨.store 66, w, p, x⟩) (hat : (code L g).AtD ⟨.store 66, w, p, x⟩ t)
    (hc : kernel.code[3372]? = some ins)
    (hf : Fires 3372 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 48) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3372))
  exact ev_st hpre hg (j := 48) (r := 3093) (src := 2165) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_48 (hpre : Pre P L mem0) (h : RefAt P g (.st 48) ⟨.store 66, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 66, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 48)) d' := by
  rw [nxt_st (j' := 49) rfl, Thread.next_store_66]
  exact st_next hpre (j := 48) (j' := 49) (site' := .store 67)
    (cond := Run.r3373_cond (valueOf ⟨.store 66, w, p, x⟩))
    (facts := Run.r3373_facts1 (valueOf ⟨.store 66, w, p, x⟩))
    (r := 3097) (k := 57376) (K := 57376) rfl rfl rfl rfl
    (fun _ hV hk => r3373_ptr hV hk) h

theorem ev_st_49 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 49) ⟨.store 67, w, p, x⟩) (hat : (code L g).AtD ⟨.store 67, w, p, x⟩ t)
    (hc : kernel.code[3377]? = some ins)
    (hf : Fires 3377 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 49) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3377))
  exact ev_st hpre hg (j := 49) (r := 3097) (src := 2164) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_49 (hpre : Pre P L mem0) (h : RefAt P g (.st 49) ⟨.store 67, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 67, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 49)) d' := by
  rw [nxt_st (j' := 50) rfl, Thread.next_store_67]
  exact st_next hpre (j := 49) (j' := 50) (site' := .store 68)
    (cond := Run.r3378_cond (valueOf ⟨.store 67, w, p, x⟩))
    (facts := Run.r3378_facts1 (valueOf ⟨.store 67, w, p, x⟩))
    (r := 3101) (k := 61440) (K := 61440) rfl rfl rfl rfl
    (fun _ hV hk => r3378_ptr hV hk) h

theorem ev_st_50 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 50) ⟨.store 68, w, p, x⟩) (hat : (code L g).AtD ⟨.store 68, w, p, x⟩ t)
    (hc : kernel.code[3382]? = some ins)
    (hf : Fires 3382 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 50) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3382))
  exact ev_st hpre hg (j := 50) (r := 3101) (src := 2163) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_50 (hpre : Pre P L mem0) (h : RefAt P g (.st 50) ⟨.store 68, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 68, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 50)) d' := by
  rw [nxt_st (j' := 51) rfl, Thread.next_store_68]
  exact st_next hpre (j := 50) (j' := 51) (site' := .store 69)
    (cond := Run.r3383_cond (valueOf ⟨.store 68, w, p, x⟩))
    (facts := Run.r3383_facts1 (valueOf ⟨.store 68, w, p, x⟩))
    (r := 3105) (k := 61472) (K := 61472) rfl rfl rfl rfl
    (fun _ hV hk => r3383_ptr hV hk) h

theorem ev_st_51 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 51) ⟨.store 69, w, p, x⟩) (hat : (code L g).AtD ⟨.store 69, w, p, x⟩ t)
    (hc : kernel.code[3387]? = some ins)
    (hf : Fires 3387 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 51) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3387))
  exact ev_st hpre hg (j := 51) (r := 3105) (src := 2162) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_51 (hpre : Pre P L mem0) (h : RefAt P g (.st 51) ⟨.store 69, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 69, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 51)) d' := by
  rw [nxt_st (j' := 52) rfl, Thread.next_store_69]
  exact st_next hpre (j := 51) (j' := 52) (site' := .store 70)
    (cond := Run.r3388_cond (valueOf ⟨.store 69, w, p, x⟩))
    (facts := Run.r3388_facts1 (valueOf ⟨.store 69, w, p, x⟩))
    (r := 3109) (k := 57600) (K := 57600) rfl rfl rfl rfl
    (fun _ hV hk => r3388_ptr hV hk) h

theorem ev_st_52 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 52) ⟨.store 70, w, p, x⟩) (hat : (code L g).AtD ⟨.store 70, w, p, x⟩ t)
    (hc : kernel.code[3392]? = some ins)
    (hf : Fires 3392 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 52) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3392))
  exact ev_st hpre hg (j := 52) (r := 3109) (src := 2161) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_52 (hpre : Pre P L mem0) (h : RefAt P g (.st 52) ⟨.store 70, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 70, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 52)) d' := by
  rw [nxt_st (j' := 53) rfl, Thread.next_store_70]
  exact st_next hpre (j := 52) (j' := 53) (site' := .store 71)
    (cond := Run.r3393_cond (valueOf ⟨.store 70, w, p, x⟩))
    (facts := Run.r3393_facts1 (valueOf ⟨.store 70, w, p, x⟩))
    (r := 3113) (k := 57632) (K := 57632) rfl rfl rfl rfl
    (fun _ hV hk => r3393_ptr hV hk) h

theorem ev_st_53 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 53) ⟨.store 71, w, p, x⟩) (hat : (code L g).AtD ⟨.store 71, w, p, x⟩ t)
    (hc : kernel.code[3397]? = some ins)
    (hf : Fires 3397 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 53) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3397))
  exact ev_st hpre hg (j := 53) (r := 3113) (src := 2160) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_53 (hpre : Pre P L mem0) (h : RefAt P g (.st 53) ⟨.store 71, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 71, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 53)) d' := by
  rw [nxt_st (j' := 54) rfl, Thread.next_store_71]
  exact st_next hpre (j := 53) (j' := 54) (site' := .store 72)
    (cond := Run.r3398_cond (valueOf ⟨.store 71, w, p, x⟩))
    (facts := Run.r3398_facts1 (valueOf ⟨.store 71, w, p, x⟩))
    (r := 3117) (k := 61696) (K := 61696) rfl rfl rfl rfl
    (fun _ hV hk => r3398_ptr hV hk) h

theorem ev_st_54 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 54) ⟨.store 72, w, p, x⟩) (hat : (code L g).AtD ⟨.store 72, w, p, x⟩ t)
    (hc : kernel.code[3402]? = some ins)
    (hf : Fires 3402 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 54) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3402))
  exact ev_st hpre hg (j := 54) (r := 3117) (src := 2159) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_54 (hpre : Pre P L mem0) (h : RefAt P g (.st 54) ⟨.store 72, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 72, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 54)) d' := by
  rw [nxt_st (j' := 55) rfl, Thread.next_store_72]
  exact st_next hpre (j := 54) (j' := 55) (site' := .store 73)
    (cond := Run.r3403_cond (valueOf ⟨.store 72, w, p, x⟩))
    (facts := Run.r3403_facts1 (valueOf ⟨.store 72, w, p, x⟩))
    (r := 3121) (k := 61728) (K := 61728) rfl rfl rfl rfl
    (fun _ hV hk => r3403_ptr hV hk) h

theorem ev_st_55 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 55) ⟨.store 73, w, p, x⟩) (hat : (code L g).AtD ⟨.store 73, w, p, x⟩ t)
    (hc : kernel.code[3407]? = some ins)
    (hf : Fires 3407 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 55) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3407))
  exact ev_st hpre hg (j := 55) (r := 3121) (src := 2158) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_55 (hpre : Pre P L mem0) (h : RefAt P g (.st 55) ⟨.store 73, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 73, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 55)) d' := by
  rw [nxt_st (j' := 56) rfl, Thread.next_store_73]
  exact st_next hpre (j := 55) (j' := 56) (site' := .store 74)
    (cond := Run.r3408_cond (valueOf ⟨.store 73, w, p, x⟩))
    (facts := Run.r3408_facts1 (valueOf ⟨.store 73, w, p, x⟩))
    (r := 3125) (k := 57856) (K := 57856) rfl rfl rfl rfl
    (fun _ hV hk => r3408_ptr hV hk) h

theorem ev_st_56 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 56) ⟨.store 74, w, p, x⟩) (hat : (code L g).AtD ⟨.store 74, w, p, x⟩ t)
    (hc : kernel.code[3412]? = some ins)
    (hf : Fires 3412 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 56) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3412))
  exact ev_st hpre hg (j := 56) (r := 3125) (src := 2157) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_56 (hpre : Pre P L mem0) (h : RefAt P g (.st 56) ⟨.store 74, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 74, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 56)) d' := by
  rw [nxt_st (j' := 57) rfl, Thread.next_store_74]
  exact st_next hpre (j := 56) (j' := 57) (site' := .store 75)
    (cond := Run.r3413_cond (valueOf ⟨.store 74, w, p, x⟩))
    (facts := Run.r3413_facts1 (valueOf ⟨.store 74, w, p, x⟩))
    (r := 3129) (k := 57888) (K := 57888) rfl rfl rfl rfl
    (fun _ hV hk => r3413_ptr hV hk) h

theorem ev_st_57 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 57) ⟨.store 75, w, p, x⟩) (hat : (code L g).AtD ⟨.store 75, w, p, x⟩ t)
    (hc : kernel.code[3417]? = some ins)
    (hf : Fires 3417 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 57) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3417))
  exact ev_st hpre hg (j := 57) (r := 3129) (src := 2156) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_57 (hpre : Pre P L mem0) (h : RefAt P g (.st 57) ⟨.store 75, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 75, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 57)) d' := by
  rw [nxt_st (j' := 58) rfl, Thread.next_store_75]
  exact st_next hpre (j := 57) (j' := 58) (site' := .store 76)
    (cond := Run.r3418_cond (valueOf ⟨.store 75, w, p, x⟩))
    (facts := Run.r3418_facts1 (valueOf ⟨.store 75, w, p, x⟩))
    (r := 3133) (k := 61952) (K := 61952) rfl rfl rfl rfl
    (fun _ hV hk => r3418_ptr hV hk) h

theorem ev_st_58 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 58) ⟨.store 76, w, p, x⟩) (hat : (code L g).AtD ⟨.store 76, w, p, x⟩ t)
    (hc : kernel.code[3422]? = some ins)
    (hf : Fires 3422 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 58) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3422))
  exact ev_st hpre hg (j := 58) (r := 3133) (src := 2155) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_58 (hpre : Pre P L mem0) (h : RefAt P g (.st 58) ⟨.store 76, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 76, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 58)) d' := by
  rw [nxt_st (j' := 59) rfl, Thread.next_store_76]
  exact st_next hpre (j := 58) (j' := 59) (site' := .store 77)
    (cond := Run.r3423_cond (valueOf ⟨.store 76, w, p, x⟩))
    (facts := Run.r3423_facts1 (valueOf ⟨.store 76, w, p, x⟩))
    (r := 3137) (k := 61984) (K := 61984) rfl rfl rfl rfl
    (fun _ hV hk => r3423_ptr hV hk) h

theorem ev_st_59 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 59) ⟨.store 77, w, p, x⟩) (hat : (code L g).AtD ⟨.store 77, w, p, x⟩ t)
    (hc : kernel.code[3427]? = some ins)
    (hf : Fires 3427 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 59) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3427))
  exact ev_st hpre hg (j := 59) (r := 3137) (src := 2154) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_59 (hpre : Pre P L mem0) (h : RefAt P g (.st 59) ⟨.store 77, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 77, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 59)) d' := by
  rw [nxt_st (j' := 60) rfl, Thread.next_store_77]
  exact st_next hpre (j := 59) (j' := 60) (site' := .store 78)
    (cond := Run.r3428_cond (valueOf ⟨.store 77, w, p, x⟩))
    (facts := Run.r3428_facts1 (valueOf ⟨.store 77, w, p, x⟩))
    (r := 3141) (k := 58112) (K := 58112) rfl rfl rfl rfl
    (fun _ hV hk => r3428_ptr hV hk) h

theorem ev_st_60 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 60) ⟨.store 78, w, p, x⟩) (hat : (code L g).AtD ⟨.store 78, w, p, x⟩ t)
    (hc : kernel.code[3432]? = some ins)
    (hf : Fires 3432 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 60) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3432))
  exact ev_st hpre hg (j := 60) (r := 3141) (src := 2153) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_60 (hpre : Pre P L mem0) (h : RefAt P g (.st 60) ⟨.store 78, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 78, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 60)) d' := by
  rw [nxt_st (j' := 61) rfl, Thread.next_store_78]
  exact st_next hpre (j := 60) (j' := 61) (site' := .store 79)
    (cond := Run.r3433_cond (valueOf ⟨.store 78, w, p, x⟩))
    (facts := Run.r3433_facts1 (valueOf ⟨.store 78, w, p, x⟩))
    (r := 3145) (k := 58144) (K := 58144) rfl rfl rfl rfl
    (fun _ hV hk => r3433_ptr hV hk) h

theorem ev_st_61 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 61) ⟨.store 79, w, p, x⟩) (hat : (code L g).AtD ⟨.store 79, w, p, x⟩ t)
    (hc : kernel.code[3437]? = some ins)
    (hf : Fires 3437 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 61) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3437))
  exact ev_st hpre hg (j := 61) (r := 3145) (src := 2152) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_61 (hpre : Pre P L mem0) (h : RefAt P g (.st 61) ⟨.store 79, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 79, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 61)) d' := by
  rw [nxt_st (j' := 62) rfl, Thread.next_store_79]
  exact st_next hpre (j := 61) (j' := 62) (site' := .store 80)
    (cond := Run.r3438_cond (valueOf ⟨.store 79, w, p, x⟩))
    (facts := Run.r3438_facts1 (valueOf ⟨.store 79, w, p, x⟩))
    (r := 3149) (k := 62208) (K := 62208) rfl rfl rfl rfl
    (fun _ hV hk => r3438_ptr hV hk) h

theorem ev_st_62 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 62) ⟨.store 80, w, p, x⟩) (hat : (code L g).AtD ⟨.store 80, w, p, x⟩ t)
    (hc : kernel.code[3442]? = some ins)
    (hf : Fires 3442 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 62) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3442))
  exact ev_st hpre hg (j := 62) (r := 3149) (src := 2151) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_62 (hpre : Pre P L mem0) (h : RefAt P g (.st 62) ⟨.store 80, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 80, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 62)) d' := by
  rw [nxt_st (j' := 63) rfl, Thread.next_store_80]
  exact st_next hpre (j := 62) (j' := 63) (site' := .store 81)
    (cond := Run.r3443_cond (valueOf ⟨.store 80, w, p, x⟩))
    (facts := Run.r3443_facts1 (valueOf ⟨.store 80, w, p, x⟩))
    (r := 3153) (k := 62240) (K := 62240) rfl rfl rfl rfl
    (fun _ hV hk => r3443_ptr hV hk) h

theorem ev_st_63 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 63) ⟨.store 81, w, p, x⟩) (hat : (code L g).AtD ⟨.store 81, w, p, x⟩ t)
    (hc : kernel.code[3447]? = some ins)
    (hf : Fires 3447 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 63) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3447))
  exact ev_st hpre hg (j := 63) (r := 3153) (src := 2150) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_63 (hpre : Pre P L mem0) (h : RefAt P g (.st 63) ⟨.store 81, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 81, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 63)) d' := by
  rw [nxt_st (j' := 64) rfl, Thread.next_store_81]
  exact st_next hpre (j := 63) (j' := 64) (site' := .store 82)
    (cond := Run.r3448_cond (valueOf ⟨.store 81, w, p, x⟩))
    (facts := Run.r3448_facts1 (valueOf ⟨.store 81, w, p, x⟩))
    (r := 3157) (k := 65536) (K := 65536) rfl rfl rfl rfl
    (fun _ hV hk => r3448_ptr hV hk) h

theorem ev_st_64 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 64) ⟨.store 82, w, p, x⟩) (hat : (code L g).AtD ⟨.store 82, w, p, x⟩ t)
    (hc : kernel.code[3452]? = some ins)
    (hf : Fires 3452 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 64) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3452))
  exact ev_st hpre hg (j := 64) (r := 3157) (src := 2149) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_64 (hpre : Pre P L mem0) (h : RefAt P g (.st 64) ⟨.store 82, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 82, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 64)) d' := by
  rw [nxt_st (j' := 65) rfl, Thread.next_store_82]
  exact st_next hpre (j := 64) (j' := 65) (site' := .store 83)
    (cond := Run.r3453_cond (valueOf ⟨.store 82, w, p, x⟩))
    (facts := Run.r3453_facts1 (valueOf ⟨.store 82, w, p, x⟩))
    (r := 3161) (k := 65568) (K := 65568) rfl rfl rfl rfl
    (fun _ hV hk => r3453_ptr hV hk) h

theorem ev_st_65 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 65) ⟨.store 83, w, p, x⟩) (hat : (code L g).AtD ⟨.store 83, w, p, x⟩ t)
    (hc : kernel.code[3457]? = some ins)
    (hf : Fires 3457 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 65) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3457))
  exact ev_st hpre hg (j := 65) (r := 3161) (src := 2148) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_65 (hpre : Pre P L mem0) (h : RefAt P g (.st 65) ⟨.store 83, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 83, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 65)) d' := by
  rw [nxt_st (j' := 66) rfl, Thread.next_store_83]
  exact st_next hpre (j := 65) (j' := 66) (site' := .store 84)
    (cond := Run.r3458_cond (valueOf ⟨.store 83, w, p, x⟩))
    (facts := Run.r3458_facts1 (valueOf ⟨.store 83, w, p, x⟩))
    (r := 3165) (k := 69632) (K := 69632) rfl rfl rfl rfl
    (fun _ hV hk => r3458_ptr hV hk) h

theorem ev_st_66 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 66) ⟨.store 84, w, p, x⟩) (hat : (code L g).AtD ⟨.store 84, w, p, x⟩ t)
    (hc : kernel.code[3462]? = some ins)
    (hf : Fires 3462 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 66) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3462))
  exact ev_st hpre hg (j := 66) (r := 3165) (src := 2147) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_66 (hpre : Pre P L mem0) (h : RefAt P g (.st 66) ⟨.store 84, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 84, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 66)) d' := by
  rw [nxt_st (j' := 67) rfl, Thread.next_store_84]
  exact st_next hpre (j := 66) (j' := 67) (site' := .store 85)
    (cond := Run.r3463_cond (valueOf ⟨.store 84, w, p, x⟩))
    (facts := Run.r3463_facts1 (valueOf ⟨.store 84, w, p, x⟩))
    (r := 3169) (k := 69664) (K := 69664) rfl rfl rfl rfl
    (fun _ hV hk => r3463_ptr hV hk) h

theorem ev_st_67 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 67) ⟨.store 85, w, p, x⟩) (hat : (code L g).AtD ⟨.store 85, w, p, x⟩ t)
    (hc : kernel.code[3467]? = some ins)
    (hf : Fires 3467 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 67) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3467))
  exact ev_st hpre hg (j := 67) (r := 3169) (src := 2146) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_67 (hpre : Pre P L mem0) (h : RefAt P g (.st 67) ⟨.store 85, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 85, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 67)) d' := by
  rw [nxt_st (j' := 68) rfl, Thread.next_store_85]
  exact st_next hpre (j := 67) (j' := 68) (site' := .store 86)
    (cond := Run.r3468_cond (valueOf ⟨.store 85, w, p, x⟩))
    (facts := Run.r3468_facts1 (valueOf ⟨.store 85, w, p, x⟩))
    (r := 3173) (k := 65792) (K := 65792) rfl rfl rfl rfl
    (fun _ hV hk => r3468_ptr hV hk) h

theorem ev_st_68 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 68) ⟨.store 86, w, p, x⟩) (hat : (code L g).AtD ⟨.store 86, w, p, x⟩ t)
    (hc : kernel.code[3472]? = some ins)
    (hf : Fires 3472 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 68) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3472))
  exact ev_st hpre hg (j := 68) (r := 3173) (src := 2145) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_68 (hpre : Pre P L mem0) (h : RefAt P g (.st 68) ⟨.store 86, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 86, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 68)) d' := by
  rw [nxt_st (j' := 69) rfl, Thread.next_store_86]
  exact st_next hpre (j := 68) (j' := 69) (site' := .store 87)
    (cond := Run.r3473_cond (valueOf ⟨.store 86, w, p, x⟩))
    (facts := Run.r3473_facts1 (valueOf ⟨.store 86, w, p, x⟩))
    (r := 3177) (k := 65824) (K := 65824) rfl rfl rfl rfl
    (fun _ hV hk => r3473_ptr hV hk) h

theorem ev_st_69 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 69) ⟨.store 87, w, p, x⟩) (hat : (code L g).AtD ⟨.store 87, w, p, x⟩ t)
    (hc : kernel.code[3477]? = some ins)
    (hf : Fires 3477 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 69) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3477))
  exact ev_st hpre hg (j := 69) (r := 3177) (src := 2144) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_69 (hpre : Pre P L mem0) (h : RefAt P g (.st 69) ⟨.store 87, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 87, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 69)) d' := by
  rw [nxt_st (j' := 70) rfl, Thread.next_store_87]
  exact st_next hpre (j := 69) (j' := 70) (site' := .store 88)
    (cond := Run.r3478_cond (valueOf ⟨.store 87, w, p, x⟩))
    (facts := Run.r3478_facts1 (valueOf ⟨.store 87, w, p, x⟩))
    (r := 3181) (k := 69888) (K := 69888) rfl rfl rfl rfl
    (fun _ hV hk => r3478_ptr hV hk) h

theorem ev_st_70 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 70) ⟨.store 88, w, p, x⟩) (hat : (code L g).AtD ⟨.store 88, w, p, x⟩ t)
    (hc : kernel.code[3482]? = some ins)
    (hf : Fires 3482 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 70) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3482))
  exact ev_st hpre hg (j := 70) (r := 3181) (src := 2143) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_70 (hpre : Pre P L mem0) (h : RefAt P g (.st 70) ⟨.store 88, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 88, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 70)) d' := by
  rw [nxt_st (j' := 71) rfl, Thread.next_store_88]
  exact st_next hpre (j := 70) (j' := 71) (site' := .store 89)
    (cond := Run.r3483_cond (valueOf ⟨.store 88, w, p, x⟩))
    (facts := Run.r3483_facts1 (valueOf ⟨.store 88, w, p, x⟩))
    (r := 3185) (k := 69920) (K := 69920) rfl rfl rfl rfl
    (fun _ hV hk => r3483_ptr hV hk) h

theorem ev_st_71 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 71) ⟨.store 89, w, p, x⟩) (hat : (code L g).AtD ⟨.store 89, w, p, x⟩ t)
    (hc : kernel.code[3487]? = some ins)
    (hf : Fires 3487 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 71) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3487))
  exact ev_st hpre hg (j := 71) (r := 3185) (src := 2142) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_71 (hpre : Pre P L mem0) (h : RefAt P g (.st 71) ⟨.store 89, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 89, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 71)) d' := by
  rw [nxt_st (j' := 72) rfl, Thread.next_store_89]
  exact st_next hpre (j := 71) (j' := 72) (site' := .store 90)
    (cond := Run.r3488_cond (valueOf ⟨.store 89, w, p, x⟩))
    (facts := Run.r3488_facts1 (valueOf ⟨.store 89, w, p, x⟩))
    (r := 3189) (k := 66048) (K := 66048) rfl rfl rfl rfl
    (fun _ hV hk => r3488_ptr hV hk) h

theorem ev_st_72 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 72) ⟨.store 90, w, p, x⟩) (hat : (code L g).AtD ⟨.store 90, w, p, x⟩ t)
    (hc : kernel.code[3492]? = some ins)
    (hf : Fires 3492 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 72) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3492))
  exact ev_st hpre hg (j := 72) (r := 3189) (src := 2141) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_72 (hpre : Pre P L mem0) (h : RefAt P g (.st 72) ⟨.store 90, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 90, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 72)) d' := by
  rw [nxt_st (j' := 73) rfl, Thread.next_store_90]
  exact st_next hpre (j := 72) (j' := 73) (site' := .store 91)
    (cond := Run.r3493_cond (valueOf ⟨.store 90, w, p, x⟩))
    (facts := Run.r3493_facts1 (valueOf ⟨.store 90, w, p, x⟩))
    (r := 3193) (k := 66080) (K := 66080) rfl rfl rfl rfl
    (fun _ hV hk => r3493_ptr hV hk) h

theorem ev_st_73 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 73) ⟨.store 91, w, p, x⟩) (hat : (code L g).AtD ⟨.store 91, w, p, x⟩ t)
    (hc : kernel.code[3497]? = some ins)
    (hf : Fires 3497 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 73) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3497))
  exact ev_st hpre hg (j := 73) (r := 3193) (src := 2140) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_73 (hpre : Pre P L mem0) (h : RefAt P g (.st 73) ⟨.store 91, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 91, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 73)) d' := by
  rw [nxt_st (j' := 74) rfl, Thread.next_store_91]
  exact st_next hpre (j := 73) (j' := 74) (site' := .store 92)
    (cond := Run.r3498_cond (valueOf ⟨.store 91, w, p, x⟩))
    (facts := Run.r3498_facts1 (valueOf ⟨.store 91, w, p, x⟩))
    (r := 3197) (k := 70144) (K := 70144) rfl rfl rfl rfl
    (fun _ hV hk => r3498_ptr hV hk) h

theorem ev_st_74 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 74) ⟨.store 92, w, p, x⟩) (hat : (code L g).AtD ⟨.store 92, w, p, x⟩ t)
    (hc : kernel.code[3502]? = some ins)
    (hf : Fires 3502 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 74) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3502))
  exact ev_st hpre hg (j := 74) (r := 3197) (src := 2139) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_74 (hpre : Pre P L mem0) (h : RefAt P g (.st 74) ⟨.store 92, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 92, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 74)) d' := by
  rw [nxt_st (j' := 75) rfl, Thread.next_store_92]
  exact st_next hpre (j := 74) (j' := 75) (site' := .store 93)
    (cond := Run.r3503_cond (valueOf ⟨.store 92, w, p, x⟩))
    (facts := Run.r3503_facts1 (valueOf ⟨.store 92, w, p, x⟩))
    (r := 3201) (k := 70176) (K := 70176) rfl rfl rfl rfl
    (fun _ hV hk => r3503_ptr hV hk) h

theorem ev_st_75 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 75) ⟨.store 93, w, p, x⟩) (hat : (code L g).AtD ⟨.store 93, w, p, x⟩ t)
    (hc : kernel.code[3507]? = some ins)
    (hf : Fires 3507 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 75) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3507))
  exact ev_st hpre hg (j := 75) (r := 3201) (src := 2138) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_75 (hpre : Pre P L mem0) (h : RefAt P g (.st 75) ⟨.store 93, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 93, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 75)) d' := by
  rw [nxt_st (j' := 76) rfl, Thread.next_store_93]
  exact st_next hpre (j := 75) (j' := 76) (site' := .store 94)
    (cond := Run.r3508_cond (valueOf ⟨.store 93, w, p, x⟩))
    (facts := Run.r3508_facts1 (valueOf ⟨.store 93, w, p, x⟩))
    (r := 3205) (k := 66304) (K := 66304) rfl rfl rfl rfl
    (fun _ hV hk => r3508_ptr hV hk) h

theorem ev_st_76 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 76) ⟨.store 94, w, p, x⟩) (hat : (code L g).AtD ⟨.store 94, w, p, x⟩ t)
    (hc : kernel.code[3512]? = some ins)
    (hf : Fires 3512 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 76) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3512))
  exact ev_st hpre hg (j := 76) (r := 3205) (src := 2137) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_76 (hpre : Pre P L mem0) (h : RefAt P g (.st 76) ⟨.store 94, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 94, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 76)) d' := by
  rw [nxt_st (j' := 77) rfl, Thread.next_store_94]
  exact st_next hpre (j := 76) (j' := 77) (site' := .store 95)
    (cond := Run.r3513_cond (valueOf ⟨.store 94, w, p, x⟩))
    (facts := Run.r3513_facts1 (valueOf ⟨.store 94, w, p, x⟩))
    (r := 3209) (k := 66336) (K := 66336) rfl rfl rfl rfl
    (fun _ hV hk => r3513_ptr hV hk) h

theorem ev_st_77 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 77) ⟨.store 95, w, p, x⟩) (hat : (code L g).AtD ⟨.store 95, w, p, x⟩ t)
    (hc : kernel.code[3517]? = some ins)
    (hf : Fires 3517 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 77) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3517))
  exact ev_st hpre hg (j := 77) (r := 3209) (src := 2136) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_77 (hpre : Pre P L mem0) (h : RefAt P g (.st 77) ⟨.store 95, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 95, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 77)) d' := by
  rw [nxt_st (j' := 78) rfl, Thread.next_store_95]
  exact st_next hpre (j := 77) (j' := 78) (site' := .store 96)
    (cond := Run.r3518_cond (valueOf ⟨.store 95, w, p, x⟩))
    (facts := Run.r3518_facts1 (valueOf ⟨.store 95, w, p, x⟩))
    (r := 3213) (k := 70400) (K := 70400) rfl rfl rfl rfl
    (fun _ hV hk => r3518_ptr hV hk) h

theorem ev_st_78 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 78) ⟨.store 96, w, p, x⟩) (hat : (code L g).AtD ⟨.store 96, w, p, x⟩ t)
    (hc : kernel.code[3522]? = some ins)
    (hf : Fires 3522 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 78) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3522))
  exact ev_st hpre hg (j := 78) (r := 3213) (src := 2135) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_78 (hpre : Pre P L mem0) (h : RefAt P g (.st 78) ⟨.store 96, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 96, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 78)) d' := by
  rw [nxt_st (j' := 79) rfl, Thread.next_store_96]
  exact st_next hpre (j := 78) (j' := 79) (site' := .store 97)
    (cond := Run.r3523_cond (valueOf ⟨.store 96, w, p, x⟩))
    (facts := Run.r3523_facts1 (valueOf ⟨.store 96, w, p, x⟩))
    (r := 3217) (k := 70432) (K := 70432) rfl rfl rfl rfl
    (fun _ hV hk => r3523_ptr hV hk) h

theorem ev_st_79 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 79) ⟨.store 97, w, p, x⟩) (hat : (code L g).AtD ⟨.store 97, w, p, x⟩ t)
    (hc : kernel.code[3527]? = some ins)
    (hf : Fires 3527 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 79) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3527))
  exact ev_st hpre hg (j := 79) (r := 3217) (src := 2134) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_79 (hpre : Pre P L mem0) (h : RefAt P g (.st 79) ⟨.store 97, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 97, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 79)) d' := by
  rw [nxt_st (j' := 80) rfl, Thread.next_store_97]
  exact st_next hpre (j := 79) (j' := 80) (site' := .store 98)
    (cond := Run.r3528_cond (valueOf ⟨.store 97, w, p, x⟩))
    (facts := Run.r3528_facts1 (valueOf ⟨.store 97, w, p, x⟩))
    (r := 3221) (k := 73728) (K := 73728) rfl rfl rfl rfl
    (fun _ hV hk => r3528_ptr hV hk) h

theorem ev_st_80 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 80) ⟨.store 98, w, p, x⟩) (hat : (code L g).AtD ⟨.store 98, w, p, x⟩ t)
    (hc : kernel.code[3532]? = some ins)
    (hf : Fires 3532 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 80) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3532))
  exact ev_st hpre hg (j := 80) (r := 3221) (src := 2133) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_80 (hpre : Pre P L mem0) (h : RefAt P g (.st 80) ⟨.store 98, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 98, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 80)) d' := by
  rw [nxt_st (j' := 81) rfl, Thread.next_store_98]
  exact st_next hpre (j := 80) (j' := 81) (site' := .store 99)
    (cond := Run.r3533_cond (valueOf ⟨.store 98, w, p, x⟩))
    (facts := Run.r3533_facts1 (valueOf ⟨.store 98, w, p, x⟩))
    (r := 3225) (k := 73760) (K := 73760) rfl rfl rfl rfl
    (fun _ hV hk => r3533_ptr hV hk) h

theorem ev_st_81 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 81) ⟨.store 99, w, p, x⟩) (hat : (code L g).AtD ⟨.store 99, w, p, x⟩ t)
    (hc : kernel.code[3537]? = some ins)
    (hf : Fires 3537 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 81) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3537))
  exact ev_st hpre hg (j := 81) (r := 3225) (src := 2132) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_81 (hpre : Pre P L mem0) (h : RefAt P g (.st 81) ⟨.store 99, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 99, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 81)) d' := by
  rw [nxt_st (j' := 82) rfl, Thread.next_store_99]
  exact st_next hpre (j := 81) (j' := 82) (site' := .store 100)
    (cond := Run.r3538_cond (valueOf ⟨.store 99, w, p, x⟩))
    (facts := Run.r3538_facts1 (valueOf ⟨.store 99, w, p, x⟩))
    (r := 3229) (k := 77824) (K := 77824) rfl rfl rfl rfl
    (fun _ hV hk => r3538_ptr hV hk) h

theorem ev_st_82 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 82) ⟨.store 100, w, p, x⟩) (hat : (code L g).AtD ⟨.store 100, w, p, x⟩ t)
    (hc : kernel.code[3542]? = some ins)
    (hf : Fires 3542 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 82) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3542))
  exact ev_st hpre hg (j := 82) (r := 3229) (src := 2131) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_82 (hpre : Pre P L mem0) (h : RefAt P g (.st 82) ⟨.store 100, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 100, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 82)) d' := by
  rw [nxt_st (j' := 83) rfl, Thread.next_store_100]
  exact st_next hpre (j := 82) (j' := 83) (site' := .store 101)
    (cond := Run.r3543_cond (valueOf ⟨.store 100, w, p, x⟩))
    (facts := Run.r3543_facts1 (valueOf ⟨.store 100, w, p, x⟩))
    (r := 3233) (k := 77856) (K := 77856) rfl rfl rfl rfl
    (fun _ hV hk => r3543_ptr hV hk) h

theorem ev_st_83 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 83) ⟨.store 101, w, p, x⟩) (hat : (code L g).AtD ⟨.store 101, w, p, x⟩ t)
    (hc : kernel.code[3547]? = some ins)
    (hf : Fires 3547 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 83) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3547))
  exact ev_st hpre hg (j := 83) (r := 3233) (src := 2130) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_83 (hpre : Pre P L mem0) (h : RefAt P g (.st 83) ⟨.store 101, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 101, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 83)) d' := by
  rw [nxt_st (j' := 84) rfl, Thread.next_store_101]
  exact st_next hpre (j := 83) (j' := 84) (site' := .store 102)
    (cond := Run.r3548_cond (valueOf ⟨.store 101, w, p, x⟩))
    (facts := Run.r3548_facts1 (valueOf ⟨.store 101, w, p, x⟩))
    (r := 3237) (k := 73984) (K := 73984) rfl rfl rfl rfl
    (fun _ hV hk => r3548_ptr hV hk) h

theorem ev_st_84 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 84) ⟨.store 102, w, p, x⟩) (hat : (code L g).AtD ⟨.store 102, w, p, x⟩ t)
    (hc : kernel.code[3552]? = some ins)
    (hf : Fires 3552 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 84) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3552))
  exact ev_st hpre hg (j := 84) (r := 3237) (src := 2129) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_84 (hpre : Pre P L mem0) (h : RefAt P g (.st 84) ⟨.store 102, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 102, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 84)) d' := by
  rw [nxt_st (j' := 85) rfl, Thread.next_store_102]
  exact st_next hpre (j := 84) (j' := 85) (site' := .store 103)
    (cond := Run.r3553_cond (valueOf ⟨.store 102, w, p, x⟩))
    (facts := Run.r3553_facts1 (valueOf ⟨.store 102, w, p, x⟩))
    (r := 3241) (k := 74016) (K := 74016) rfl rfl rfl rfl
    (fun _ hV hk => r3553_ptr hV hk) h

theorem ev_st_85 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 85) ⟨.store 103, w, p, x⟩) (hat : (code L g).AtD ⟨.store 103, w, p, x⟩ t)
    (hc : kernel.code[3557]? = some ins)
    (hf : Fires 3557 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 85) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3557))
  exact ev_st hpre hg (j := 85) (r := 3241) (src := 2128) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_85 (hpre : Pre P L mem0) (h : RefAt P g (.st 85) ⟨.store 103, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 103, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 85)) d' := by
  rw [nxt_st (j' := 86) rfl, Thread.next_store_103]
  exact st_next hpre (j := 85) (j' := 86) (site' := .store 104)
    (cond := Run.r3558_cond (valueOf ⟨.store 103, w, p, x⟩))
    (facts := Run.r3558_facts1 (valueOf ⟨.store 103, w, p, x⟩))
    (r := 3245) (k := 78080) (K := 78080) rfl rfl rfl rfl
    (fun _ hV hk => r3558_ptr hV hk) h

theorem ev_st_86 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 86) ⟨.store 104, w, p, x⟩) (hat : (code L g).AtD ⟨.store 104, w, p, x⟩ t)
    (hc : kernel.code[3562]? = some ins)
    (hf : Fires 3562 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 86) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3562))
  exact ev_st hpre hg (j := 86) (r := 3245) (src := 2127) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_86 (hpre : Pre P L mem0) (h : RefAt P g (.st 86) ⟨.store 104, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 104, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 86)) d' := by
  rw [nxt_st (j' := 87) rfl, Thread.next_store_104]
  exact st_next hpre (j := 86) (j' := 87) (site' := .store 105)
    (cond := Run.r3563_cond (valueOf ⟨.store 104, w, p, x⟩))
    (facts := Run.r3563_facts1 (valueOf ⟨.store 104, w, p, x⟩))
    (r := 3249) (k := 78112) (K := 78112) rfl rfl rfl rfl
    (fun _ hV hk => r3563_ptr hV hk) h

theorem ev_st_87 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 87) ⟨.store 105, w, p, x⟩) (hat : (code L g).AtD ⟨.store 105, w, p, x⟩ t)
    (hc : kernel.code[3567]? = some ins)
    (hf : Fires 3567 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 87) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_105)
  exact ev_st hpre hg (j := 87) (r := 3249) (src := 2126) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_87 (hpre : Pre P L mem0) (h : RefAt P g (.st 87) ⟨.store 105, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 105, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 87)) d' := by
  rw [nxt_st (j' := 88) rfl, Thread.next_store_105]
  exact st_next hpre (j := 87) (j' := 88) (site' := .store 106)
    (cond := Run.r3568_cond (valueOf ⟨.store 105, w, p, x⟩))
    (facts := Run.r3568_facts1 (valueOf ⟨.store 105, w, p, x⟩))
    (r := 3253) (k := 74240) (K := 74240) rfl rfl rfl rfl
    (fun _ hV hk => r3568_ptr hV hk) h

theorem ev_st_88 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 88) ⟨.store 106, w, p, x⟩) (hat : (code L g).AtD ⟨.store 106, w, p, x⟩ t)
    (hc : kernel.code[3572]? = some ins)
    (hf : Fires 3572 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 88) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_106)
  exact ev_st hpre hg (j := 88) (r := 3253) (src := 2125) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_88 (hpre : Pre P L mem0) (h : RefAt P g (.st 88) ⟨.store 106, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 106, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 88)) d' := by
  rw [nxt_st (j' := 89) rfl, Thread.next_store_106]
  exact st_next hpre (j := 88) (j' := 89) (site' := .store 107)
    (cond := Run.r3573_cond (valueOf ⟨.store 106, w, p, x⟩))
    (facts := Run.r3573_facts1 (valueOf ⟨.store 106, w, p, x⟩))
    (r := 3257) (k := 74272) (K := 74272) rfl rfl rfl rfl
    (fun _ hV hk => r3573_ptr hV hk) h

theorem ev_st_89 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 89) ⟨.store 107, w, p, x⟩) (hat : (code L g).AtD ⟨.store 107, w, p, x⟩ t)
    (hc : kernel.code[3577]? = some ins)
    (hf : Fires 3577 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 89) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_107)
  exact ev_st hpre hg (j := 89) (r := 3257) (src := 2124) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_89 (hpre : Pre P L mem0) (h : RefAt P g (.st 89) ⟨.store 107, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 107, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 89)) d' := by
  rw [nxt_st (j' := 90) rfl, Thread.next_store_107]
  exact st_next hpre (j := 89) (j' := 90) (site' := .store 108)
    (cond := Run.r3578_cond (valueOf ⟨.store 107, w, p, x⟩))
    (facts := Run.r3578_facts1 (valueOf ⟨.store 107, w, p, x⟩))
    (r := 3261) (k := 78336) (K := 78336) rfl rfl rfl rfl
    (fun _ hV hk => r3578_ptr hV hk) h

theorem ev_st_90 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 90) ⟨.store 108, w, p, x⟩) (hat : (code L g).AtD ⟨.store 108, w, p, x⟩ t)
    (hc : kernel.code[3582]? = some ins)
    (hf : Fires 3582 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 90) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_108)
  exact ev_st hpre hg (j := 90) (r := 3261) (src := 2123) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_90 (hpre : Pre P L mem0) (h : RefAt P g (.st 90) ⟨.store 108, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 108, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 90)) d' := by
  rw [nxt_st (j' := 91) rfl, Thread.next_store_108]
  exact st_next hpre (j := 90) (j' := 91) (site' := .store 109)
    (cond := Run.r3583_cond (valueOf ⟨.store 108, w, p, x⟩))
    (facts := Run.r3583_facts1 (valueOf ⟨.store 108, w, p, x⟩))
    (r := 3265) (k := 78368) (K := 78368) rfl rfl rfl rfl
    (fun _ hV hk => r3583_ptr hV hk) h

theorem ev_st_91 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 91) ⟨.store 109, w, p, x⟩) (hat : (code L g).AtD ⟨.store 109, w, p, x⟩ t)
    (hc : kernel.code[3587]? = some ins)
    (hf : Fires 3587 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 91) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3587))
  exact ev_st hpre hg (j := 91) (r := 3265) (src := 2122) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_91 (hpre : Pre P L mem0) (h : RefAt P g (.st 91) ⟨.store 109, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 109, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 91)) d' := by
  rw [nxt_st (j' := 92) rfl, Thread.next_store_109]
  exact st_next hpre (j := 91) (j' := 92) (site' := .store 110)
    (cond := Run.r3588_cond (valueOf ⟨.store 109, w, p, x⟩))
    (facts := Run.r3588_facts1 (valueOf ⟨.store 109, w, p, x⟩))
    (r := 3269) (k := 74496) (K := 74496) rfl rfl rfl rfl
    (fun _ hV hk => r3588_ptr hV hk) h

theorem ev_st_92 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 92) ⟨.store 110, w, p, x⟩) (hat : (code L g).AtD ⟨.store 110, w, p, x⟩ t)
    (hc : kernel.code[3592]? = some ins)
    (hf : Fires 3592 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 92) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3592))
  exact ev_st hpre hg (j := 92) (r := 3269) (src := 2121) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_92 (hpre : Pre P L mem0) (h : RefAt P g (.st 92) ⟨.store 110, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 110, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 92)) d' := by
  rw [nxt_st (j' := 93) rfl, Thread.next_store_110]
  exact st_next hpre (j := 92) (j' := 93) (site' := .store 111)
    (cond := Run.r3593_cond (valueOf ⟨.store 110, w, p, x⟩))
    (facts := Run.r3593_facts1 (valueOf ⟨.store 110, w, p, x⟩))
    (r := 3273) (k := 74528) (K := 74528) rfl rfl rfl rfl
    (fun _ hV hk => r3593_ptr hV hk) h

theorem ev_st_93 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 93) ⟨.store 111, w, p, x⟩) (hat : (code L g).AtD ⟨.store 111, w, p, x⟩ t)
    (hc : kernel.code[3597]? = some ins)
    (hf : Fires 3597 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 93) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3597))
  exact ev_st hpre hg (j := 93) (r := 3273) (src := 2120) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_93 (hpre : Pre P L mem0) (h : RefAt P g (.st 93) ⟨.store 111, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 111, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 93)) d' := by
  rw [nxt_st (j' := 94) rfl, Thread.next_store_111]
  exact st_next hpre (j := 93) (j' := 94) (site' := .store 112)
    (cond := Run.r3598_cond (valueOf ⟨.store 111, w, p, x⟩))
    (facts := Run.r3598_facts1 (valueOf ⟨.store 111, w, p, x⟩))
    (r := 3277) (k := 78592) (K := 78592) rfl rfl rfl rfl
    (fun _ hV hk => r3598_ptr hV hk) h

theorem ev_st_94 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 94) ⟨.store 112, w, p, x⟩) (hat : (code L g).AtD ⟨.store 112, w, p, x⟩ t)
    (hc : kernel.code[3602]? = some ins)
    (hf : Fires 3602 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 94) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3602))
  exact ev_st hpre hg (j := 94) (r := 3277) (src := 2119) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_94 (hpre : Pre P L mem0) (h : RefAt P g (.st 94) ⟨.store 112, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 112, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 94)) d' := by
  rw [nxt_st (j' := 95) rfl, Thread.next_store_112]
  exact st_next hpre (j := 94) (j' := 95) (site' := .store 113)
    (cond := Run.r3603_cond (valueOf ⟨.store 112, w, p, x⟩))
    (facts := Run.r3603_facts1 (valueOf ⟨.store 112, w, p, x⟩))
    (r := 3281) (k := 78624) (K := 78624) rfl rfl rfl rfl
    (fun _ hV hk => r3603_ptr hV hk) h

theorem ev_st_95 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 95) ⟨.store 113, w, p, x⟩) (hat : (code L g).AtD ⟨.store 113, w, p, x⟩ t)
    (hc : kernel.code[3607]? = some ins)
    (hf : Fires 3607 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 95) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3607))
  exact ev_st hpre hg (j := 95) (r := 3281) (src := 2118) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_95 (hpre : Pre P L mem0) (h : RefAt P g (.st 95) ⟨.store 113, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 113, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 95)) d' := by
  rw [nxt_st (j' := 96) rfl, Thread.next_store_113]
  exact st_next hpre (j := 95) (j' := 96) (site' := .store 114)
    (cond := Run.r3608_cond (valueOf ⟨.store 113, w, p, x⟩))
    (facts := Run.r3608_facts1 (valueOf ⟨.store 113, w, p, x⟩))
    (r := 3285) (k := 81920) (K := 81920) rfl rfl rfl rfl
    (fun _ hV hk => r3608_ptr hV hk) h

theorem ev_st_96 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 96) ⟨.store 114, w, p, x⟩) (hat : (code L g).AtD ⟨.store 114, w, p, x⟩ t)
    (hc : kernel.code[3612]? = some ins)
    (hf : Fires 3612 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 96) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3612))
  exact ev_st hpre hg (j := 96) (r := 3285) (src := 2214) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_96 (hpre : Pre P L mem0) (h : RefAt P g (.st 96) ⟨.store 114, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 114, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 96)) d' := by
  rw [nxt_st (j' := 97) rfl, Thread.next_store_114]
  exact st_next hpre (j := 96) (j' := 97) (site' := .store 115)
    (cond := Run.r3613_cond (valueOf ⟨.store 114, w, p, x⟩))
    (facts := Run.r3613_facts1 (valueOf ⟨.store 114, w, p, x⟩))
    (r := 3289) (k := 81952) (K := 81952) rfl rfl rfl rfl
    (fun _ hV hk => r3613_ptr hV hk) h

theorem ev_st_97 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 97) ⟨.store 115, w, p, x⟩) (hat : (code L g).AtD ⟨.store 115, w, p, x⟩ t)
    (hc : kernel.code[3617]? = some ins)
    (hf : Fires 3617 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 97) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3617))
  exact ev_st hpre hg (j := 97) (r := 3289) (src := 2215) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_97 (hpre : Pre P L mem0) (h : RefAt P g (.st 97) ⟨.store 115, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 115, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 97)) d' := by
  rw [nxt_st (j' := 98) rfl, Thread.next_store_115]
  exact st_next hpre (j := 97) (j' := 98) (site' := .store 116)
    (cond := Run.r3618_cond (valueOf ⟨.store 115, w, p, x⟩))
    (facts := Run.r3618_facts1 (valueOf ⟨.store 115, w, p, x⟩))
    (r := 3293) (k := 86016) (K := 86016) rfl rfl rfl rfl
    (fun _ hV hk => r3618_ptr hV hk) h

theorem ev_st_98 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 98) ⟨.store 116, w, p, x⟩) (hat : (code L g).AtD ⟨.store 116, w, p, x⟩ t)
    (hc : kernel.code[3622]? = some ins)
    (hf : Fires 3622 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 98) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3622))
  exact ev_st hpre hg (j := 98) (r := 3293) (src := 2216) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_98 (hpre : Pre P L mem0) (h : RefAt P g (.st 98) ⟨.store 116, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 116, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 98)) d' := by
  rw [nxt_st (j' := 99) rfl, Thread.next_store_116]
  exact st_next hpre (j := 98) (j' := 99) (site' := .store 117)
    (cond := Run.r3623_cond (valueOf ⟨.store 116, w, p, x⟩))
    (facts := Run.r3623_facts1 (valueOf ⟨.store 116, w, p, x⟩))
    (r := 3297) (k := 86048) (K := 86048) rfl rfl rfl rfl
    (fun _ hV hk => r3623_ptr hV hk) h

theorem ev_st_99 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 99) ⟨.store 117, w, p, x⟩) (hat : (code L g).AtD ⟨.store 117, w, p, x⟩ t)
    (hc : kernel.code[3627]? = some ins)
    (hf : Fires 3627 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 99) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3627))
  exact ev_st hpre hg (j := 99) (r := 3297) (src := 2217) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_99 (hpre : Pre P L mem0) (h : RefAt P g (.st 99) ⟨.store 117, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 117, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 99)) d' := by
  rw [nxt_st (j' := 100) rfl, Thread.next_store_117]
  exact st_next hpre (j := 99) (j' := 100) (site' := .store 118)
    (cond := Run.r3628_cond (valueOf ⟨.store 117, w, p, x⟩))
    (facts := Run.r3628_facts1 (valueOf ⟨.store 117, w, p, x⟩))
    (r := 3301) (k := 82176) (K := 82176) rfl rfl rfl rfl
    (fun _ hV hk => r3628_ptr hV hk) h

theorem ev_st_100 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 100) ⟨.store 118, w, p, x⟩) (hat : (code L g).AtD ⟨.store 118, w, p, x⟩ t)
    (hc : kernel.code[3632]? = some ins)
    (hf : Fires 3632 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 100) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3632))
  exact ev_st hpre hg (j := 100) (r := 3301) (src := 2218) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_100 (hpre : Pre P L mem0) (h : RefAt P g (.st 100) ⟨.store 118, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 118, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 100)) d' := by
  rw [nxt_st (j' := 101) rfl, Thread.next_store_118]
  exact st_next hpre (j := 100) (j' := 101) (site' := .store 119)
    (cond := Run.r3633_cond (valueOf ⟨.store 118, w, p, x⟩))
    (facts := Run.r3633_facts1 (valueOf ⟨.store 118, w, p, x⟩))
    (r := 3305) (k := 82208) (K := 82208) rfl rfl rfl rfl
    (fun _ hV hk => r3633_ptr hV hk) h

theorem ev_st_101 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 101) ⟨.store 119, w, p, x⟩) (hat : (code L g).AtD ⟨.store 119, w, p, x⟩ t)
    (hc : kernel.code[3637]? = some ins)
    (hf : Fires 3637 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 101) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3637))
  exact ev_st hpre hg (j := 101) (r := 3305) (src := 2219) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_101 (hpre : Pre P L mem0) (h : RefAt P g (.st 101) ⟨.store 119, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 119, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 101)) d' := by
  rw [nxt_st (j' := 102) rfl, Thread.next_store_119]
  exact st_next hpre (j := 101) (j' := 102) (site' := .store 120)
    (cond := Run.r3638_cond (valueOf ⟨.store 119, w, p, x⟩))
    (facts := Run.r3638_facts1 (valueOf ⟨.store 119, w, p, x⟩))
    (r := 3309) (k := 86272) (K := 86272) rfl rfl rfl rfl
    (fun _ hV hk => r3638_ptr hV hk) h

theorem ev_st_102 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 102) ⟨.store 120, w, p, x⟩) (hat : (code L g).AtD ⟨.store 120, w, p, x⟩ t)
    (hc : kernel.code[3642]? = some ins)
    (hf : Fires 3642 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 102) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3642))
  exact ev_st hpre hg (j := 102) (r := 3309) (src := 2220) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_102 (hpre : Pre P L mem0) (h : RefAt P g (.st 102) ⟨.store 120, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 120, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 102)) d' := by
  rw [nxt_st (j' := 103) rfl, Thread.next_store_120]
  exact st_next hpre (j := 102) (j' := 103) (site' := .store 121)
    (cond := Run.r3643_cond (valueOf ⟨.store 120, w, p, x⟩))
    (facts := Run.r3643_facts1 (valueOf ⟨.store 120, w, p, x⟩))
    (r := 3313) (k := 86304) (K := 86304) rfl rfl rfl rfl
    (fun _ hV hk => r3643_ptr hV hk) h

theorem ev_st_103 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 103) ⟨.store 121, w, p, x⟩) (hat : (code L g).AtD ⟨.store 121, w, p, x⟩ t)
    (hc : kernel.code[3647]? = some ins)
    (hf : Fires 3647 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 103) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3647))
  exact ev_st hpre hg (j := 103) (r := 3313) (src := 2221) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_103 (hpre : Pre P L mem0) (h : RefAt P g (.st 103) ⟨.store 121, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 121, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 103)) d' := by
  rw [nxt_st (j' := 104) rfl, Thread.next_store_121]
  exact st_next hpre (j := 103) (j' := 104) (site' := .store 122)
    (cond := Run.r3648_cond (valueOf ⟨.store 121, w, p, x⟩))
    (facts := Run.r3648_facts1 (valueOf ⟨.store 121, w, p, x⟩))
    (r := 3317) (k := 82432) (K := 82432) rfl rfl rfl rfl
    (fun _ hV hk => r3648_ptr hV hk) h

theorem ev_st_104 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 104) ⟨.store 122, w, p, x⟩) (hat : (code L g).AtD ⟨.store 122, w, p, x⟩ t)
    (hc : kernel.code[3652]? = some ins)
    (hf : Fires 3652 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 104) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3652))
  exact ev_st hpre hg (j := 104) (r := 3317) (src := 2222) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_104 (hpre : Pre P L mem0) (h : RefAt P g (.st 104) ⟨.store 122, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 122, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 104)) d' := by
  rw [nxt_st (j' := 105) rfl, Thread.next_store_122]
  exact st_next hpre (j := 104) (j' := 105) (site' := .store 123)
    (cond := Run.r3653_cond (valueOf ⟨.store 122, w, p, x⟩))
    (facts := Run.r3653_facts1 (valueOf ⟨.store 122, w, p, x⟩))
    (r := 3321) (k := 82464) (K := 82464) rfl rfl rfl rfl
    (fun _ hV hk => r3653_ptr hV hk) h

theorem ev_st_105 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 105) ⟨.store 123, w, p, x⟩) (hat : (code L g).AtD ⟨.store 123, w, p, x⟩ t)
    (hc : kernel.code[3657]? = some ins)
    (hf : Fires 3657 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 105) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3657))
  exact ev_st hpre hg (j := 105) (r := 3321) (src := 2223) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_105 (hpre : Pre P L mem0) (h : RefAt P g (.st 105) ⟨.store 123, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 123, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 105)) d' := by
  rw [nxt_st (j' := 106) rfl, Thread.next_store_123]
  exact st_next hpre (j := 105) (j' := 106) (site' := .store 124)
    (cond := Run.r3658_cond (valueOf ⟨.store 123, w, p, x⟩))
    (facts := Run.r3658_facts1 (valueOf ⟨.store 123, w, p, x⟩))
    (r := 3325) (k := 86528) (K := 86528) rfl rfl rfl rfl
    (fun _ hV hk => r3658_ptr hV hk) h

theorem ev_st_106 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 106) ⟨.store 124, w, p, x⟩) (hat : (code L g).AtD ⟨.store 124, w, p, x⟩ t)
    (hc : kernel.code[3662]? = some ins)
    (hf : Fires 3662 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 106) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3662))
  exact ev_st hpre hg (j := 106) (r := 3325) (src := 2224) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_106 (hpre : Pre P L mem0) (h : RefAt P g (.st 106) ⟨.store 124, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 124, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 106)) d' := by
  rw [nxt_st (j' := 107) rfl, Thread.next_store_124]
  exact st_next hpre (j := 106) (j' := 107) (site' := .store 125)
    (cond := Run.r3663_cond (valueOf ⟨.store 124, w, p, x⟩))
    (facts := Run.r3663_facts1 (valueOf ⟨.store 124, w, p, x⟩))
    (r := 3329) (k := 86560) (K := 86560) rfl rfl rfl rfl
    (fun _ hV hk => r3663_ptr hV hk) h

theorem ev_st_107 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 107) ⟨.store 125, w, p, x⟩) (hat : (code L g).AtD ⟨.store 125, w, p, x⟩ t)
    (hc : kernel.code[3667]? = some ins)
    (hf : Fires 3667 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 107) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3667))
  exact ev_st hpre hg (j := 107) (r := 3329) (src := 2225) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_107 (hpre : Pre P L mem0) (h : RefAt P g (.st 107) ⟨.store 125, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 125, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 107)) d' := by
  rw [nxt_st (j' := 108) rfl, Thread.next_store_125]
  exact st_next hpre (j := 107) (j' := 108) (site' := .store 126)
    (cond := Run.r3668_cond (valueOf ⟨.store 125, w, p, x⟩))
    (facts := Run.r3668_facts1 (valueOf ⟨.store 125, w, p, x⟩))
    (r := 3333) (k := 82688) (K := 82688) rfl rfl rfl rfl
    (fun _ hV hk => r3668_ptr hV hk) h

theorem ev_st_108 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 108) ⟨.store 126, w, p, x⟩) (hat : (code L g).AtD ⟨.store 126, w, p, x⟩ t)
    (hc : kernel.code[3672]? = some ins)
    (hf : Fires 3672 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 108) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3672))
  exact ev_st hpre hg (j := 108) (r := 3333) (src := 2226) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_108 (hpre : Pre P L mem0) (h : RefAt P g (.st 108) ⟨.store 126, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 126, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 108)) d' := by
  rw [nxt_st (j' := 109) rfl, Thread.next_store_126]
  exact st_next hpre (j := 108) (j' := 109) (site' := .store 127)
    (cond := Run.r3673_cond (valueOf ⟨.store 126, w, p, x⟩))
    (facts := Run.r3673_facts1 (valueOf ⟨.store 126, w, p, x⟩))
    (r := 3337) (k := 82720) (K := 82720) rfl rfl rfl rfl
    (fun _ hV hk => r3673_ptr hV hk) h

theorem ev_st_109 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 109) ⟨.store 127, w, p, x⟩) (hat : (code L g).AtD ⟨.store 127, w, p, x⟩ t)
    (hc : kernel.code[3677]? = some ins)
    (hf : Fires 3677 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 109) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3677))
  exact ev_st hpre hg (j := 109) (r := 3337) (src := 2227) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_109 (hpre : Pre P L mem0) (h : RefAt P g (.st 109) ⟨.store 127, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 127, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 109)) d' := by
  rw [nxt_st (j' := 110) rfl, Thread.next_store_127]
  exact st_next hpre (j := 109) (j' := 110) (site' := .store 128)
    (cond := Run.r3678_cond (valueOf ⟨.store 127, w, p, x⟩))
    (facts := Run.r3678_facts1 (valueOf ⟨.store 127, w, p, x⟩))
    (r := 3341) (k := 86784) (K := 86784) rfl rfl rfl rfl
    (fun _ hV hk => r3678_ptr hV hk) h

theorem ev_st_110 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 110) ⟨.store 128, w, p, x⟩) (hat : (code L g).AtD ⟨.store 128, w, p, x⟩ t)
    (hc : kernel.code[3682]? = some ins)
    (hf : Fires 3682 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 110) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3682))
  exact ev_st hpre hg (j := 110) (r := 3341) (src := 2228) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_110 (hpre : Pre P L mem0) (h : RefAt P g (.st 110) ⟨.store 128, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 128, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 110)) d' := by
  rw [nxt_st (j' := 111) rfl, Thread.next_store_128]
  exact st_next hpre (j := 110) (j' := 111) (site' := .store 129)
    (cond := Run.r3683_cond (valueOf ⟨.store 128, w, p, x⟩))
    (facts := Run.r3683_facts1 (valueOf ⟨.store 128, w, p, x⟩))
    (r := 3345) (k := 86816) (K := 86816) rfl rfl rfl rfl
    (fun _ hV hk => r3683_ptr hV hk) h

theorem ev_st_111 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 111) ⟨.store 129, w, p, x⟩) (hat : (code L g).AtD ⟨.store 129, w, p, x⟩ t)
    (hc : kernel.code[3687]? = some ins)
    (hf : Fires 3687 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 111) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3687))
  exact ev_st hpre hg (j := 111) (r := 3345) (src := 2229) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_111 (hpre : Pre P L mem0) (h : RefAt P g (.st 111) ⟨.store 129, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 129, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 111)) d' := by
  rw [nxt_st (j' := 112) rfl, Thread.next_store_129]
  exact st_next hpre (j := 111) (j' := 112) (site' := .store 130)
    (cond := Run.r3688_cond (valueOf ⟨.store 129, w, p, x⟩))
    (facts := Run.r3688_facts1 (valueOf ⟨.store 129, w, p, x⟩))
    (r := 3349) (k := 90112) (K := 90112) rfl rfl rfl rfl
    (fun _ hV hk => r3688_ptr hV hk) h

theorem ev_st_112 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 112) ⟨.store 130, w, p, x⟩) (hat : (code L g).AtD ⟨.store 130, w, p, x⟩ t)
    (hc : kernel.code[3692]? = some ins)
    (hf : Fires 3692 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 112) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3692))
  exact ev_st hpre hg (j := 112) (r := 3349) (src := 2230) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_112 (hpre : Pre P L mem0) (h : RefAt P g (.st 112) ⟨.store 130, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 130, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 112)) d' := by
  rw [nxt_st (j' := 113) rfl, Thread.next_store_130]
  exact st_next hpre (j := 112) (j' := 113) (site' := .store 131)
    (cond := Run.r3693_cond (valueOf ⟨.store 130, w, p, x⟩))
    (facts := Run.r3693_facts1 (valueOf ⟨.store 130, w, p, x⟩))
    (r := 3353) (k := 90144) (K := 90144) rfl rfl rfl rfl
    (fun _ hV hk => r3693_ptr hV hk) h

theorem ev_st_113 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 113) ⟨.store 131, w, p, x⟩) (hat : (code L g).AtD ⟨.store 131, w, p, x⟩ t)
    (hc : kernel.code[3697]? = some ins)
    (hf : Fires 3697 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 113) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3697))
  exact ev_st hpre hg (j := 113) (r := 3353) (src := 2231) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_113 (hpre : Pre P L mem0) (h : RefAt P g (.st 113) ⟨.store 131, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 131, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 113)) d' := by
  rw [nxt_st (j' := 114) rfl, Thread.next_store_131]
  exact st_next hpre (j := 113) (j' := 114) (site' := .store 132)
    (cond := Run.r3698_cond (valueOf ⟨.store 131, w, p, x⟩))
    (facts := Run.r3698_facts1 (valueOf ⟨.store 131, w, p, x⟩))
    (r := 3357) (k := 94208) (K := 94208) rfl rfl rfl rfl
    (fun _ hV hk => r3698_ptr hV hk) h

theorem ev_st_114 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 114) ⟨.store 132, w, p, x⟩) (hat : (code L g).AtD ⟨.store 132, w, p, x⟩ t)
    (hc : kernel.code[3702]? = some ins)
    (hf : Fires 3702 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 114) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3702))
  exact ev_st hpre hg (j := 114) (r := 3357) (src := 2232) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_114 (hpre : Pre P L mem0) (h : RefAt P g (.st 114) ⟨.store 132, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 132, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 114)) d' := by
  rw [nxt_st (j' := 115) rfl, Thread.next_store_132]
  exact st_next hpre (j := 114) (j' := 115) (site' := .store 133)
    (cond := Run.r3703_cond (valueOf ⟨.store 132, w, p, x⟩))
    (facts := Run.r3703_facts1 (valueOf ⟨.store 132, w, p, x⟩))
    (r := 3361) (k := 94240) (K := 94240) rfl rfl rfl rfl
    (fun _ hV hk => r3703_ptr hV hk) h

theorem ev_st_115 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 115) ⟨.store 133, w, p, x⟩) (hat : (code L g).AtD ⟨.store 133, w, p, x⟩ t)
    (hc : kernel.code[3707]? = some ins)
    (hf : Fires 3707 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 115) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3707))
  exact ev_st hpre hg (j := 115) (r := 3361) (src := 2233) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_115 (hpre : Pre P L mem0) (h : RefAt P g (.st 115) ⟨.store 133, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 133, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 115)) d' := by
  rw [nxt_st (j' := 116) rfl, Thread.next_store_133]
  exact st_next hpre (j := 115) (j' := 116) (site' := .store 134)
    (cond := Run.r3708_cond (valueOf ⟨.store 133, w, p, x⟩))
    (facts := Run.r3708_facts1 (valueOf ⟨.store 133, w, p, x⟩))
    (r := 3365) (k := 90368) (K := 90368) rfl rfl rfl rfl
    (fun _ hV hk => r3708_ptr hV hk) h

theorem ev_st_116 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 116) ⟨.store 134, w, p, x⟩) (hat : (code L g).AtD ⟨.store 134, w, p, x⟩ t)
    (hc : kernel.code[3712]? = some ins)
    (hf : Fires 3712 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 116) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3712))
  exact ev_st hpre hg (j := 116) (r := 3365) (src := 2234) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_116 (hpre : Pre P L mem0) (h : RefAt P g (.st 116) ⟨.store 134, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 134, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 116)) d' := by
  rw [nxt_st (j' := 117) rfl, Thread.next_store_134]
  exact st_next hpre (j := 116) (j' := 117) (site' := .store 135)
    (cond := Run.r3713_cond (valueOf ⟨.store 134, w, p, x⟩))
    (facts := Run.r3713_facts1 (valueOf ⟨.store 134, w, p, x⟩))
    (r := 3369) (k := 90400) (K := 90400) rfl rfl rfl rfl
    (fun _ hV hk => r3713_ptr hV hk) h

theorem ev_st_117 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 117) ⟨.store 135, w, p, x⟩) (hat : (code L g).AtD ⟨.store 135, w, p, x⟩ t)
    (hc : kernel.code[3717]? = some ins)
    (hf : Fires 3717 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 117) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3717))
  exact ev_st hpre hg (j := 117) (r := 3369) (src := 2235) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_117 (hpre : Pre P L mem0) (h : RefAt P g (.st 117) ⟨.store 135, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 135, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 117)) d' := by
  rw [nxt_st (j' := 118) rfl, Thread.next_store_135]
  exact st_next hpre (j := 117) (j' := 118) (site' := .store 136)
    (cond := Run.r3718_cond (valueOf ⟨.store 135, w, p, x⟩))
    (facts := Run.r3718_facts1 (valueOf ⟨.store 135, w, p, x⟩))
    (r := 3373) (k := 94464) (K := 94464) rfl rfl rfl rfl
    (fun _ hV hk => r3718_ptr hV hk) h

theorem ev_st_118 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 118) ⟨.store 136, w, p, x⟩) (hat : (code L g).AtD ⟨.store 136, w, p, x⟩ t)
    (hc : kernel.code[3722]? = some ins)
    (hf : Fires 3722 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 118) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3722))
  exact ev_st hpre hg (j := 118) (r := 3373) (src := 2236) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_118 (hpre : Pre P L mem0) (h : RefAt P g (.st 118) ⟨.store 136, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 136, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 118)) d' := by
  rw [nxt_st (j' := 119) rfl, Thread.next_store_136]
  exact st_next hpre (j := 118) (j' := 119) (site' := .store 137)
    (cond := Run.r3723_cond (valueOf ⟨.store 136, w, p, x⟩))
    (facts := Run.r3723_facts1 (valueOf ⟨.store 136, w, p, x⟩))
    (r := 3377) (k := 94496) (K := 94496) rfl rfl rfl rfl
    (fun _ hV hk => r3723_ptr hV hk) h

theorem ev_st_119 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 119) ⟨.store 137, w, p, x⟩) (hat : (code L g).AtD ⟨.store 137, w, p, x⟩ t)
    (hc : kernel.code[3727]? = some ins)
    (hf : Fires 3727 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 119) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3727))
  exact ev_st hpre hg (j := 119) (r := 3377) (src := 2237) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_119 (hpre : Pre P L mem0) (h : RefAt P g (.st 119) ⟨.store 137, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 137, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 119)) d' := by
  rw [nxt_st (j' := 120) rfl, Thread.next_store_137]
  exact st_next hpre (j := 119) (j' := 120) (site' := .store 138)
    (cond := Run.r3728_cond (valueOf ⟨.store 137, w, p, x⟩))
    (facts := Run.r3728_facts1 (valueOf ⟨.store 137, w, p, x⟩))
    (r := 3381) (k := 90624) (K := 90624) rfl rfl rfl rfl
    (fun _ hV hk => r3728_ptr hV hk) h

theorem ev_st_120 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 120) ⟨.store 138, w, p, x⟩) (hat : (code L g).AtD ⟨.store 138, w, p, x⟩ t)
    (hc : kernel.code[3732]? = some ins)
    (hf : Fires 3732 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 120) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3732))
  exact ev_st hpre hg (j := 120) (r := 3381) (src := 2238) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_120 (hpre : Pre P L mem0) (h : RefAt P g (.st 120) ⟨.store 138, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 138, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 120)) d' := by
  rw [nxt_st (j' := 121) rfl, Thread.next_store_138]
  exact st_next hpre (j := 120) (j' := 121) (site' := .store 139)
    (cond := Run.r3733_cond (valueOf ⟨.store 138, w, p, x⟩))
    (facts := Run.r3733_facts1 (valueOf ⟨.store 138, w, p, x⟩))
    (r := 3385) (k := 90656) (K := 90656) rfl rfl rfl rfl
    (fun _ hV hk => r3733_ptr hV hk) h

theorem ev_st_121 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 121) ⟨.store 139, w, p, x⟩) (hat : (code L g).AtD ⟨.store 139, w, p, x⟩ t)
    (hc : kernel.code[3737]? = some ins)
    (hf : Fires 3737 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 121) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3737))
  exact ev_st hpre hg (j := 121) (r := 3385) (src := 2239) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_121 (hpre : Pre P L mem0) (h : RefAt P g (.st 121) ⟨.store 139, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 139, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 121)) d' := by
  rw [nxt_st (j' := 122) rfl, Thread.next_store_139]
  exact st_next hpre (j := 121) (j' := 122) (site' := .store 140)
    (cond := Run.r3738_cond (valueOf ⟨.store 139, w, p, x⟩))
    (facts := Run.r3738_facts1 (valueOf ⟨.store 139, w, p, x⟩))
    (r := 3389) (k := 94720) (K := 94720) rfl rfl rfl rfl
    (fun _ hV hk => r3738_ptr hV hk) h

theorem ev_st_122 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 122) ⟨.store 140, w, p, x⟩) (hat : (code L g).AtD ⟨.store 140, w, p, x⟩ t)
    (hc : kernel.code[3742]? = some ins)
    (hf : Fires 3742 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 122) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3742))
  exact ev_st hpre hg (j := 122) (r := 3389) (src := 2240) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_122 (hpre : Pre P L mem0) (h : RefAt P g (.st 122) ⟨.store 140, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 140, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 122)) d' := by
  rw [nxt_st (j' := 123) rfl, Thread.next_store_140]
  exact st_next hpre (j := 122) (j' := 123) (site' := .store 141)
    (cond := Run.r3743_cond (valueOf ⟨.store 140, w, p, x⟩))
    (facts := Run.r3743_facts1 (valueOf ⟨.store 140, w, p, x⟩))
    (r := 3393) (k := 94752) (K := 94752) rfl rfl rfl rfl
    (fun _ hV hk => r3743_ptr hV hk) h

theorem ev_st_123 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 123) ⟨.store 141, w, p, x⟩) (hat : (code L g).AtD ⟨.store 141, w, p, x⟩ t)
    (hc : kernel.code[3747]? = some ins)
    (hf : Fires 3747 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 123) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3747))
  exact ev_st hpre hg (j := 123) (r := 3393) (src := 2241) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_123 (hpre : Pre P L mem0) (h : RefAt P g (.st 123) ⟨.store 141, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 141, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 123)) d' := by
  rw [nxt_st (j' := 124) rfl, Thread.next_store_141]
  exact st_next hpre (j := 123) (j' := 124) (site' := .store 142)
    (cond := Run.r3748_cond (valueOf ⟨.store 141, w, p, x⟩))
    (facts := Run.r3748_facts1 (valueOf ⟨.store 141, w, p, x⟩))
    (r := 3397) (k := 90880) (K := 90880) rfl rfl rfl rfl
    (fun _ hV hk => r3748_ptr hV hk) h

theorem ev_st_124 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 124) ⟨.store 142, w, p, x⟩) (hat : (code L g).AtD ⟨.store 142, w, p, x⟩ t)
    (hc : kernel.code[3752]? = some ins)
    (hf : Fires 3752 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 124) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3752))
  exact ev_st hpre hg (j := 124) (r := 3397) (src := 2242) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_124 (hpre : Pre P L mem0) (h : RefAt P g (.st 124) ⟨.store 142, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 142, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 124)) d' := by
  rw [nxt_st (j' := 125) rfl, Thread.next_store_142]
  exact st_next hpre (j := 124) (j' := 125) (site' := .store 143)
    (cond := Run.r3753_cond (valueOf ⟨.store 142, w, p, x⟩))
    (facts := Run.r3753_facts1 (valueOf ⟨.store 142, w, p, x⟩))
    (r := 3401) (k := 90912) (K := 90912) rfl rfl rfl rfl
    (fun _ hV hk => r3753_ptr hV hk) h

theorem ev_st_125 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 125) ⟨.store 143, w, p, x⟩) (hat : (code L g).AtD ⟨.store 143, w, p, x⟩ t)
    (hc : kernel.code[3757]? = some ins)
    (hf : Fires 3757 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 125) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3757))
  exact ev_st hpre hg (j := 125) (r := 3401) (src := 2243) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_125 (hpre : Pre P L mem0) (h : RefAt P g (.st 125) ⟨.store 143, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 143, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 125)) d' := by
  rw [nxt_st (j' := 126) rfl, Thread.next_store_143]
  exact st_next hpre (j := 125) (j' := 126) (site' := .store 144)
    (cond := Run.r3758_cond (valueOf ⟨.store 143, w, p, x⟩))
    (facts := Run.r3758_facts1 (valueOf ⟨.store 143, w, p, x⟩))
    (r := 3405) (k := 94976) (K := 94976) rfl rfl rfl rfl
    (fun _ hV hk => r3758_ptr hV hk) h

theorem ev_st_126 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 126) ⟨.store 144, w, p, x⟩) (hat : (code L g).AtD ⟨.store 144, w, p, x⟩ t)
    (hc : kernel.code[3762]? = some ins)
    (hf : Fires 3762 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 126) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3762))
  exact ev_st hpre hg (j := 126) (r := 3405) (src := 2244) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_126 (hpre : Pre P L mem0) (h : RefAt P g (.st 126) ⟨.store 144, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 144, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 126)) d' := by
  rw [nxt_st (j' := 127) rfl, Thread.next_store_144]
  exact st_next hpre (j := 126) (j' := 127) (site' := .store 145)
    (cond := Run.r3763_cond (valueOf ⟨.store 144, w, p, x⟩))
    (facts := Run.r3763_facts1 (valueOf ⟨.store 144, w, p, x⟩))
    (r := 3409) (k := 95008) (K := 95008) rfl rfl rfl rfl
    (fun _ hV hk => r3763_ptr hV hk) h

theorem ev_st_127 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.st 127) ⟨.store 145, w, p, x⟩) (hat : (code L g).AtD ⟨.store 145, w, p, x⟩ t)
    (hc : kernel.code[3767]? = some ins)
    (hf : Fires 3767 (eventTmpl Assumptions.all L g t ins.op) e o) : EvX P L g (.st 127) x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3767))
  exact ev_st hpre hg (j := 127) (r := 3409) (src := 2245) hf hat (by lit_mem) (by lit_mem)
    rfl rfl h

theorem next_st_127 (hpre : Pre P L mem0) (h : RefAt P g (.st 127) ⟨.store 145, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.store 145, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st 127)) d' := by
  rw [nxt_st_last]
  exact ⟨_, Thread.next_store_145 w p x e, st_last h⟩

/-! ### The tensor stores -/

theorem ev_ts_0 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 0) ⟨.tensorCopy 242, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 242, w, p, x⟩ t) (hc : kernel.code[3786]? = some ins)
    (hf : Fires 3786 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 0) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3786))
  exact ev_ts hpre hg (i := 0) (src := 2054) (rc := 2055) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_0 (hpre : Pre P L mem0) (h : RefAt P g (.ts 0) ⟨.tensorCopy 242, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 242, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 0)) d' := by
  rw [nxt_ts (i' := 1) rfl]
  exact ⟨_, Thread.next_tensorCopy_242 w p x e, ts_next hpre (i := 0) (i' := 1)
    (site' := .tensorCopy 243) (rs := 2057) (rc := 2058)
    (off := 36864) (c := 8) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_1 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 1) ⟨.tensorCopy 243, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 243, w, p, x⟩ t) (hc : kernel.code[3789]? = some ins)
    (hf : Fires 3789 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 1) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3789))
  exact ev_ts hpre hg (i := 1) (src := 2057) (rc := 2058) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_1 (hpre : Pre P L mem0) (h : RefAt P g (.ts 1) ⟨.tensorCopy 243, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 243, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 1)) d' := by
  rw [nxt_ts (i' := 2) rfl]
  exact ⟨_, Thread.next_tensorCopy_243 w p x e, ts_next hpre (i := 1) (i' := 2)
    (site' := .tensorCopy 244) (rs := 2059) (rc := 2060)
    (off := 40960) (c := 16) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_2 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 2) ⟨.tensorCopy 244, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 244, w, p, x⟩ t) (hc : kernel.code[3792]? = some ins)
    (hf : Fires 3792 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 2) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3792))
  exact ev_ts hpre hg (i := 2) (src := 2059) (rc := 2060) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_2 (hpre : Pre P L mem0) (h : RefAt P g (.ts 2) ⟨.tensorCopy 244, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 244, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 2)) d' := by
  rw [nxt_ts (i' := 3) rfl]
  exact ⟨_, Thread.next_tensorCopy_244 w p x e, ts_next hpre (i := 2) (i' := 3)
    (site' := .tensorCopy 245) (rs := 2061) (rc := 2062)
    (off := 45056) (c := 24) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_3 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 3) ⟨.tensorCopy 245, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 245, w, p, x⟩ t) (hc : kernel.code[3795]? = some ins)
    (hf : Fires 3795 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 3) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3795))
  exact ev_ts hpre hg (i := 3) (src := 2061) (rc := 2062) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_3 (hpre : Pre P L mem0) (h : RefAt P g (.ts 3) ⟨.tensorCopy 245, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 245, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 3)) d' := by
  rw [nxt_ts (i' := 4) rfl]
  exact ⟨_, Thread.next_tensorCopy_245 w p x e, ts_next hpre (i := 3) (i' := 4)
    (site' := .tensorCopy 246) (rs := 2063) (rc := 2064)
    (off := 49152) (c := 32) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_4 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 4) ⟨.tensorCopy 246, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 246, w, p, x⟩ t) (hc : kernel.code[3798]? = some ins)
    (hf : Fires 3798 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 4) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3798))
  exact ev_ts hpre hg (i := 4) (src := 2063) (rc := 2064) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_4 (hpre : Pre P L mem0) (h : RefAt P g (.ts 4) ⟨.tensorCopy 246, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 246, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 4)) d' := by
  rw [nxt_ts (i' := 5) rfl]
  exact ⟨_, Thread.next_tensorCopy_246 w p x e, ts_next hpre (i := 4) (i' := 5)
    (site' := .tensorCopy 247) (rs := 2065) (rc := 2066)
    (off := 53248) (c := 40) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_5 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 5) ⟨.tensorCopy 247, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 247, w, p, x⟩ t) (hc : kernel.code[3801]? = some ins)
    (hf : Fires 3801 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 5) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3801))
  exact ev_ts hpre hg (i := 5) (src := 2065) (rc := 2066) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_5 (hpre : Pre P L mem0) (h : RefAt P g (.ts 5) ⟨.tensorCopy 247, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 247, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 5)) d' := by
  rw [nxt_ts (i' := 6) rfl]
  exact ⟨_, Thread.next_tensorCopy_247 w p x e, ts_next hpre (i := 5) (i' := 6)
    (site' := .tensorCopy 248) (rs := 2067) (rc := 2068)
    (off := 57344) (c := 48) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_6 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 6) ⟨.tensorCopy 248, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 248, w, p, x⟩ t) (hc : kernel.code[3804]? = some ins)
    (hf : Fires 3804 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 6) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3804))
  exact ev_ts hpre hg (i := 6) (src := 2067) (rc := 2068) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_6 (hpre : Pre P L mem0) (h : RefAt P g (.ts 6) ⟨.tensorCopy 248, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 248, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 6)) d' := by
  rw [nxt_ts (i' := 7) rfl]
  exact ⟨_, Thread.next_tensorCopy_248 w p x e, ts_next hpre (i := 6) (i' := 7)
    (site' := .tensorCopy 249) (rs := 2069) (rc := 2070)
    (off := 61440) (c := 56) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_7 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 7) ⟨.tensorCopy 249, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 249, w, p, x⟩ t) (hc : kernel.code[3807]? = some ins)
    (hf : Fires 3807 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 7) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3807))
  exact ev_ts hpre hg (i := 7) (src := 2069) (rc := 2070) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_7 (hpre : Pre P L mem0) (h : RefAt P g (.ts 7) ⟨.tensorCopy 249, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 249, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 7)) d' := by
  rw [nxt_ts (i' := 8) rfl]
  exact ⟨_, Thread.next_tensorCopy_249 w p x e, ts_next hpre (i := 7) (i' := 8)
    (site' := .tensorCopy 250) (rs := 2071) (rc := 2072)
    (off := 65536) (c := 64) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_8 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 8) ⟨.tensorCopy 250, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 250, w, p, x⟩ t) (hc : kernel.code[3810]? = some ins)
    (hf : Fires 3810 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 8) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3810))
  exact ev_ts hpre hg (i := 8) (src := 2071) (rc := 2072) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_8 (hpre : Pre P L mem0) (h : RefAt P g (.ts 8) ⟨.tensorCopy 250, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 250, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 8)) d' := by
  rw [nxt_ts (i' := 9) rfl]
  exact ⟨_, Thread.next_tensorCopy_250 w p x e, ts_next hpre (i := 8) (i' := 9)
    (site' := .tensorCopy 251) (rs := 2073) (rc := 2074)
    (off := 69632) (c := 72) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_9 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 9) ⟨.tensorCopy 251, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 251, w, p, x⟩ t) (hc : kernel.code[3813]? = some ins)
    (hf : Fires 3813 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 9) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3813))
  exact ev_ts hpre hg (i := 9) (src := 2073) (rc := 2074) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_9 (hpre : Pre P L mem0) (h : RefAt P g (.ts 9) ⟨.tensorCopy 251, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 251, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 9)) d' := by
  rw [nxt_ts (i' := 10) rfl]
  exact ⟨_, Thread.next_tensorCopy_251 w p x e, ts_next hpre (i := 9) (i' := 10)
    (site' := .tensorCopy 252) (rs := 2075) (rc := 2076)
    (off := 73728) (c := 80) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_10 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 10) ⟨.tensorCopy 252, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 252, w, p, x⟩ t) (hc : kernel.code[3816]? = some ins)
    (hf : Fires 3816 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 10) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3816))
  exact ev_ts hpre hg (i := 10) (src := 2075) (rc := 2076) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_10 (hpre : Pre P L mem0) (h : RefAt P g (.ts 10) ⟨.tensorCopy 252, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 252, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 10)) d' := by
  rw [nxt_ts (i' := 11) rfl]
  exact ⟨_, Thread.next_tensorCopy_252 w p x e, ts_next hpre (i := 10) (i' := 11)
    (site' := .tensorCopy 253) (rs := 2077) (rc := 2078)
    (off := 77824) (c := 88) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_11 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 11) ⟨.tensorCopy 253, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 253, w, p, x⟩ t) (hc : kernel.code[3819]? = some ins)
    (hf : Fires 3819 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 11) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3819))
  exact ev_ts hpre hg (i := 11) (src := 2077) (rc := 2078) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_11 (hpre : Pre P L mem0) (h : RefAt P g (.ts 11) ⟨.tensorCopy 253, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 253, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 11)) d' := by
  rw [nxt_ts (i' := 12) rfl]
  exact ⟨_, Thread.next_tensorCopy_253 w p x e, ts_next hpre (i := 11) (i' := 12)
    (site' := .tensorCopy 254) (rs := 2079) (rc := 2080)
    (off := 81920) (c := 96) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_12 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 12) ⟨.tensorCopy 254, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 254, w, p, x⟩ t) (hc : kernel.code[3822]? = some ins)
    (hf : Fires 3822 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 12) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3822))
  exact ev_ts hpre hg (i := 12) (src := 2079) (rc := 2080) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_12 (hpre : Pre P L mem0) (h : RefAt P g (.ts 12) ⟨.tensorCopy 254, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 254, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 12)) d' := by
  rw [nxt_ts (i' := 13) rfl]
  exact ⟨_, Thread.next_tensorCopy_254 w p x e, ts_next hpre (i := 12) (i' := 13)
    (site' := .tensorCopy 255) (rs := 2081) (rc := 2082)
    (off := 86016) (c := 104) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_13 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 13) ⟨.tensorCopy 255, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 255, w, p, x⟩ t) (hc : kernel.code[3825]? = some ins)
    (hf : Fires 3825 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 13) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3825))
  exact ev_ts hpre hg (i := 13) (src := 2081) (rc := 2082) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_13 (hpre : Pre P L mem0) (h : RefAt P g (.ts 13) ⟨.tensorCopy 255, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 255, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 13)) d' := by
  rw [nxt_ts (i' := 14) rfl]
  exact ⟨_, Thread.next_tensorCopy_255 w p x e, ts_next hpre (i := 13) (i' := 14)
    (site' := .tensorCopy 256) (rs := 2083) (rc := 2084)
    (off := 90112) (c := 112) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_14 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 14) ⟨.tensorCopy 256, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 256, w, p, x⟩ t) (hc : kernel.code[3828]? = some ins)
    (hf : Fires 3828 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 14) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3828))
  exact ev_ts hpre hg (i := 14) (src := 2083) (rc := 2084) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_14 (hpre : Pre P L mem0) (h : RefAt P g (.ts 14) ⟨.tensorCopy 256, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 256, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 14)) d' := by
  rw [nxt_ts (i' := 15) rfl]
  exact ⟨_, Thread.next_tensorCopy_256 w p x e, ts_next hpre (i := 14) (i' := 15)
    (site' := .tensorCopy 257) (rs := 2085) (rc := 2086)
    (off := 94208) (c := 120) (by decide) rfl rfl rfl rfl rfl h⟩

theorem ev_ts_15 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g (.ts 15) ⟨.tensorCopy 257, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 257, w, p, x⟩ t) (hc : kernel.code[3831]? = some ins)
    (hf : Fires 3831 (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g (.ts 15) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (cert_code% 3831))
  exact ev_ts hpre hg (i := 15) (src := 2085) (rc := 2086) hf hat (by lit_mem) (by lit_mem)
    (by lit_mem) (by lit_mem) (by lit_mem) rfl rfl rfl rfl h

theorem next_ts_15 (hpre : Pre P L mem0) (h : RefAt P g (.ts 15) ⟨.tensorCopy 257, w, p, x⟩)
    (e : Event) : ∃ d', Thread.next L g ⟨.tensorCopy 257, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts 15)) d' := by
  rw [nxt_ts_last]
  exact ⟨_, Thread.next_tensorCopy_257 w p x e, ts_last h⟩

/-! ### By position -/

set_option maxRecDepth 8000 in
/-- **The exact event of every store.** -/
theorem ev_st_at (hpre : Pre P L mem0) (hg : g < L.threads) (j : Fin 128)
    (h : RefAt P g (.st j) ⟨(Pos.st j).site, w, p, x⟩)
    (hat : (code L g).AtD ⟨(Pos.st j).site, w, p, x⟩ t)
    (hc : kernel.code[(Pos.st j).site.pc]? = some ins)
    (hf : Fires (Pos.st j).site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    EvX P L g (.st j) x e := by
  fin_cases j
  · exact ev_st_0 hpre hg h hat hc hf
  · exact ev_st_1 hpre hg h hat hc hf
  · exact ev_st_2 hpre hg h hat hc hf
  · exact ev_st_3 hpre hg h hat hc hf
  · exact ev_st_4 hpre hg h hat hc hf
  · exact ev_st_5 hpre hg h hat hc hf
  · exact ev_st_6 hpre hg h hat hc hf
  · exact ev_st_7 hpre hg h hat hc hf
  · exact ev_st_8 hpre hg h hat hc hf
  · exact ev_st_9 hpre hg h hat hc hf
  · exact ev_st_10 hpre hg h hat hc hf
  · exact ev_st_11 hpre hg h hat hc hf
  · exact ev_st_12 hpre hg h hat hc hf
  · exact ev_st_13 hpre hg h hat hc hf
  · exact ev_st_14 hpre hg h hat hc hf
  · exact ev_st_15 hpre hg h hat hc hf
  · exact ev_st_16 hpre hg h hat hc hf
  · exact ev_st_17 hpre hg h hat hc hf
  · exact ev_st_18 hpre hg h hat hc hf
  · exact ev_st_19 hpre hg h hat hc hf
  · exact ev_st_20 hpre hg h hat hc hf
  · exact ev_st_21 hpre hg h hat hc hf
  · exact ev_st_22 hpre hg h hat hc hf
  · exact ev_st_23 hpre hg h hat hc hf
  · exact ev_st_24 hpre hg h hat hc hf
  · exact ev_st_25 hpre hg h hat hc hf
  · exact ev_st_26 hpre hg h hat hc hf
  · exact ev_st_27 hpre hg h hat hc hf
  · exact ev_st_28 hpre hg h hat hc hf
  · exact ev_st_29 hpre hg h hat hc hf
  · exact ev_st_30 hpre hg h hat hc hf
  · exact ev_st_31 hpre hg h hat hc hf
  · exact ev_st_32 hpre hg h hat hc hf
  · exact ev_st_33 hpre hg h hat hc hf
  · exact ev_st_34 hpre hg h hat hc hf
  · exact ev_st_35 hpre hg h hat hc hf
  · exact ev_st_36 hpre hg h hat hc hf
  · exact ev_st_37 hpre hg h hat hc hf
  · exact ev_st_38 hpre hg h hat hc hf
  · exact ev_st_39 hpre hg h hat hc hf
  · exact ev_st_40 hpre hg h hat hc hf
  · exact ev_st_41 hpre hg h hat hc hf
  · exact ev_st_42 hpre hg h hat hc hf
  · exact ev_st_43 hpre hg h hat hc hf
  · exact ev_st_44 hpre hg h hat hc hf
  · exact ev_st_45 hpre hg h hat hc hf
  · exact ev_st_46 hpre hg h hat hc hf
  · exact ev_st_47 hpre hg h hat hc hf
  · exact ev_st_48 hpre hg h hat hc hf
  · exact ev_st_49 hpre hg h hat hc hf
  · exact ev_st_50 hpre hg h hat hc hf
  · exact ev_st_51 hpre hg h hat hc hf
  · exact ev_st_52 hpre hg h hat hc hf
  · exact ev_st_53 hpre hg h hat hc hf
  · exact ev_st_54 hpre hg h hat hc hf
  · exact ev_st_55 hpre hg h hat hc hf
  · exact ev_st_56 hpre hg h hat hc hf
  · exact ev_st_57 hpre hg h hat hc hf
  · exact ev_st_58 hpre hg h hat hc hf
  · exact ev_st_59 hpre hg h hat hc hf
  · exact ev_st_60 hpre hg h hat hc hf
  · exact ev_st_61 hpre hg h hat hc hf
  · exact ev_st_62 hpre hg h hat hc hf
  · exact ev_st_63 hpre hg h hat hc hf
  · exact ev_st_64 hpre hg h hat hc hf
  · exact ev_st_65 hpre hg h hat hc hf
  · exact ev_st_66 hpre hg h hat hc hf
  · exact ev_st_67 hpre hg h hat hc hf
  · exact ev_st_68 hpre hg h hat hc hf
  · exact ev_st_69 hpre hg h hat hc hf
  · exact ev_st_70 hpre hg h hat hc hf
  · exact ev_st_71 hpre hg h hat hc hf
  · exact ev_st_72 hpre hg h hat hc hf
  · exact ev_st_73 hpre hg h hat hc hf
  · exact ev_st_74 hpre hg h hat hc hf
  · exact ev_st_75 hpre hg h hat hc hf
  · exact ev_st_76 hpre hg h hat hc hf
  · exact ev_st_77 hpre hg h hat hc hf
  · exact ev_st_78 hpre hg h hat hc hf
  · exact ev_st_79 hpre hg h hat hc hf
  · exact ev_st_80 hpre hg h hat hc hf
  · exact ev_st_81 hpre hg h hat hc hf
  · exact ev_st_82 hpre hg h hat hc hf
  · exact ev_st_83 hpre hg h hat hc hf
  · exact ev_st_84 hpre hg h hat hc hf
  · exact ev_st_85 hpre hg h hat hc hf
  · exact ev_st_86 hpre hg h hat hc hf
  · exact ev_st_87 hpre hg h hat hc hf
  · exact ev_st_88 hpre hg h hat hc hf
  · exact ev_st_89 hpre hg h hat hc hf
  · exact ev_st_90 hpre hg h hat hc hf
  · exact ev_st_91 hpre hg h hat hc hf
  · exact ev_st_92 hpre hg h hat hc hf
  · exact ev_st_93 hpre hg h hat hc hf
  · exact ev_st_94 hpre hg h hat hc hf
  · exact ev_st_95 hpre hg h hat hc hf
  · exact ev_st_96 hpre hg h hat hc hf
  · exact ev_st_97 hpre hg h hat hc hf
  · exact ev_st_98 hpre hg h hat hc hf
  · exact ev_st_99 hpre hg h hat hc hf
  · exact ev_st_100 hpre hg h hat hc hf
  · exact ev_st_101 hpre hg h hat hc hf
  · exact ev_st_102 hpre hg h hat hc hf
  · exact ev_st_103 hpre hg h hat hc hf
  · exact ev_st_104 hpre hg h hat hc hf
  · exact ev_st_105 hpre hg h hat hc hf
  · exact ev_st_106 hpre hg h hat hc hf
  · exact ev_st_107 hpre hg h hat hc hf
  · exact ev_st_108 hpre hg h hat hc hf
  · exact ev_st_109 hpre hg h hat hc hf
  · exact ev_st_110 hpre hg h hat hc hf
  · exact ev_st_111 hpre hg h hat hc hf
  · exact ev_st_112 hpre hg h hat hc hf
  · exact ev_st_113 hpre hg h hat hc hf
  · exact ev_st_114 hpre hg h hat hc hf
  · exact ev_st_115 hpre hg h hat hc hf
  · exact ev_st_116 hpre hg h hat hc hf
  · exact ev_st_117 hpre hg h hat hc hf
  · exact ev_st_118 hpre hg h hat hc hf
  · exact ev_st_119 hpre hg h hat hc hf
  · exact ev_st_120 hpre hg h hat hc hf
  · exact ev_st_121 hpre hg h hat hc hf
  · exact ev_st_122 hpre hg h hat hc hf
  · exact ev_st_123 hpre hg h hat hc hf
  · exact ev_st_124 hpre hg h hat hc hf
  · exact ev_st_125 hpre hg h hat hc hf
  · exact ev_st_126 hpre hg h hat hc hf
  · exact ev_st_127 hpre hg h hat hc hf

set_option maxRecDepth 8000 in
/-- **The successor of every store**: a state (the pointer run of the next store continues)
at the next position, whatever the event. -/
theorem next_st_at (hpre : Pre P L mem0) (j : Fin 128)
    (h : RefAt P g (.st j) ⟨(Pos.st j).site, w, p, x⟩) (e : Event) :
    ∃ d', Thread.next L g ⟨(Pos.st j).site, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.st j)) d' := by
  fin_cases j
  · exact next_st_0 hpre h e
  · exact next_st_1 hpre h e
  · exact next_st_2 hpre h e
  · exact next_st_3 hpre h e
  · exact next_st_4 hpre h e
  · exact next_st_5 hpre h e
  · exact next_st_6 hpre h e
  · exact next_st_7 hpre h e
  · exact next_st_8 hpre h e
  · exact next_st_9 hpre h e
  · exact next_st_10 hpre h e
  · exact next_st_11 hpre h e
  · exact next_st_12 hpre h e
  · exact next_st_13 hpre h e
  · exact next_st_14 hpre h e
  · exact next_st_15 hpre h e
  · exact next_st_16 hpre h e
  · exact next_st_17 hpre h e
  · exact next_st_18 hpre h e
  · exact next_st_19 hpre h e
  · exact next_st_20 hpre h e
  · exact next_st_21 hpre h e
  · exact next_st_22 hpre h e
  · exact next_st_23 hpre h e
  · exact next_st_24 hpre h e
  · exact next_st_25 hpre h e
  · exact next_st_26 hpre h e
  · exact next_st_27 hpre h e
  · exact next_st_28 hpre h e
  · exact next_st_29 hpre h e
  · exact next_st_30 hpre h e
  · exact next_st_31 hpre h e
  · exact next_st_32 hpre h e
  · exact next_st_33 hpre h e
  · exact next_st_34 hpre h e
  · exact next_st_35 hpre h e
  · exact next_st_36 hpre h e
  · exact next_st_37 hpre h e
  · exact next_st_38 hpre h e
  · exact next_st_39 hpre h e
  · exact next_st_40 hpre h e
  · exact next_st_41 hpre h e
  · exact next_st_42 hpre h e
  · exact next_st_43 hpre h e
  · exact next_st_44 hpre h e
  · exact next_st_45 hpre h e
  · exact next_st_46 hpre h e
  · exact next_st_47 hpre h e
  · exact next_st_48 hpre h e
  · exact next_st_49 hpre h e
  · exact next_st_50 hpre h e
  · exact next_st_51 hpre h e
  · exact next_st_52 hpre h e
  · exact next_st_53 hpre h e
  · exact next_st_54 hpre h e
  · exact next_st_55 hpre h e
  · exact next_st_56 hpre h e
  · exact next_st_57 hpre h e
  · exact next_st_58 hpre h e
  · exact next_st_59 hpre h e
  · exact next_st_60 hpre h e
  · exact next_st_61 hpre h e
  · exact next_st_62 hpre h e
  · exact next_st_63 hpre h e
  · exact next_st_64 hpre h e
  · exact next_st_65 hpre h e
  · exact next_st_66 hpre h e
  · exact next_st_67 hpre h e
  · exact next_st_68 hpre h e
  · exact next_st_69 hpre h e
  · exact next_st_70 hpre h e
  · exact next_st_71 hpre h e
  · exact next_st_72 hpre h e
  · exact next_st_73 hpre h e
  · exact next_st_74 hpre h e
  · exact next_st_75 hpre h e
  · exact next_st_76 hpre h e
  · exact next_st_77 hpre h e
  · exact next_st_78 hpre h e
  · exact next_st_79 hpre h e
  · exact next_st_80 hpre h e
  · exact next_st_81 hpre h e
  · exact next_st_82 hpre h e
  · exact next_st_83 hpre h e
  · exact next_st_84 hpre h e
  · exact next_st_85 hpre h e
  · exact next_st_86 hpre h e
  · exact next_st_87 hpre h e
  · exact next_st_88 hpre h e
  · exact next_st_89 hpre h e
  · exact next_st_90 hpre h e
  · exact next_st_91 hpre h e
  · exact next_st_92 hpre h e
  · exact next_st_93 hpre h e
  · exact next_st_94 hpre h e
  · exact next_st_95 hpre h e
  · exact next_st_96 hpre h e
  · exact next_st_97 hpre h e
  · exact next_st_98 hpre h e
  · exact next_st_99 hpre h e
  · exact next_st_100 hpre h e
  · exact next_st_101 hpre h e
  · exact next_st_102 hpre h e
  · exact next_st_103 hpre h e
  · exact next_st_104 hpre h e
  · exact next_st_105 hpre h e
  · exact next_st_106 hpre h e
  · exact next_st_107 hpre h e
  · exact next_st_108 hpre h e
  · exact next_st_109 hpre h e
  · exact next_st_110 hpre h e
  · exact next_st_111 hpre h e
  · exact next_st_112 hpre h e
  · exact next_st_113 hpre h e
  · exact next_st_114 hpre h e
  · exact next_st_115 hpre h e
  · exact next_st_116 hpre h e
  · exact next_st_117 hpre h e
  · exact next_st_118 hpre h e
  · exact next_st_119 hpre h e
  · exact next_st_120 hpre h e
  · exact next_st_121 hpre h e
  · exact next_st_122 hpre h e
  · exact next_st_123 hpre h e
  · exact next_st_124 hpre h e
  · exact next_st_125 hpre h e
  · exact next_st_126 hpre h e
  · exact next_st_127 hpre h e

/-- **The event of every tensor store.** -/
theorem ev_ts_at (hpre : Pre P L mem0) (hg : g < L.threads) (i : Fin 16)
    (h : RefAt P g (.ts i) ⟨(Pos.ts i).site, w, p, x⟩)
    (hat : (code L g).AtD ⟨(Pos.ts i).site, w, p, x⟩ t)
    (hc : kernel.code[(Pos.ts i).site.pc]? = some ins)
    (hf : Fires (Pos.ts i).site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.ts i) e := by
  fin_cases i
  · exact ev_ts_0 hpre hg h hat hc hf
  · exact ev_ts_1 hpre hg h hat hc hf
  · exact ev_ts_2 hpre hg h hat hc hf
  · exact ev_ts_3 hpre hg h hat hc hf
  · exact ev_ts_4 hpre hg h hat hc hf
  · exact ev_ts_5 hpre hg h hat hc hf
  · exact ev_ts_6 hpre hg h hat hc hf
  · exact ev_ts_7 hpre hg h hat hc hf
  · exact ev_ts_8 hpre hg h hat hc hf
  · exact ev_ts_9 hpre hg h hat hc hf
  · exact ev_ts_10 hpre hg h hat hc hf
  · exact ev_ts_11 hpre hg h hat hc hf
  · exact ev_ts_12 hpre hg h hat hc hf
  · exact ev_ts_13 hpre hg h hat hc hf
  · exact ev_ts_14 hpre hg h hat hc hf
  · exact ev_ts_15 hpre hg h hat hc hf

/-- **The successor of every tensor store.** -/
theorem next_ts_at (hpre : Pre P L mem0) (i : Fin 16)
    (h : RefAt P g (.ts i) ⟨(Pos.ts i).site, w, p, x⟩) (e : Event) :
    ∃ d', Thread.next L g ⟨(Pos.ts i).site, w, p, x⟩ e = some (some d') ∧
      RefAt P g (nxt g (.ts i)) d' := by
  fin_cases i
  · exact next_ts_0 hpre h e
  · exact next_ts_1 hpre h e
  · exact next_ts_2 hpre h e
  · exact next_ts_3 hpre h e
  · exact next_ts_4 hpre h e
  · exact next_ts_5 hpre h e
  · exact next_ts_6 hpre h e
  · exact next_ts_7 hpre h e
  · exact next_ts_8 hpre h e
  · exact next_ts_9 hpre h e
  · exact next_ts_10 hpre h e
  · exact next_ts_11 hpre h e
  · exact next_ts_12 hpre h e
  · exact next_ts_13 hpre h e
  · exact next_ts_14 hpre h e
  · exact next_ts_15 hpre h e

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

end
end

section

public section

/-! # Epilogue phase: the exits of the three tile loops give its entry

The entry condition of the epilogue (`In`, `Interface.lean`: the site `bar_7`, the thread index
in `%r1736`, the flag `%p77`, the election flag `%r180` in the store warp, and six
`bar.sync 0`) follows from the exit condition of each of the three tile-loop phases at the same
state and trace position:

* `in_of_compute`: from `Compute.Out` (a compute thread; the role is part of `Compute.Exit`);
* `in_of_producer`: from `Producer.Out`, for a thread of the load warp (`warp g = 4`: the
  Producer's exit condition does not state the role, the chain of a thread of the load warp
  knows it);
* `in_of_store`: from `Store.Out` (the role is `Store.Keep.store`).

Each reads the registers off the phase's `Exit` and the six `bar.sync 0` off the first field of
the phase's exit ledger. These are the `hlink` hypotheses of `Ref/Chain.lean:
Phase.Traces.seq` for the pairs (tile loop, epilogue). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref

noncomputable section

variable {P : Params} {L : Launch} {X : Execution} {g : Nat}

/-- The exit of the Compute phase is the entry of the epilogue. -/
theorem in_of_compute {j0 k : Nat} {d : D} (h : Compute.Out P L X g j0 k d) :
    In P X g k d := by
  obtain ⟨hx, hl, -⟩ := h
  refine ⟨entry_of_compute hx.compute hx.site hx.tid hx.p77, ?_⟩
  have h6 := congrArg Compute.Led.bar0 hl
  exact h6

/-- The exit of the Producer phase is the entry of the epilogue, for a thread of the load
warp. -/
theorem in_of_producer (hw : warp g = 4) {k : Nat} {d : D} (h : Producer.Out P L X g k d) :
    In P X g k d := by
  obtain ⟨hx, hl⟩ := h
  refine ⟨entry_of_load hw hx.site hx.tid hx.p77, ?_⟩
  have h6 := congrArg Producer.Led.bars hl
  rw [Producer.ledExit] at h6
  split at h6 <;> exact h6

/-- The exit of the Store phase is the entry of the epilogue. -/
theorem in_of_store {k : Nat} {d : D} (h : Store.Out P X g k d) : In P X g k d := by
  obtain ⟨hx, hl⟩ := h
  refine ⟨entry_of_store hx.keep.store hx.site hx.tid' hx.role hx.keep.elected, ?_⟩
  have h6 := congrArg Store.Led.bars hl
  rw [Store.ledExit] at h6
  split at h6 <;> exact h6

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

end

public section

/-! # Epilogue phase: the invariant along every thread

`epilogue_all`, `epilogue_inv`: in a consistent execution under the precondition, when a
launched thread is at a followed state that satisfies the entry condition of the epilogue
before its event `k0` (`In`: the site `bar_7`, the registers of `Entry`, six `bar.sync 0`),
then before each of its later events its machine is at a state (the machine follows the thread
through the whole epilogue: this is proved, not assumed) and that state satisfies the invariant
`Inv … k0 k` of `Inv.lean`: a position of the thread's role with its registers,
`k = k0 + ord g pos`, the number of `bar.sync 0`, the history of the phase's earlier events,
and unchanged counts of the classes of events the epilogue does not make. `epilogue_weak`: the
part of it that also holds at the state after the thread's last event (`InvW`). `traces` is
`epilogue_inv` in the form of `Ref/Chain.lean` (`phase`: the epilogue as a `Ref.Phase`; its
exit condition is `False`, because the invariant covers the last position, the state before
the `ret` event, and no state follows that event).

At a state of the invariant (`step_at`):

* the event the thread fires is the exact event `EvX` of the position (`Shapes.lean`): the
  closed-form event `Ev`, or, at a store whose carry register holds a value that a 32-bit store
  cannot write, an undefined-behaviour event;
* the machine's successor is a state at the next position of the role (`nxt`), for **every**
  event, also an undefined-behaviour one: no transition of the phase is dead or a give-up. The
  pointer runs of the stores continue because the base pointer is a generic pointer into the
  thread's own window and every move stays in it; there is no data condition on a transition.
  After `ret` the machine stops (`Thread.next … = none`).

`epilogue_ok` and `epilogue_followed` state this for a followed state with the invariant:
the event is not undefined behaviour (given, at a store, a storable carry value), and the
successor is not a give-up.

Hypotheses, stated exactly: `hpre : Pre P L mem0`; `hX : Consistent L kernel Assumptions.all
mem0 X`; `hg : g < L.threads`. The soundness of the machine is the thread layer's theorem
`Thread.sound hpre hg`; tracking (`Frame.Tracked`) is not assumed. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- The machines of the launched threads are sound. -/
theorem sounds (hpre : Pre P L mem0) : ∀ g < L.threads, (code L g).Sound :=
  fun _ hg => Thread.sound hpre hg

/-- A closed-form event of the phase is a `bar.sync 0` exactly at the three barriers. -/
theorem ev_isBar {pos : Pos} (h : Ev P L g pos e) : Execution.isBarId 0 e = pos.isBar := by
  cases pos with
  | st j =>
    obtain ⟨bs, rfl⟩ := h
    rfl
  | _ =>
    simp only [Ev] at h
    subst h
    rfl

/-- An exact event of a position is a `bar.sync 0` exactly at the three barriers. -/
theorem evx_isBar {pos : Pos} (h : EvX P L g pos x e) : Execution.isBarId 0 e = pos.isBar := by
  cases pos with
  | st j =>
    rcases h with ⟨v, -, rfl⟩ | ⟨f, -, rfl⟩ <;> rfl
  | _ =>
    simp only [EvX] at h
    exact ev_isBar h

/-- **One step from a position**: the exact event, and (unless the position is the exit) the
machine's successor state at the next position of the role, whatever the event. -/
theorem step_at (hpre : Pre P L mem0) (hg : g < L.threads) (pos : Pos)
    (h : RefAt P g pos ⟨pos.site, w, p, x⟩) (hat : (code L g).AtD ⟨pos.site, w, p, x⟩ t)
    (hc : kernel.code[pos.site.pc]? = some ins)
    (hf : Fires pos.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    EvX P L g pos x e ∧ (pos ≠ .exit →
      ∃ d', Thread.next L g ⟨pos.site, w, p, x⟩ e = some (some d') ∧ RefAt P g (nxt g pos) d') := by
  cases pos with
  | st j => exact ⟨ev_st_at hpre hg j h hat hc hf, fun _ => next_st_at hpre j h e⟩
  | ts i => exact ⟨ev_ts_at hpre hg i h hat hc hf, fun _ => next_ts_at hpre i h e⟩
  | bar7 =>
    refine ⟨ev_plain (P := P) .bar7 hc hf (fun _ h' => by cases h') (fun _ h' => by cases h'),
      fun _ => ?_⟩
    obtain ⟨d', h1, h2⟩ := st_bar7 hpre hg h
    exact ⟨d', (Thread.next_bar_7 w p x e).trans h1, h2⟩
  | fence =>
    exact ⟨ev_plain (P := P) .fence hc hf (fun _ h' => by cases h') (fun _ h' => by cases h'),
      fun _ => ⟨_, Thread.next_fenceProxy_3 w p x e, st_fence h⟩⟩
  | bar8 =>
    exact ⟨ev_plain (P := P) .bar8 hc hf (fun _ h' => by cases h') (fun _ h' => by cases h'),
      fun _ => ⟨_, Thread.next_bar_8 w p x e, st_bar8 hpre hg h⟩⟩
  | commit =>
    exact ⟨ev_plain (P := P) .commit hc hf (fun _ h' => by cases h') (fun _ h' => by cases h'),
      fun _ => ⟨_, Thread.next_bulkCommit_1 w p x e, st_commit h⟩⟩
  | bwait =>
    exact ⟨ev_plain (P := P) .bwait hc hf (fun _ h' => by cases h') (fun _ h' => by cases h'),
      fun _ => ⟨_, Thread.next_bulkWait_1 w p x e, st_bwait h⟩⟩
  | bar9 =>
    exact ⟨ev_plain (P := P) .bar9 hc hf (fun _ h' => by cases h') (fun _ h' => by cases h'),
      fun _ => ⟨_, Thread.next_bar_9 w p x e, st_bar9 h⟩⟩
  | exit =>
    exact ⟨ev_plain (P := P) .exit hc hf (fun _ h' => by cases h') (fun _ h' => by cases h'),
      fun h' => absurd rfl h'⟩

/-! ### Along the trace -/

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads)
include hpre hX hg

/-- **The event at a state of the invariant**: the exact event of the position of the state,
with the concrete position. -/
theorem event_at {k0 k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P L X g k0 k s) :
    ∃ pos, RefAt P g pos s ∧ OnPath g pos ∧ k = k0 + ord g pos ∧
      ((X.tr g).take k).countP (Execution.isBarId 0) = bars pos ∧ Trail P L X g k0 pos ∧
      EvX P L g pos s.x e := by
  obtain ⟨pos, hr, hon, hk, hb, htr, -⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
  exact ⟨pos, hr, hon, hk, hb, htr, (step_at hpre hg pos hr hat hc hf).1⟩

/-- **The invariant is kept by a step** whose event is not undefined behaviour. -/
theorem inv_step {k0 k : Nat} {s s' : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P L X g k0 k s)
    (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) (hn : Thread.next L g s e = some (some s')) :
    Inv P L X g k0 (k + 1) s' := by
  obtain ⟨pos, hr, hon, hk, hb, htr, hq⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
  obtain ⟨hex, hnx⟩ := step_at hpre hg pos hr hat hc hf
  have hev := hex.ev hub
  have hne : pos ≠ .exit := by
    rintro rfl
    have hx : Thread.next L g ⟨Pos.exit.site, w, p, x⟩ e = none := Thread.next_exit_0 w p x e
    rw [hx] at hn
    cases hn
  obtain ⟨d', hd, hr'⟩ := hnx hne
  rw [hd] at hn
  obtain rfl := Option.some.inj (Option.some.inj hn)
  refine ⟨nxt g pos, hr', onPath_nxt hon, ?_, ?_, ?_, ?_⟩
  · rw [ord_nxt hon hne, hk]
    omega
  · rw [count_snoc _ he, hb, bars_nxt pos hne, ev_isBar hev]
  · intro q hq' hlt
    rw [ord_nxt hon hne] at hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h1
    · exact htr q hq' h1
    · obtain rfl := ord_inj hq' hon h1
      exact ⟨e, by rw [← hk]; exact he, hev, by rw [← hk]; exact hb⟩
  · intro c hc
    rw [count_snoc c he, hq c hc, hc pos e hev]
    simp

/-- **The machine follows a thread through the epilogue, with the invariant**: from a followed
state with the entry condition before the thread's event `k0`, before each later event of the
thread the machine is at a state, and that state satisfies the invariant. -/
theorem epilogue_all {k0 : Nat} {s0 : D}
    (h0 : Frame.stateAt (code L) X g k0 = some (some s0)) (hin : In P X g k0 s0) {k : Nat}
    (hk0 : k0 ≤ k) (hk : k < (X.tr g).length) :
    ∃ s, Frame.stateAt (code L) X g k = some (some s) ∧ Inv P L X g k0 k s := by
  induction k, hk0 using Nat.le_induction with
  | base => exact ⟨s0, h0, hin.inv⟩
  | succ k hk0 ih =>
    obtain ⟨s, hσ, hI⟩ := ih (by omega)
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨e', he'⟩ : ∃ e', (X.tr g)[k + 1]? = some e' := ⟨_, List.getElem?_eq_getElem hk⟩
    have hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
      rintro pc f rfl
      have := Ref.le_ub_index hX he he'
      omega
    obtain ⟨pos, hr, hon, hkp, hb, htr, hex⟩ := event_at hpre hX hg he hσ hI
    have hev := hex.ev hub
    have hne : pos ≠ .exit := by
      rintro rfl
      have hlast := Execution.exit_last hX hg (hev ▸ he)
      omega
    obtain ⟨site, w, p, x⟩ := s
    obtain rfl : site = pos.site := hr.site
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
    obtain ⟨d', hd, -⟩ := (step_at hpre hg pos hr hat hc hf).2 hne
    have hσ' : Frame.stateAt (code L) X g (k + 1) = some (some d') := by
      rw [Frame.stateAt_succ he, hσ]
      exact hd
    exact ⟨d', hσ', inv_step hpre hX hg he hσ hI hub hd⟩

/-- **The reference invariant of the epilogue**: from a followed state with the entry
condition before the thread's event `k0`, the state before each later event of the thread
satisfies the invariant. -/
theorem epilogue_inv {k0 : Nat} {s0 : D}
    (h0 : Frame.stateAt (code L) X g k0 = some (some s0)) (hin : In P X g k0 s0) {k : Nat}
    {s : D} (hk0 : k0 ≤ k) (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) : Inv P L X g k0 k s := by
  obtain ⟨s', hσ', hI⟩ := epilogue_all hpre hX hg h0 hin hk0 hk
  rw [hσ] at hσ'
  obtain rfl := Option.some.inj (Option.some.inj hσ')
  exact hI

/-- **The weak invariant at every followed state of the epilogue, also the one after the
thread's last event**: the position, its registers, its ordinal and the number of
`bar.sync 0`. -/
theorem epilogue_weak {k0 : Nat} {s0 : D}
    (h0 : Frame.stateAt (code L) X g k0 = some (some s0)) (hin : In P X g k0 s0) {k : Nat}
    {s : D} (hk0 : k0 ≤ k) (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) : InvW P X g k0 k s := by
  rcases Nat.lt_or_ge k (X.tr g).length with hlt | hge
  · exact (epilogue_inv hpre hX hg h0 hin hk0 hlt hσ).weak
  rcases Nat.eq_or_lt_of_le hk0 with rfl | hlt0
  · rw [h0] at hσ
    obtain rfl := Option.some.inj (Option.some.inj hσ)
    exact hin.inv (L := L).weak
  -- the state after the last event `k - 1` of the thread
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨s1, hσ1, hI⟩ := epilogue_all hpre hX hg h0 hin (k := k) (by omega) (by omega)
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨pos, hr, hon, hkp, hb, htr, hex⟩ := event_at hpre hX hg he hσ1 hI
  obtain ⟨site, w, p, x⟩ := s1
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ1
  rw [Frame.stateAt_succ he, hσ1] at hσ
  have hn : Thread.next L g ⟨pos.site, w, p, x⟩ e = some (some s) := hσ
  have hne : pos ≠ .exit := by
    rintro rfl
    have hx : Thread.next L g ⟨Pos.exit.site, w, p, x⟩ e = none := Thread.next_exit_0 w p x e
    rw [hx] at hn
    cases hn
  obtain ⟨d', hd, hr'⟩ := (step_at hpre hg pos hr hat hc hf).2 hne
  rw [hd] at hn
  obtain rfl := Option.some.inj (Option.some.inj hn)
  refine ⟨nxt g pos, hr', onPath_nxt hon, ?_, ?_⟩
  · rw [ord_nxt hon hne, hkp]
    omega
  · rw [count_snoc _ he, hb, bars_nxt pos hne, evx_isBar hex]

/-- **At a state of the epilogue the thread's event is not undefined behaviour and the
machine's successor is a state** (unless the event is the `ret`), given that at a store the
carry register holds a value a 32-bit store can write (`hv`; the value layer's fact). -/
theorem epilogue_ok {k0 k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P L X g k0 k s)
    (hv : ∀ j, s.site = (Pos.st j).site → ∃ v, storeValue 32 (s.x (stSrc j.val)) = .ok v) :
    (∀ pc f, e ≠ ⟨pc, .ub f⟩) ∧
      (s.site ≠ .exit 0 → ∃ s', Thread.next L g s e = some (some s')) := by
  obtain ⟨pos, hr, -⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
  obtain ⟨hex, hnx⟩ := step_at hpre hg pos hr hat hc hf
  refine ⟨hex.noUb fun j hj => hv j (by rw [hj]), fun hne => ?_⟩
  obtain ⟨d', hd, -⟩ := hnx (by rintro rfl; exact hne rfl)
  exact ⟨d', hd⟩

/-- **The machine follows the thread through the epilogue**: at a state of the invariant the
successor along any event is not a give-up. -/
theorem epilogue_followed {k0 k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P L X g k0 k s) :
    Thread.next L g s e ≠ some none := by
  obtain ⟨pos, hr, -⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (sounds hpre) hX he hσ
  obtain ⟨-, hnx⟩ := step_at hpre hg pos hr hat hc hf
  by_cases hne : pos = .exit
  · subst hne
    have hx : Thread.next L g ⟨Pos.exit.site, w, p, x⟩ e = none := Thread.next_exit_0 w p x e
    rw [hx]
    intro h
    cases h
  · obtain ⟨d', hd, -⟩ := hnx hne
    rw [hd]
    intro h
    cases h

end

/-! ### In the form of `Ref/Chain.lean` -/

/-- **The theorem of the epilogue**, in the form that chains with the other phases. -/
theorem traces (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) : (phase P L X g).Traces X :=
  fun _ _ _ _ h0 hin hk0 hk hσ =>
    .inl (epilogue_inv hpre hX hg (Ref.at_iff.mp h0) hin hk0 hk (Ref.at_iff.mp hσ))

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

end

end

section

public section

/-! # Epilogue phase: facts about the events of a thread in the epilogue

Everything here is about one launched thread `g` of a consistent execution that **entered the
epilogue before its event `k0`** (`Entered P L X g k0`: a followed state with the entry
condition `In` there) and about its events at the positions `k ≥ k0`. The contracts of the
other layers quantify over all events of an execution; the assembly finds the phase of an event
and uses the facts of this file for the events of the epilogue.

* `event_in`: the machine is at a state before the event, the state has the invariant, and the
  event is the exact event of its position (`EvX`).
* By kind of event (each with the number of earlier `bar.sync 0`, `Protocol.bar0Before`):
  - `wr_in`: a write event is store `j` of a compute thread: four bytes at `stAddr` of the
    block's window, the bytes of the carry register `stSrc j` as a 32-bit store writes them,
    seven barriers before it, at event `k0 + 1 + j`;
  - `ts_in`: a tensor store is the `i`-th final-state store of the store leader (`finalSpec`),
    eight barriers before it, at event `k0 + 3 + i`;
  - `bar_in`: a barrier event is `bar.sync 0` at the instruction of its ordinal (3113, 3775,
    3834 with 6, 7, 8 earlier ones), and the second one directly follows the proxy fence;
  - `exit_in`: the exit is at instruction 3835 after nine barriers;
  - `ub_in`: an undefined-behaviour event is the event of a store whose carry register holds a
    value that a 32-bit store cannot write (the only data condition of the phase);
  - `kind_in`: an event is of one of these kinds, a proxy fence, a group commit or a group
    wait.
* History, from the invariant's trail: `stores_done` (at the second barrier a compute thread
  has made its 128 writes, each with seven barriers before it), `stores_issued` (at its exit
  the store leader has issued the sixteen final-state stores), `waits_for` (between a
  final-state store and a later barrier or exit of the leader there is the group wait that
  covers it).
* Counts: `count_in` (a class of events that the epilogue does not make has the same count at
  `k` as at `k0`), `count_exit` (and over the whole trace when the thread exits), `bars_le`
  (at most nine `bar.sync 0`), with the instances `quiet_*` of the classes the contracts count.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (bar0Before bar0Pcs)

noncomputable section
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat} {e : Event}

/-- **Thread `g` entered the epilogue before its event `k0`**: its machine is at a followed
state there that satisfies the entry condition. -/
@[expose]
def Entered (P : Params) (L : Launch) (X : Execution) (g k0 : Nat) : Prop :=
  ∃ s0, Frame.stateAt (code L) X g k0 = some (some s0) ∧ In P X g k0 s0

/-! ### The program counters of the positions -/

theorem st_pc : ∀ j : Fin 128, (Pos.st j).site.pc = 3132 + 5 * j.val := by decide +kernel
theorem ts_pc : ∀ i : Fin 16, (Pos.ts i).site.pc = 3786 + 3 * i.val := by decide +kernel

/-! ### Classes of events the epilogue does not make -/

theorem quiet_isBarId {id : Nat} (h : id ≠ 0) : Quiet P L g (Execution.isBarId id) := by
  intro pos e he
  cases pos with
  | st j => obtain ⟨bs, rfl⟩ := he; rfl
  | _ =>
    simp only [Ev] at he
    subst he
    first | rfl | (simp [Execution.isBarId]; omega)

theorem quiet_isMatrix : Quiet P L g isMatrix := by
  intro pos e he
  cases pos with
  | st j => obtain ⟨bs, rfl⟩ := he; rfl
  | _ => simp only [Ev] at he; subst he; rfl

theorem quiet_okPoll (m : Loc) : Quiet P L g (okPoll m) := by
  intro pos e he
  cases pos with
  | st j => obtain ⟨bs, rfl⟩ := he; rfl
  | _ => simp only [Ev] at he; subst he; rfl

theorem quiet_arrivesOn (m : Loc) : Quiet P L g (arrivesOn m) := by
  intro pos e he
  cases pos with
  | st j => obtain ⟨bs, rfl⟩ := he; rfl
  | _ => simp only [Ev] at he; subst he; rfl

theorem quiet_issuesTo (m : Loc) : Quiet P L g (issuesTo m) := by
  intro pos e he
  cases pos with
  | st j => obtain ⟨bs, rfl⟩ := he; rfl
  | _ => simp only [Ev] at he; subst he; rfl

theorem quiet_isWarpColl : Quiet P L g V5.Progress.isWarpColl := by
  intro pos e he
  cases pos with
  | st j => obtain ⟨bs, rfl⟩ := he; rfl
  | _ => simp only [Ev] at he; subst he; rfl

theorem quiet_isShfl : Quiet P L g Execution.isShfl := by
  intro pos e he
  cases pos with
  | st j => obtain ⟨bs, rfl⟩ := he; rfl
  | _ => simp only [Ev] at he; subst he; rfl

/-- The barrier events of other barriers than barrier 0. -/
@[expose]
def isOtherBar (e : Event) : Bool := Execution.isBar e && !Execution.isBarId 0 e

theorem quiet_isOtherBar : Quiet P L g isOtherBar := by
  intro pos e he
  cases pos with
  | st j => obtain ⟨bs, rfl⟩ := he; rfl
  | _ => simp only [Ev] at he; subst he; rfl

/-- The barrier events of a list are its `bar.sync 0` and those of the other barriers. -/
theorem countP_isBar (es : List Event) :
    es.countP Execution.isBar = es.countP (Execution.isBarId 0) + es.countP isOtherBar := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    have key : (if Execution.isBar e = true then 1 else 0) =
        (if Execution.isBarId 0 e = true then 1 else 0) +
          (if isOtherBar e = true then 1 else 0) := by
      obtain ⟨pc, k⟩ := e
      cases k with
      | bar id cnt mode =>
        by_cases h : id = 0 <;> simp [Execution.isBarId, Execution.isBar, isOtherBar, h]
      | _ => rfl
    omega

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) {k0 : Nat} (hE : Entered P L X g k0)
include hpre hX hg hE

/-! ### The event at a position -/

/-- **An event of a thread in the epilogue**: the state before it, the invariant, the position
and the exact event. -/
theorem event_in {k : Nat} (hk : k0 ≤ k) (he : X.get (g, k) = some e) :
    ∃ s pos, Frame.stateAt (code L) X g k = some (some s) ∧ Inv P L X g k0 k s ∧
      RefAt P g pos s ∧ OnPath g pos ∧ k = k0 + ord g pos ∧
      bar0Before X (g, k) = bars pos ∧ Trail P L X g k0 pos ∧ EvX P L g pos s.x e := by
  obtain ⟨s0, h0, hin⟩ := hE
  obtain ⟨s, hσ, hI⟩ := epilogue_all hpre hX hg h0 hin hk (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨pos, h1, h2, h3, h4, h5, h6⟩ := event_at hpre hX hg he hσ hI
  exact ⟨s, pos, hσ, hI, h1, h2, h3, h4, h5, h6⟩

/-- **A write event in the epilogue** is store `j` of a compute thread. -/
theorem wr_in {k pc : Nat} {a : Acc} {bs : List Byte} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) :
    ∃ s, ∃ j : Fin 128, Frame.stateAt (code L) X g k = some (some s) ∧
      s.site = (Pos.st j).site ∧ tid g < 128 ∧ k = k0 + 1 + j.val ∧ pc = 3132 + 5 * j.val ∧
      a = stAcc P L g j.val ∧ (∃ v, storeValue 32 (s.x (stSrc j.val)) = .ok v ∧ bs = v.toBytes) ∧
      bar0Before X (g, k) = 7 := by
  obtain ⟨s, pos, hσ, -, hr, hon, hkp, hb, -, hex⟩ := event_in hpre hX hg hE hk he
  cases pos with
  | st j =>
    rcases hex with ⟨v, hv, h⟩ | ⟨f, -, h⟩
    · cases h
      exact ⟨s, j, hσ, hr.site, hon, by rw [hkp]; simp only [ord]; omega, st_pc j, rfl,
        ⟨v, hv, rfl⟩, hb⟩
    · cases h
  | _ => simp only [EvX, Ev] at hex; cases hex

/-- **A tensor store in the epilogue** is the `i`-th final-state store of the store leader. -/
theorem ts_in {k pc al : Nat} {sp : TensorStore.Spec} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩) :
    ∃ i : Fin 16, tid g = 160 ∧ k = k0 + 3 + i.val ∧ pc = 3786 + 3 * i.val ∧
      al = P.objectBase 9 ∧ sp = finalSpec P L g i.val ∧ bar0Before X (g, k) = 8 := by
  obtain ⟨s, pos, hσ, -, hr, hon, hkp, hb, -, hex⟩ := event_in hpre hX hg hE hk he
  cases pos with
  | st j => rcases hex with ⟨v, -, h⟩ | ⟨f, -, h⟩ <;> cases h
  | ts i =>
    simp only [EvX, Ev] at hex
    cases hex
    exact ⟨i, hon, by rw [hkp]; simp only [ord]; omega, ts_pc i, rfl, rfl, hb⟩
  | _ => simp only [EvX, Ev] at hex; cases hex

/-- **A barrier event in the epilogue** is a `bar.sync 0` at the instruction of its ordinal,
and the second one (seven earlier barriers) directly follows the proxy fence. -/
theorem bar_in {k pc id : Nat} {cnt : Option Nat} {mode : BarMode} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩) :
    id = 0 ∧ cnt = none ∧ mode = .sync ∧ bar0Pcs[bar0Before X (g, k)]? = some pc ∧
      6 ≤ bar0Before X (g, k) ∧ bar0Before X (g, k) ≤ 8 ∧
      (bar0Before X (g, k) = 7 → 0 < k ∧
        X.get (g, k - 1) = some ⟨3774, .fenceProxy (.async (some (.shared .cta))) none⟩) := by
  obtain ⟨s, pos, hσ, -, hr, hon, hkp, hb, htr, hex⟩ := event_in hpre hX hg hE hk he
  cases pos with
  | st j => rcases hex with ⟨v, -, h⟩ | ⟨f, -, h⟩ <;> cases h
  | bar7 =>
    simp only [EvX, Ev] at hex
    cases hex
    rw [hb]
    exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, fun h => by cases h⟩
  | bar8 =>
    simp only [EvX, Ev] at hex
    cases hex
    rw [hb]
    refine ⟨rfl, rfl, rfl, rfl, by decide, by decide, fun _ => ?_⟩
    obtain ⟨e', he', hev, -⟩ := htr .fence trivial (by simp only [ord]; split <;> omega)
    simp only [Ev] at hev
    subst hev
    have hord : k0 + ord g .fence = k - 1 := by
      rw [hkp]
      simp only [ord]
      split <;> omega
    rw [hord] at he'
    exact ⟨by rw [hkp]; simp only [ord]; split <;> omega, he'⟩
  | bar9 =>
    simp only [EvX, Ev] at hex
    cases hex
    rw [hb]
    exact ⟨rfl, rfl, rfl, rfl, by decide, by decide, fun h => by cases h⟩
  | _ => simp only [EvX, Ev] at hex; cases hex

/-- **The exit of a thread in the epilogue** is at instruction 3835, after nine barriers. -/
theorem exit_in {k pc : Nat} (hk : k0 ≤ k) (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    ∃ s, Frame.stateAt (code L) X g k = some (some s) ∧ Inv P L X g k0 k s ∧
      s.site = .exit 0 ∧ pc = 3835 ∧ k = k0 + ord g .exit ∧ bar0Before X (g, k) = 9 ∧
      Trail P L X g k0 .exit := by
  obtain ⟨s, pos, hσ, hI, hr, hon, hkp, hb, htr, hex⟩ := event_in hpre hX hg hE hk he
  cases pos with
  | st j => rcases hex with ⟨v, -, h⟩ | ⟨f, -, h⟩ <;> cases h
  | exit =>
    simp only [EvX, Ev] at hex
    cases hex
    exact ⟨s, hσ, hI, hr.site, rfl, hkp, hb, htr⟩
  | _ => simp only [EvX, Ev] at hex; cases hex

/-- **An undefined-behaviour event in the epilogue** is the event of a store of a compute
thread whose carry register holds a value that a 32-bit store cannot write, with the fault of
that conversion. There is no other undefined behaviour in the phase. -/
theorem ub_in {k pc : Nat} {f : Fault} (hk : k0 ≤ k) (he : X.get (g, k) = some ⟨pc, .ub f⟩) :
    ∃ s, ∃ j : Fin 128, Frame.stateAt (code L) X g k = some (some s) ∧
      s.site = (Pos.st j).site ∧ tid g < 128 ∧
      storeValue 32 (s.x (stSrc j.val)) = .error f := by
  obtain ⟨s, pos, hσ, -, hr, hon, -, -, -, hex⟩ := event_in hpre hX hg hE hk he
  cases pos with
  | st j =>
    rcases hex with ⟨v, -, h⟩ | ⟨f', hf, h⟩
    · cases h
    · cases h
      exact ⟨s, j, hσ, hr.site, hon, hf⟩
  | _ => simp only [EvX, Ev] at hex; cases hex

/-- **The kinds of event of the epilogue.** -/
theorem kind_in {k : Nat} (hk : k0 ≤ k) (he : X.get (g, k) = some e) :
    (∃ f, e.kind = .ub f) ∨ (∃ a bs, e.kind = .wr a bs) ∨ e.kind = .bar 0 none .sync ∨
      e.kind = .fenceProxy (.async (some (.shared .cta))) none ∨
      (∃ al sp, e.kind = .tensorStore al sp) ∨ e.kind = .bulkCommit ∨
      e.kind = .bulkWait .read 0 ∨ e.kind = .exit := by
  obtain ⟨s, pos, -, -, -, -, -, -, -, hex⟩ := event_in hpre hX hg hE hk he
  cases pos with
  | st j =>
    rcases hex with ⟨v, -, rfl⟩ | ⟨f, -, rfl⟩
    · exact .inr (.inl ⟨_, _, rfl⟩)
    · exact .inl ⟨f, rfl⟩
  | ts i =>
    simp only [EvX, Ev] at hex
    subst hex
    exact .inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))
  | bar7 => simp only [EvX, Ev] at hex; subst hex; exact .inr (.inr (.inl rfl))
  | bar8 => simp only [EvX, Ev] at hex; subst hex; exact .inr (.inr (.inl rfl))
  | bar9 => simp only [EvX, Ev] at hex; subst hex; exact .inr (.inr (.inl rfl))
  | fence => simp only [EvX, Ev] at hex; subst hex; exact .inr (.inr (.inr (.inl rfl)))
  | commit =>
    simp only [EvX, Ev] at hex
    subst hex
    exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  | bwait =>
    simp only [EvX, Ev] at hex
    subst hex
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  | exit =>
    simp only [EvX, Ev] at hex
    subst hex
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))

/-! ### History -/

/-- **At the second barrier a compute thread has made its 128 stores**: when the event `k` is a
`bar.sync 0` with seven earlier ones, store `j` was event `k0 + 1 + j`, before `k`, with seven
barriers before it. -/
theorem stores_done {k pc : Nat} {cnt : Option Nat} {mode : BarMode} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .bar 0 cnt mode⟩) (hb : bar0Before X (g, k) = 7)
    (ht : tid g < 128) (j : Fin 128) :
    k0 + 1 + j.val < k ∧ bar0Before X (g, k0 + 1 + j.val) = 7 ∧
      ∃ bs, X.get (g, k0 + 1 + j.val) = some ⟨3132 + 5 * j.val, .wr (stAcc P L g j.val) bs⟩ := by
  obtain ⟨s, pos, hσ, -, hr, hon, hkp, hb', htr, hex⟩ := event_in hpre hX hg hE hk he
  have hpos : pos = .bar8 := by
    cases pos with
    | st j => rcases hex with ⟨v, -, h⟩ | ⟨f, -, h⟩ <;> cases h
    | bar8 => rfl
    | bar7 => rw [hb'] at hb; cases hb
    | bar9 => rw [hb'] at hb; cases hb
    | _ => simp only [EvX, Ev] at hex; cases hex
  subst hpos
  have hj := j.isLt
  obtain ⟨e', he', hev, hbj⟩ := htr (.st j) ht (by simp only [ord, ite_eq_left ht]; omega)
  obtain ⟨bs, rfl⟩ := hev
  simp only [ord] at he' hbj
  rw [Nat.add_assoc] at *
  refine ⟨by rw [hkp]; simp only [ord, ite_eq_left ht]; omega, hbj, bs, ?_⟩
  rw [he', st_pc j]

/-- **At its exit the store leader has issued the sixteen final-state stores**: store `i` was
event `k0 + 3 + i`. -/
theorem stores_issued {k pc : Nat} (hk : k0 ≤ k) (he : X.get (g, k) = some ⟨pc, .exit⟩)
    (ht : tid g = 160) (i : Fin 16) :
    k0 + 3 + i.val < k ∧ X.get (g, k0 + 3 + i.val) =
      some ⟨3786 + 3 * i.val, .tensorStore (P.objectBase 9) (finalSpec P L g i.val)⟩ := by
  obtain ⟨s, hσ, hI, hsite, rfl, hkp, hb, htr⟩ := exit_in hpre hX hg hE hk he
  have hi := i.isLt
  have h1 : ¬ tid g < 128 := by omega
  obtain ⟨e', he', hev, -⟩ := htr (.ts i) ht
    (by simp only [ord, ite_eq_right h1, ite_eq_left ht]; omega)
  simp only [Ev] at hev
  subst hev
  simp only [ord] at he'
  rw [Nat.add_assoc] at *
  refine ⟨by rw [hkp]; simp only [ord, ite_eq_right h1, ite_eq_left ht]; omega, ?_⟩
  rw [he', ts_pc i]

/-- **The group wait covers the final-state stores**: between a tensor store of the epilogue
and a later barrier or exit of the thread there is a `.read` group wait that covers the
store. -/
theorem waits_for {k k' pc al : Nat} {sp : TensorStore.Spec} {e' : Event} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩) (hkk : k < k')
    (he' : X.get (g, k') = some e')
    (hkind : (∃ id cnt mode, e'.kind = .bar id cnt mode) ∨ e'.kind = .exit) :
    ∃ w, k < w ∧ w < k' ∧ BulkWaitsFor X .read (g, k) (g, w) := by
  obtain ⟨i, ht, hki, -, -, -, -⟩ := ts_in hpre hX hg hE hk he
  have hi := i.isLt
  have h1 : ¬ tid g < 128 := by omega
  obtain ⟨s', pos', hσ', -, hr', hon', hkp', hb', htr', hex'⟩ :=
    event_in hpre hX hg hE (by omega) he'
  -- the later event is at the third barrier or at the exit, so the commit and the wait are
  -- in its history
  have hord : 21 ≤ ord g pos' := by
    cases pos' with
    | st j => exact absurd (show tid g < 128 from hon') h1
    | ts i' =>
      simp only [EvX, Ev] at hex'
      subst hex'
      rcases hkind with ⟨_, _, _, h⟩ | h <;> cases h
    | fence =>
      simp only [EvX, Ev] at hex'
      subst hex'
      rcases hkind with ⟨_, _, _, h⟩ | h <;> cases h
    | commit =>
      simp only [EvX, Ev] at hex'
      subst hex'
      rcases hkind with ⟨_, _, _, h⟩ | h <;> cases h
    | bwait =>
      simp only [EvX, Ev] at hex'
      subst hex'
      rcases hkind with ⟨_, _, _, h⟩ | h <;> cases h
    | bar7 => simp only [ord] at hkp'; omega
    | bar8 => simp only [ord, ite_eq_right h1] at hkp'; omega
    | bar9 => simp only [ord, ite_eq_right h1, ite_eq_left ht]; omega
    | exit => simp only [ord, ite_eq_right h1, ite_eq_left ht]; omega
  obtain ⟨ec, hec, hevc, -⟩ := htr' .commit ht (show 19 < ord g pos' by omega)
  obtain ⟨ew, hew, hevw, -⟩ := htr' .bwait ht (show 20 < ord g pos' by omega)
  simp only [Ev] at hevc hevw
  subst hevc hevw
  simp only [ord] at hec hew
  exact ⟨k0 + 20, by omega, by omega,
    bulkWaitsFor_of_commit he hec hew (by omega) (by omega)⟩

/-! ### Counts -/

/-- **A class of events that the epilogue does not make** has the same count before an event
of the epilogue as at the entry. -/
theorem count_in {k : Nat} (hk : k0 ≤ k) (hlt : k < (X.tr g).length) {c : Event → Bool}
    (hc : Quiet P L g c) : ((X.tr g).take k).countP c = ((X.tr g).take k0).countP c := by
  obtain ⟨s0, h0, hin⟩ := hE
  obtain ⟨s, hσ, pos, -, -, -, -, -, hq⟩ := epilogue_all hpre hX hg h0 hin hk hlt
  exact hq c hc

/-- **And over the whole trace of a thread that exits.** -/
theorem count_exit {k pc : Nat} (hk : k0 ≤ k) (he : X.get (g, k) = some ⟨pc, .exit⟩)
    {c : Event → Bool} (hc : Quiet P L g c) :
    (X.tr g).countP c = ((X.tr g).take k0).countP c := by
  have hlast := Execution.exit_last hX hg he
  obtain ⟨s, hσ, hI, hsite, rfl, hkp, hb, htr⟩ := exit_in hpre hX hg hE hk he
  have h1 := count_in hpre hX hg hE hk (by omega) hc
  have h2 := count_snoc c he
  rw [hlast, List.take_length, h1, hc .exit ⟨3835, .exit⟩ rfl] at h2
  simpa using h2

/-- **A thread that exits has made nine `bar.sync 0`.** -/
theorem bars_exit {k pc : Nat} (hk : k0 ≤ k) (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    (X.tr g).countP (Execution.isBarId 0) = 9 := by
  have hlast := Execution.exit_last hX hg he
  obtain ⟨s, hσ, hI, hsite, rfl, hkp, hb, htr⟩ := exit_in hpre hX hg hE hk he
  have h2 := count_snoc (Execution.isBarId 0) he
  rw [hlast, List.take_length] at h2
  rw [h2]
  exact hb

/-- **A thread in the epilogue makes at most nine `bar.sync 0`.** -/
theorem bars_le : (X.tr g).countP (Execution.isBarId 0) ≤ 9 := by
  obtain ⟨s0, h0, hin⟩ := id hE
  rcases Nat.lt_or_ge k0 (X.tr g).length with hlt | hge
  · -- the last event of the thread is an event of the epilogue
    obtain ⟨n, hn⟩ : ∃ n, (X.tr g).length = n + 1 := ⟨(X.tr g).length - 1, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[n]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨s, pos, hσ, -, hr, hon, hkp, hb, htr, hex⟩ :=
      event_in hpre hX hg hE (k := n) (by omega) he
    have h2 := count_snoc (Execution.isBarId 0) he
    rw [← hn, List.take_length] at h2
    rw [h2, evx_isBar hex]
    have hb' : ((X.tr g).take n).countP (Execution.isBarId 0) = bars pos := hb
    rw [hb']
    cases pos <;> simp [bars, Pos.isBar]
  · rw [← List.take_of_length_le hge, hin.2]
    decide

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

end
end

section

public section

/-! # Epilogue phase: its share of the contracts of the other layers

Each theorem is a field of a contract structure, restricted to the events of a thread in the
epilogue: thread `g` entered the epilogue before its event `k0` (`Entered`, `Exports.lean`) and
the event is at a position `k ≥ k0`. The conclusion is the field's, word for word where it is
about one event. Facts about earlier events of the thread that a field needs (counts that the
epilogue does not change) are hypotheses about the first `k0` events, in the contract's own
vocabulary; the assembly takes them from the exits of the three tile-loop phases.

`Protocol.BarFacts` (`Bars.lean`):
* `bar_shape`, `bar0_pc`, `bar_sched` (hypothesis `hT`: a compute thread has made its six
  `bar.sync 0` and its `T` named barriers before the epilogue), `bar0_le`, `bar0_exit`,
  `bar8_exit` (hypothesis: `T` named barriers before the epilogue).

`Protocol.LifeFacts` (`Life.lean`): `store_wait`; `polls_exit` (the successful polls of any
mbarrier at the exit are those before the epilogue: `state_polled`, `full_polled`).

`Protocol.UnionFacts` (`UnionClass.lean`), with the owner function `finalOwner`:
* `wr_final` (the class `final` of a thread access: a compute thread's write, seven barriers
  before it, of a byte it owns in the union region of its block), `no_read` (the epilogue has
  no read and no atomic event), `ts_final` (the class `final` of a tensor store: the store
  leader's, eight barriers before it, source in the union region), `bar_fence`,
  `store_bar_wait`.

`Protocol.StoreCover` (`StoreCover.lean`): `store_in` is `ts_final`; `final_cover`;
`final_lt` is `Arith.lean: finalOwner_lt`.

`Protocol.StoresIssued` (`ResultGlue.lean`): `ts_state` (`final`), `wr_shared` (`finalAsync`),
`state_issued` (`stateIssued`).

For `Top.DirectFacts`: `ts_bounds` (`storeBounds`), `ts_writes_state` (the write frame: a byte
a final-state store writes is a byte of the final state of the block), and `wr_frame` (a write
event is in the data part of the block's own shared window).

For progress (`Schedule/Contract.lean: RefProgress`): `bars_eq` (the number of `bar.sync 0`
is the number of the nine barrier instructions before the state's instruction), `bar_step` (a
barrier event leads to a later instruction, at sub-step 0), `exit_pc` (an exit is at
instruction 3835). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol

noncomputable section
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat} {e : Event}

/-- A thread with index 160 in its block is the store leader of its block. -/
theorem storeLeader_of (hpre : Pre P L mem0) (ht : tid g = 160) :
    g = storeLeader L (g / L.block) := by
  have h := thr_eq hpre.block g
  rw [block_mod hpre, ht] at h
  exact h.symm

/-- The block of a thread is the block of its sequence and head. -/
theorem blockOf_own (hpre : Pre P L mem0) :
    blockOf P (seqOf P g) (headOf P g) = g / L.block := by
  rw [block_div hpre, cta_eq P g, blockOf]
  ring

theorem bars_eq_st : ∀ j : Fin 128,
    bars (.st j) = (bar0Pcs.filter (· < (Pos.st j).site.pc)).length := by
  decide +kernel

theorem bars_eq_ts : ∀ i : Fin 16,
    bars (.ts i) = (bar0Pcs.filter (· < (Pos.ts i).site.pc)).length := by
  decide +kernel

/-- The number of `bar.sync 0` before a position is the number of the nine barrier
instructions before the position's instruction. -/
theorem bars_eq (pos : Pos) : bars pos = (bar0Pcs.filter (· < pos.site.pc)).length := by
  cases pos with
  | st j => exact bars_eq_st j
  | ts i => exact bars_eq_ts i
  | _ => decide

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) {k0 : Nat} (hE : Entered P L X g k0)
include hpre hX hg hE

/-! ### `Protocol.BarFacts` -/

/-- `BarFacts.shape` for a barrier event of the epilogue. -/
theorem bar_shape {k pc id : Nat} {cnt : Option Nat} {mode : BarMode} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩) :
    mode = .sync ∧ ((id = 0 ∧ cnt = none) ∨ (id = 8 ∧ cnt = some 128 ∧ g % L.block < 128)) := by
  obtain ⟨h1, h2, h3, -⟩ := bar_in hpre hX hg hE hk he
  exact ⟨h3, .inl ⟨h1, h2⟩⟩

/-- `BarFacts.bar0_pc` for a barrier event of the epilogue. -/
theorem bar0_pc {k pc : Nat} {cnt : Option Nat} {mode : BarMode} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .bar 0 cnt mode⟩) :
    bar0Pcs[bar0Before X (g, k)]? = some pc :=
  (bar_in hpre hX hg hE hk he).2.2.2.1

/-- `BarFacts.sched` for a barrier event of the epilogue: `hT` says that a compute thread made
its `T` named barriers (and six `bar.sync 0`) before the epilogue. -/
theorem bar_sched {T k pc id : Nat} {cnt : Option Nat} {mode : BarMode} (hk : k0 ≤ k)
    (hT : g % L.block < 128 → 6 + T ≤ ((X.tr g).take k0).countP Execution.isBar)
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩) :
    (id, cnt, mode) = barSched (decide (g % L.block < 128)) T
      (((X.tr g).take k).countP Execution.isBar) := by
  obtain ⟨rfl, rfl, rfl, -, h6, -⟩ := bar_in hpre hX hg hE hk he
  have hlt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hq := count_in hpre hX hg hE hk hlt (quiet_isOtherBar (P := P) (L := L) (g := g))
  have h1 := countP_isBar ((X.tr g).take k)
  have h2 := countP_isBar ((X.tr g).take k0)
  have h6' : 6 ≤ ((X.tr g).take k).countP (Execution.isBarId 0) := h6
  have h0 : ((X.tr g).take k0).countP (Execution.isBarId 0) = 6 := by
    obtain ⟨s0, -, hin⟩ := hE
    exact hin.2
  unfold barSched
  rw [ite_eq_right]
  rintro ⟨hc, -, hlt'⟩
  have := hT (of_decide_eq_true hc)
  omega

/-- `BarFacts.bar0_le` for a thread in the epilogue. -/
theorem bar0_le : (X.tr g).countP (Execution.isBarId 0) ≤ 9 := bars_le hpre hX hg hE

/-- `BarFacts.bar0_exit` for a thread that exits from the epilogue. -/
theorem bar0_exit {k pc : Nat} (hk : k0 ≤ k) (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    (X.tr g).countP (Execution.isBarId 0) = 9 := bars_exit hpre hX hg hE hk he

/-- `BarFacts.bar8_exit`: the named barriers of a thread that exits are those it made before
the epilogue. -/
theorem bar8_exit {k pc : Nat} (hk : k0 ≤ k) (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    (X.tr g).countP (Execution.isBarId 8) = ((X.tr g).take k0).countP (Execution.isBarId 8) :=
  count_exit hpre hX hg hE hk he (quiet_isBarId (by decide))

/-- `DirectFacts.matrixCount`, the equality: the matrix events of a thread that exits are
those it made before the epilogue. -/
theorem matrix_exit {k pc : Nat} (hk : k0 ≤ k) (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    (X.tr g).countP isMatrix = ((X.tr g).take k0).countP isMatrix :=
  count_exit hpre hX hg hE hk he quiet_isMatrix

/-! ### `Protocol.LifeFacts` -/

/-- `LifeFacts.store_wait` for a tensor store of the epilogue. -/
theorem store_wait {k j pc al pcx : Nat} {sp : TensorStore.Spec} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hx : X.get (g, j) = some ⟨pcx, .exit⟩) :
    ∃ w, k < w ∧ w < j ∧ BulkWaitsFor X .read (g, k) (g, w) := by
  have hlast := Execution.exit_last hX hg hx
  have hlt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hne : k ≠ j := by
    rintro rfl
    rw [he] at hx
    cases hx
  exact waits_for hpre hX hg hE hk he (by omega) hx (.inr rfl)

/-- `LifeFacts.state_polled`, `full_polled`, `UnionFacts.polled`: the successful polls of an
mbarrier before an event of the epilogue are those before the epilogue. -/
theorem polls_in {k : Nat} (hk : k0 ≤ k) (hlt : k < (X.tr g).length) (m : Loc) :
    okPolls m ((X.tr g).take k) = okPolls m ((X.tr g).take k0) :=
  count_in hpre hX hg hE hk hlt (quiet_okPoll m)

/-- The arrivals on an mbarrier before an event of the epilogue are those before the
epilogue. -/
theorem arrivals_in {k : Nat} (hk : k0 ≤ k) (hlt : k < (X.tr g).length) (m : Loc) :
    arrivals m ((X.tr g).take k) = arrivals m ((X.tr g).take k0) :=
  count_in hpre hX hg hE hk hlt (quiet_arrivesOn m)

/-! ### `Protocol.UnionFacts` and `Protocol.StoreCover` -/

/-- `UnionFacts.thread`, class `final`: a write event of the epilogue is a compute thread's,
with seven `bar.sync 0` before it, and a byte it covers is a byte of the union region of the
thread's block that the thread owns. -/
theorem wr_final {k pc : Nat} {a : Acc} {bs : List Byte} {l : Loc} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hl : a.Covers l) :
    g % L.block < 128 ∧ bar0Before X (g, k) = 7 ∧ InUnion L (g / L.block) l ∧
      finalOwner P l = g % L.block := by
  obtain ⟨s, j, -, -, ht, -, -, rfl, -, hb⟩ := wr_in hpre hX hg hE hk he
  have hbd := stAddr_bounds hpre ht j
  obtain ⟨h1, h2, h3, h4⟩ := hl
  simp only at h1 h2 h3 h4
  rw [block_mod hpre]
  refine ⟨ht, hb, ⟨h1, h2, ?_, ?_⟩, finalOwner_store hpre ht j h3 h4⟩
  · rw [hpre.sharedBase]; omega
  · rw [hpre.sharedBase]; omega

/-- The epilogue has no read event and no atomic event: a thread access there is a write. -/
theorem no_read {k : Nat} (hk : k0 ≤ k) (he : X.get (g, k) = some e) :
    (∀ a bs, e.kind ≠ .rd a bs) ∧ ∀ a o n, e.kind ≠ .rmw a o n := by
  rcases kind_in hpre hX hg hE hk he with ⟨f, h⟩ | ⟨a, bs, h⟩ | h | h | ⟨al, sp, h⟩ | h | h | h <;>
    rw [h] <;> exact ⟨fun _ _ h' => (nomatch h'), fun _ _ _ h' => (nomatch h')⟩

/-- `UnionFacts.store`, class `final`, and `StoreCover.store_in`: a tensor store of the
epilogue is the store leader's, with eight `bar.sync 0` before it, and every byte it reads is
in the union region of its block. -/
theorem ts_final {k pc al x y z : Nat} {sp : TensorStore.Spec} {l : Loc} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hl : TensorStore.readLoc sp x y z = some l) :
    g = storeLeader L (g / L.block) ∧ bar0Before X (g, k) = 8 ∧ InUnion L (g / L.block) l := by
  obtain ⟨i, ht, -, -, -, rfl, hb⟩ := ts_in hpre hX hg hE hk he
  obtain ⟨h1, h2, h3, h4⟩ := final_read_in i hl
  refine ⟨storeLeader_of hpre ht, hb, h1, h2, ?_, ?_⟩
  · rw [hpre.sharedBase]; exact h3
  · rw [hpre.sharedBase]; exact h4

/-- `UnionFacts.bar_fence` for a barrier event of the epilogue. -/
theorem bar_fence {k pc : Nat} {cnt : Option Nat} {mode : BarMode} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .bar 0 cnt mode⟩) (hb : bar0Before X (g, k) = 7) :
    0 < k ∧ ∃ pcf, X.get (g, k - 1) =
      some ⟨pcf, .fenceProxy (.async (some (.shared .cta))) none⟩ := by
  obtain ⟨h1, h2⟩ := (bar_in hpre hX hg hE hk he).2.2.2.2.2.2 hb
  exact ⟨h1, _, h2⟩

/-- `UnionFacts.store_bar_wait` for a tensor store and a later barrier of the epilogue. -/
theorem store_bar_wait {k k' pc al pce : Nat} {cnt : Option Nat} {mode : BarMode}
    {sp : TensorStore.Spec} (hk : k0 ≤ k) (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hkk : k < k') (he' : X.get (g, k') = some ⟨pce, .bar 0 cnt mode⟩) :
    ∃ w, k < w ∧ w < k' ∧ BulkWaitsFor X .read (g, k) (g, w) :=
  waits_for hpre hX hg hE hk he hkk he' (.inl ⟨_, _, _, rfl⟩)

/-- `StoreCover.final_cover`: at its eighth `bar.sync 0` a compute thread has written, with
seven barriers before the write, every byte of the union region of its block that it owns. -/
theorem final_cover_bar {k pc : Nat} {cnt : Option Nat} {mode : BarMode} {l : Loc}
    (hk : k0 ≤ k) (he : X.get (g, k) = some ⟨pc, .bar 0 cnt mode⟩)
    (hb : bar0Before X (g, k) = 7) (ht : g % L.block < 128) (hl : InUnion L (g / L.block) l)
    (ho : finalOwner P l = g % L.block) :
    ∃ i pcw aw bs, i < k ∧ X.get (g, i) = some ⟨pcw, .wr aw bs⟩ ∧ aw.Covers l ∧
      bar0Before X (g, i) = 7 := by
  rw [block_mod hpre] at ht ho
  obtain ⟨h1, h2, h3, h4⟩ := hl
  rw [hpre.sharedBase] at h3 h4
  obtain ⟨j, hj1, hj2⟩ := store_of_owner hpre ht h3 h4 ho
  obtain ⟨hlt, hbj, bs, hev⟩ := stores_done hpre hX hg hE hk he hb ht j
  exact ⟨_, _, _, bs, hlt, hev, ⟨h1, h2, hj1, hj2⟩, hbj⟩

/-! ### `Protocol.StoresIssued` and the frames -/

/-- `StoresIssued.final`: a tensor store of the epilogue with a slot that writes a byte of the
final state of `(s, h)` is a store of the store leader of the block of `(s, h)`, with eight
`bar.sync 0` before it; the slot is in range and the byte is the one `final_writeLoc` names. -/
theorem ts_state {k pc al x y z s h b : Nat} {sp : TensorStore.Spec} {v kk : Fin 128}
    (hk : k0 ≤ k) (hh : h < P.heads) (hb : b < 4)
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hw : TensorStore.writeLoc sp x y z = some ((P.stateLoc s h v kk).at b)) :
    g = storeLeader L (blockOf P s h) ∧ bar0Before X (g, k) = 8 ∧ s = seqOf P g ∧
      h = headOf P g ∧ ∃ i : Fin 16, sp = finalSpec P L g i.val ∧ x < 8 ∧ v.val = y ∧
        kk.val = 8 * i.val + x ∧ b = z := by
  obtain ⟨i, ht, -, -, -, rfl, hbar⟩ := ts_in hpre hX hg hE hk he
  obtain ⟨hx, hy, hz⟩ := final_write_lt hw
  rw [final_writeLoc hpre hg i hx hy hz] at hw
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
    stateLoc_at_inj (headOf_lt hpre hg) hh hz hb (Option.some.inj hw)
  refine ⟨?_, hbar, rfl, rfl, i, rfl, hx, rfl, rfl, rfl⟩
  rw [blockOf_own hpre]
  exact storeLeader_of hpre ht

/-- `StoresIssued.finalAsync` and the shared frame: a write event of the epilogue is in the
data part of the shared window of the thread's own block, so it covers no global byte. -/
theorem wr_frame {k pc : Nat} {a : Acc} {bs : List Byte} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) :
    a.loc.space = .shared ∧ a.loc.cta = g / L.block ∧ P.sharedBase + 32768 ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ P.sharedBase + 98304 := by
  obtain ⟨s, j, -, -, ht, -, -, rfl, -, -⟩ := wr_in hpre hX hg hE hk he
  have hbd := stAddr_bounds hpre ht j
  exact ⟨rfl, rfl, hbd.2.1, hbd.2.2⟩

/-- `StoresIssued.finalAsync`: no write event of the epilogue covers a byte of the final
state. -/
theorem wr_shared {k pc s h b : Nat} {a : Acc} {bs : List Byte} {v kk : Fin 128} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) : ¬ a.Covers ((P.stateLoc s h v kk).at b) := by
  obtain ⟨h1, -⟩ := wr_frame hpre hX hg hE hk he
  rintro ⟨h2, -⟩
  rw [h1] at h2
  cases h2

/-- `StoresIssued.stateIssued`: when the store leader exits from the epilogue, every byte of
the final state of its sequence and head is the write location of a slot of one of its tensor
stores. -/
theorem state_issued {k pc : Nat} (hk : k0 ≤ k) (he : X.get (g, k) = some ⟨pc, .exit⟩)
    (ht : tid g = 160) (v kk : Fin 128) {b : Nat} (hb : b < 4) :
    ∃ i pcs al sp x y z, i < k ∧ X.get (g, i) = some ⟨pcs, .tensorStore al sp⟩ ∧
      TensorStore.writeLoc sp x y z = some ((P.stateLoc (seqOf P g) (headOf P g) v kk).at b) := by
  obtain ⟨i, x, hw⟩ := final_cover hpre hg v kk hb
  obtain ⟨hlt, hev⟩ := stores_issued hpre hX hg hE hk he ht i
  exact ⟨_, _, _, _, x, v.val, b, hlt, hev, hw⟩

/-- `DirectFacts.storeBounds` for a tensor store of the epilogue. -/
theorem ts_bounds {k pc al : Nat} {sp : TensorStore.Spec} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩) :
    ¬ TensorHasOob sp.descriptor sp.origin sp.rows := by
  obtain ⟨i, -, -, -, -, rfl, -⟩ := ts_in hpre hX hg hE hk he
  exact final_noOob hpre hg i

/-- `DirectFacts.writeFrame` for a tensor store of the epilogue: a byte it writes is a byte of
the final state of the block's sequence and head. -/
theorem ts_writes_state {k pc al x y z : Nat} {sp : TensorStore.Spec} {l : Loc} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hw : TensorStore.writeLoc sp x y z = some l) : P.StateByte l := by
  obtain ⟨i, -, -, -, -, rfl, -⟩ := ts_in hpre hX hg hE hk he
  obtain ⟨hx, hy, hz⟩ := final_write_lt hw
  rw [final_writeLoc hpre hg i hx hy hz] at hw
  exact ⟨_, seqOf_lt hpre g, _, headOf_lt hpre hg, _, _, z, hz, (Option.some.inj hw).symm⟩

/-! ### Progress -/

/-- `RefProgress.exitAt`: an exit of the epilogue is at instruction 3835. -/
theorem exit_pc {k pc : Nat} (hk : k0 ≤ k) (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    pc = 3835 := by
  obtain ⟨s, -, -, -, rfl, -⟩ := exit_in hpre hX hg hE hk he
  rfl

/-- `RefProgress.bar0`: at every followed state of the epilogue, also the one after the
thread's last event, the number of `bar.sync 0` the thread has made is the number of the nine
barrier instructions before the state's instruction; and the state is at an instruction of the
epilogue, at sub-step 0. -/
theorem bars_at {k : Nat} {s : D} (hk : k0 ≤ k) (hle : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    ((X.tr g).take k).countP (Execution.isBarId 0) = (bar0Pcs.filter (· < s.site.pc)).length ∧
      3113 ≤ s.site.pc ∧ s.site.sub = 0 := by
  obtain ⟨s0, h0, hin⟩ := hE
  obtain ⟨pos, hr, -, -, hb⟩ := epilogue_weak hpre hX hg h0 hin hk hle hσ
  rw [hb, bars_eq pos, hr.site]
  refine ⟨rfl, ?_, ?_⟩
  · cases pos with
    | st j => rw [st_pc j]; omega
    | ts i => rw [ts_pc i]; omega
    | _ => decide
  · cases pos <;> rfl

/-- `RefProgress.barStep`: a barrier event of the epilogue is made at sub-step 0 and leads to
a later instruction of the epilogue. -/
theorem bar_step {k pc id : Nat} {cnt : Option Nat} {mode : BarMode} {d d' : D} (hk : k0 ≤ k)
    (hσ : Frame.stateAt (code L) X g k = some (some d))
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩)
    (hσ' : Frame.stateAt (code L) X g (k + 1) = some (some d')) :
    d.site.sub = 0 ∧ d.site.pc < d'.site.pc := by
  have hE' := hE
  obtain ⟨s0, h0, hin⟩ := hE'
  have hlt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨pos, hr, hon, hkp, hb⟩ := epilogue_weak hpre hX hg h0 hin hk (by omega) hσ
  obtain ⟨pos', hr', hon', hkp', hb'⟩ :=
    epilogue_weak hpre hX hg h0 hin (k := k + 1) (by omega) (by omega) hσ'
  have hne : pos ≠ .exit := by
    rintro rfl
    obtain ⟨-, -, -, -, -, h8, -⟩ := bar_in hpre hX hg hE hk he
    have : bar0Before X (g, k) = 9 := hb
    omega
  have hp' : pos' = nxt g pos := ord_inj hon' (onPath_nxt hon) (by rw [ord_nxt hon hne]; omega)
  rw [hr.site, hr'.site, hp']
  refine ⟨by cases pos <;> rfl, ?_⟩
  cases pos with
  | exit => exact absurd rfl hne
  | st j =>
    have hj := j.isLt
    by_cases h1 : j.val + 1 < 128
    · rw [nxt, dite_eq_left h1, st_pc, st_pc]
      simp only
      omega
    · rw [nxt, dite_eq_right h1, st_pc]
      show _ < 3774
      omega
  | ts i =>
    have hi := i.isLt
    by_cases h1 : i.val + 1 < 16
    · rw [nxt, dite_eq_left h1, ts_pc, ts_pc]
      simp only
      omega
    · rw [nxt, dite_eq_right h1, ts_pc]
      show _ < 3832
      omega
  | bar7 => simp only [nxt]; split <;> decide
  | bar8 => simp only [nxt]; split <;> decide
  | _ => simp only [nxt]; decide

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

end
end

section

public section

/-! # Epilogue phase: its share of the value layer's contract for the final state

The value layer's files for the two ends of the tile loop (`Proof/Values/Ends/`) take from the
epilogue where a compute thread stores its carry registers and how the store leader's tensor
stores pair the shared bytes with the bytes of the final state. This file proves those
statements for a thread in the epilogue (`Entered`, `Exports.lean`), in the vocabulary of
`Values/Ends/Defs.lean` and `Contract.lean`.

**The two descriptions agree** (evaluated on the tables, and by arithmetic):
`carryReg_eq` (entry `j` of the value layer's table `carryTable` names the register that store
`j` stores, `stSrc j`), `carryConst_eq` (its constant is `stOff j`), `laneOff_eq`
(`4 * laneOff tid = carryBase tid`), `swzAddr_eq` (`swzAddr` is this phase's `swzN`),
`finalSite_eq` (`finalSite j` is the site of position `st j`); `site_inj`: a site of the
epilogue is the site of one position.

**`FinalRef`**: `final_site` (a write event of the epilogue has seven `bar.sync 0` before it,
is a compute thread's, and its state is at a final-store site), `final_store` (the footprint of
the write at `finalSite j`), `final_first` (a state at `finalSite j` before event `k` is `j`
events after a state at `finalSite 0`).

**`StoreCtl.final`**: `final_ctl` (at `finalSite j`, if the carry register converts to a 32-bit
payload, the event is the write of exactly those bytes; the address never faults).

**The slots of the final-state stores** (`final_slots`): for a tensor store of the epilogue, a
slot that writes byte `b` of the entry `(v, k)` of the final state of `(s, h)` reads the shared
byte `swzAddr (shared_mem + 32768 + 4 * elemOf v k) + b` of the block of `(s, h)`; and
`final_slot_owner`: that byte was written by compute thread `32 (v / 32) + 4 (k % 8) + v / 2 %
4` of the block (`finalOwner`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32 PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol
open PTX.Kernels.FlashKdaFwd.Proof.Values.Ends (carryReg carryConst laneOff swzAddr finalSite
  elemOf)

noncomputable section
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat} {e : Event}

/-! ### The two descriptions agree -/

theorem carryReg_eq : ∀ j : Fin 128, carryReg j.val = stSrc j.val := by decide +kernel

theorem carryConst_eq : ∀ j : Fin 128, carryConst j.val = stOff j.val := by decide +kernel

theorem laneOff_eq (t : Nat) : 4 * laneOff t = carryBase t := by
  unfold laneOff carryBase
  omega

theorem swzAddr_eq (a : Nat) : swzAddr a = swzN a := (swzN_eq_swzAbs a).symm

theorem finalSite_eq (j : Fin 128) : finalSite j = (Pos.st j).site := rfl

/-- The address of store `j` in the value layer's words. -/
theorem stAddr_eq (hpre : Pre P L mem0) (j : Fin 128) :
    stAddr P g j.val = swzAddr (L.sharedBase + 4 * laneOff (g % L.block) + carryConst j.val) := by
  rw [swzAddr_eq, laneOff_eq, carryConst_eq j, hpre.sharedBase, block_mod hpre]
  rfl

/-- A site of the epilogue is the site of one position. -/
theorem site_inj {pos pos' : Pos} (h : pos.site = pos'.site) : pos = pos' := by
  cases pos <;> cases pos' <;> simp only [Pos.site, Site.store.injEq, Site.tensorCopy.injEq,
    Site.bar.injEq, Fin.mk.injEq, reduceCtorEq] at h <;>
    first
    | rfl
    | (congr 1; exact Fin.ext (by omega))
    | exact absurd h (by decide)

/-- **The compute thread that wrote the shared byte of such a slot**: thread
`32 (v / 32) + 4 (kk % 8) + v / 2 % 4` of the block (`finalOwner`). -/
theorem final_slot_owner (hpre : Pre P L mem0) (v kk : Fin 128) {b : Nat} (hb : b < 4)
    (c : Nat) :
    finalOwner P ⟨.shared, c, swzAddr (L.sharedBase + 32768 + 4 * elemOf v.val kk.val) + b⟩ =
      32 * (v.val / 32) + 4 * (kk.val % 8) + v.val / 2 % 4 := by
  have hk := kk.isLt
  have hv := v.isLt
  have ha := hpre.sharedAlignment
  rw [swzAddr_eq, hpre.sharedBase, ← swzN_add (by unfold elemOf; omega) hb]
  have e1 : P.sharedBase + 32768 + 4 * elemOf v.val kk.val + b =
      P.sharedBase + 32768 + 4096 * (kk.val / 8) + 32 * v.val + 4 * (kk.val % 8) + b := by
    unfold elemOf
    omega
  rw [e1]
  exact final_read_owner ⟨kk.val / 8, by omega⟩ (Nat.mod_lt _ (by decide)) hv hb c

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) {k0 : Nat} (hE : Entered P L X g k0)
include hpre hX hg hE

/-! ### `FinalRef` -/

/-- `FinalRef.site`: a write event of the epilogue has seven `bar.sync 0` before it and is an
event of a compute thread at one of the 128 final-store sites. -/
theorem final_site {k pc : Nat} {a : Acc} {bs : List Byte} (hk : k0 ≤ k)
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) :
    bar0Before X (g, k) = 7 ∧ g % L.block < 128 ∧
      ∃ d, ∃ j : Fin 128, stateAt (code L) X g k = some (some d) ∧ d.site = finalSite j := by
  obtain ⟨s, j, hσ, hs, ht, -, -, -, -, hb⟩ := wr_in hpre hX hg hE hk he
  rw [block_mod hpre]
  exact ⟨hb, ht, s, j, hσ, hs⟩

/-- `FinalRef.store`: the write of the `j`-th final store is of the four bytes at the address
of the `j`-th carry. -/
theorem final_store {k pc : Nat} {d : D} {a : Acc} {bs : List Byte} {j : Fin 128} (hk : k0 ≤ k)
    (hσ : stateAt (code L) X g k = some (some d)) (hs : d.site = finalSite j)
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) :
    a.size = 4 ∧ a.loc = ⟨.shared, g / L.block,
      swzAddr (L.sharedBase + 4 * laneOff (g % L.block) + carryConst j.val)⟩ := by
  obtain ⟨s, j', hσ', hs', -, -, -, rfl, -, -⟩ := wr_in hpre hX hg hE hk he
  rw [hσ] at hσ'
  obtain rfl := Option.some.inj (Option.some.inj hσ')
  obtain rfl : j = j' := by
    have h := site_inj (pos := .st j) (pos' := .st j') (by rw [← hs', ← finalSite_eq, hs])
    cases h
    rfl
  exact ⟨rfl, by rw [← stAddr_eq hpre j]⟩

/-- `FinalRef.first`: the final stores are consecutive events. -/
theorem final_first {k : Nat} {d : D} {j : Fin 128} (hk : k0 ≤ k) (hle : k ≤ (X.tr g).length)
    (hσ : stateAt (code L) X g k = some (some d)) (hs : d.site = finalSite j) :
    j.val ≤ k ∧ ∃ d0, stateAt (code L) X g (k - j.val) = some (some d0) ∧
      d0.site = finalSite 0 := by
  obtain ⟨s0, h0, hin⟩ := hE
  obtain ⟨pos, hr, hon, hkp, -⟩ := epilogue_weak hpre hX hg h0 hin hk hle hσ
  obtain rfl : pos = .st j := site_inj (by rw [← hr.site, hs, finalSite_eq])
  have hkj : k = k0 + 1 + j.val := by rw [hkp]; simp only [ord]; omega
  refine ⟨by omega, ?_⟩
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjp
  · obtain rfl : j = 0 := Fin.ext hj0
    exact ⟨d, by simpa using hσ, hs⟩
  · obtain ⟨s1, hσ1, pos1, hr1, hon1, hkp1, -⟩ :=
      epilogue_all hpre hX hg h0 hin (k := k0 + 1) (by omega) (by omega)
    obtain rfl : pos1 = .st 0 := ord_inj hon1 (show tid g < 128 from hon) (by
      show ord g pos1 = 1 + 0
      omega)
    exact ⟨s1, by rw [show k - j.val = k0 + 1 by omega]; exact hσ1, hr1.site⟩

/-! ### `StoreCtl.final` -/

/-- `StoreCtl.final`: at a final-store site, if the carry register converts to a 32-bit
payload, the event is the write of exactly those bytes. -/
theorem final_ctl {k : Nat} {d : D} {j : Fin 128} (hk : k0 ≤ k)
    (hσ : stateAt (code L) X g k = some (some d)) (hs : d.site = finalSite j)
    (he : X.get (g, k) = some e) {v' : Value}
    (hv : storeValue 32 (d.x (carryReg j.val)) = .ok v') :
    ∃ a, e = ⟨d.site.pc, .wr a v'.toBytes⟩ := by
  obtain ⟨s, pos, hσ', -, hr, -, -, -, -, hex⟩ := event_in hpre hX hg hE hk he
  rw [hσ] at hσ'
  obtain rfl := Option.some.inj (Option.some.inj hσ')
  obtain rfl : pos = .st j := site_inj (by rw [← hr.site, hs, finalSite_eq])
  rw [carryReg_eq j] at hv
  rcases hex with ⟨v, hv1, rfl⟩ | ⟨f, hf, -⟩
  · rw [hv] at hv1
    cases hv1
    exact ⟨_, by rw [hs, finalSite_eq]⟩
  · rw [hv] at hf
    cases hf

/-! ### The slots of the final-state stores -/

/-- **The shared byte of a slot of a final-state store**: a slot of a tensor store of the
epilogue that writes byte `b` of the entry `(v, kk)` of the final state of `(s, h)` reads byte
`b` of the swizzled entry `elemOf v kk` of the FP32 buffer of the block of `(s, h)`. -/
theorem final_slots {k pc al x y z s h b : Nat} {sp : TensorStore.Spec} {v kk : Fin 128}
    (hk : k0 ≤ k) (hh : h < P.heads) (hb : b < 4)
    (he : X.get (g, k) = some ⟨pc, .tensorStore al sp⟩)
    (hw : TensorStore.writeLoc sp x y z = some ((P.stateLoc s h v kk).at b)) :
    TensorStore.readLoc sp x y z = some ⟨.shared, blockOf P s h,
      swzAddr (L.sharedBase + 32768 + 4 * elemOf v.val kk.val) + b⟩ := by
  obtain ⟨-, -, rfl, rfl, i, rfl, hx, rfl, hkk, rfl⟩ := ts_state hpre hX hg hE hk hh hb he hw
  have hi := i.isLt
  have ha := hpre.sharedAlignment
  rw [final_readLoc hpre i hx v.isLt hb, blockOf_own hpre, swzAddr_eq, hpre.sharedBase]
  have e1 : P.sharedBase + 32768 + 4096 * i.val + 32 * v.val + 4 * x + b =
      P.sharedBase + 32768 + 4 * elemOf v.val kk.val + b := by
    unfold elemOf
    omega
  rw [e1, swzN_add (by unfold elemOf; omega) hb]

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

end
end
