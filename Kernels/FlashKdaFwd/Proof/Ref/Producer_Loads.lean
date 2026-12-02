-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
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
public import Kernels.FlashKdaFwd.Proof.Ref.TensorLoad
import Kernels.FlashKdaFwd.Proof.Ref.TransitionEquationsV5
import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
public import Kernels.FlashKdaFwd.Proof.Protocol.Layout
public import Kernels.FlashKdaFwd.Proof.Contracts

open PTX.Kernels.FlashKdaFwd.Protocol (AccessOf AsyncOf)
open PTX.V5 (okPoll arrivesOn arrivals okPoll_wait arrivesOn_arrive)

/-! # Operand loads and protocol guarantees of the producer phase -/

section

/-! # Operand loads of the producer phase -/

section

public section

/-! # The tensor loads of copy 0 of the tile body: events and steps

For each of the 70 load sites of the copy, `ev_load_<site>` reads the operand registers of the
`cp.async.bulk.tensor` instruction off the concrete state (`reg_w`, `reg_g`: the registers are
live at the site and have the kinds the instruction needs), rewrites them with the closed forms
of the invariant and concludes the event in closed form by `ev_tile` (`Shapes.lean`).
`good_loadA` is the case analysis over the 70 positions: the event, the machine's
successor (`next_tensorCopy_<site>`), the step lemma of the site and the ledger. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

theorem ev_load_16 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 0) ⟨.tensorCopy 16, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 16, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 16).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 16).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 0) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 679) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 0) (by decide) (tt := u) (by omega) (rs := [681, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_17 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 1) ⟨.tensorCopy 17, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 17, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 17).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 17).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 1) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 683) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 684) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 1) (by decide) (tt := u) (by omega) (rs := [684, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_18 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 2) ⟨.tensorCopy 18, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 18, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 18).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 18).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 2) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 686) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 687) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 2) (by decide) (tt := u) (by omega) (rs := [687, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_19 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 3) ⟨.tensorCopy 19, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 19, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 19).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 19).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 3) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 688) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 689) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 3) (by decide) (tt := u) (by omega) (rs := [689, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_20 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 4) ⟨.tensorCopy 20, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 20, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 20).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 20).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 4) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 690) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 691) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 4) (by decide) (tt := u) (by omega) (rs := [691, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_21 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 5) ⟨.tensorCopy 21, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 21, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 21).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 21).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 5) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 692) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 693) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 5) (by decide) (tt := u) (by omega) (rs := [693, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_22 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 6) ⟨.tensorCopy 22, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 22, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 22).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 22).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 6) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 694) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 695) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 6) (by decide) (tt := u) (by omega) (rs := [695, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_23 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 7) ⟨.tensorCopy 23, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 23, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 23).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 23).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 7) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 696) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 697) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 7) (by decide) (tt := u) (by omega) (rs := [697, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_24 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 8) ⟨.tensorCopy 24, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 24, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 24).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 24).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 8) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 698) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 699) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 8) (by decide) (tt := u) (by omega) (rs := [699, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_25 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 9) ⟨.tensorCopy 25, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 25, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 25).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 25).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 9) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 700) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 701) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 9) (by decide) (tt := u) (by omega) (rs := [701, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_26 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 10) ⟨.tensorCopy 26, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 26, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 26).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 26).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 10) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 702) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 703) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 10) (by decide) (tt := u) (by omega) (rs := [703, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_27 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 11) ⟨.tensorCopy 27, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 27, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 27).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 27).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 11) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 704) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 705) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 11) (by decide) (tt := u) (by omega) (rs := [705, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_28 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 12) ⟨.tensorCopy 28, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 28, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 28).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 28).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 12) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 706) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 707) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 12) (by decide) (tt := u) (by omega) (rs := [707, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_29 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 13) ⟨.tensorCopy 29, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 29, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 29).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 29).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 13) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 708) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 709) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 13) (by decide) (tt := u) (by omega) (rs := [709, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_30 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 14) ⟨.tensorCopy 30, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 30, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 30).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 30).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 14) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 710) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 711) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 14) (by decide) (tt := u) (by omega) (rs := [711, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_31 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 15) ⟨.tensorCopy 31, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 31, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 31).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 31).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 15) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 712) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 713) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 682) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 685) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 15) (by decide) (tt := u) (by omega) (rs := [713, 682, 685]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_32 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 16) ⟨.tensorCopy 32, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 32, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 32).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 32).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 16) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 714) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2875) (by lit_mem) (i := 1) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 715) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0
  exact ev_tile hpre hg (i := 16) (by decide) (tt := u) (by omega) (rs := [715]) hf
    rm rd rb rp (.cons r0 .nil)

theorem ev_load_33 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 17) ⟨.tensorCopy 33, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 33, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 33).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 33).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 17) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 716) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 17) (by decide) (tt := u) (by omega) (rs := [681, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_34 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 18) ⟨.tensorCopy 34, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 34, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 34).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 34).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 18) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 718) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 719) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 18) (by decide) (tt := u) (by omega) (rs := [719, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_35 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 19) ⟨.tensorCopy 35, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 35, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 35).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 35).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 19) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 720) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 721) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 19) (by decide) (tt := u) (by omega) (rs := [721, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_36 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 20) ⟨.tensorCopy 36, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 36, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 36).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 36).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 20) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 722) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 723) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 20) (by decide) (tt := u) (by omega) (rs := [723, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_37 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 21) ⟨.tensorCopy 37, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 37, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 37).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 37).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 21) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 724) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 725) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 21) (by decide) (tt := u) (by omega) (rs := [725, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_38 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 22) ⟨.tensorCopy 38, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 38, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 38).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 38).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 22) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 726) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 727) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 22) (by decide) (tt := u) (by omega) (rs := [727, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_39 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 23) ⟨.tensorCopy 39, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 39, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 39).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 39).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 23) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 728) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 729) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 23) (by decide) (tt := u) (by omega) (rs := [729, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_40 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 24) ⟨.tensorCopy 40, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 40, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 40).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 40).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 24) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 730) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 731) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 24) (by decide) (tt := u) (by omega) (rs := [731, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_41 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 25) ⟨.tensorCopy 41, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 41, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 41).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 41).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 25) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 732) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 733) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 25) (by decide) (tt := u) (by omega) (rs := [733, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_42 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 26) ⟨.tensorCopy 42, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 42, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 42).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 42).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 26) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 734) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 735) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 26) (by decide) (tt := u) (by omega) (rs := [735, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_43 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 27) ⟨.tensorCopy 43, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 43, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 43).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 43).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 27) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 736) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 737) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 27) (by decide) (tt := u) (by omega) (rs := [737, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_44 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 28) ⟨.tensorCopy 44, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 44, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 44).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 44).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 28) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 738) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 739) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 28) (by decide) (tt := u) (by omega) (rs := [739, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_45 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 29) ⟨.tensorCopy 45, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 45, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 45).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 45).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 29) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 740) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 741) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 29) (by decide) (tt := u) (by omega) (rs := [741, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_46 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 30) ⟨.tensorCopy 46, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 46, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 46).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 46).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 30) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 742) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 743) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 30) (by decide) (tt := u) (by omega) (rs := [743, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_47 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 31) ⟨.tensorCopy 47, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 47, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 47).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 47).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 31) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 744) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 745) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 31) (by decide) (tt := u) (by omega) (rs := [745, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_48 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 32) ⟨.tensorCopy 48, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 48, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 48).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 48).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 32) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 746) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 747) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 32) (by decide) (tt := u) (by omega) (rs := [747, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_49 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 33) ⟨.tensorCopy 49, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 49, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 49).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 49).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 33) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 748) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 33) (by decide) (tt := u) (by omega) (rs := [681, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_50 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 34) ⟨.tensorCopy 50, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 50, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 50).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 50).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 34) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 749) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 719) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 34) (by decide) (tt := u) (by omega) (rs := [719, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_51 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 35) ⟨.tensorCopy 51, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 51, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 51).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 51).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 35) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 750) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 721) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 35) (by decide) (tt := u) (by omega) (rs := [721, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_52 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 36) ⟨.tensorCopy 52, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 52, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 52).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 52).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 36) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 751) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 723) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 36) (by decide) (tt := u) (by omega) (rs := [723, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_53 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 37) ⟨.tensorCopy 53, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 53, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 53).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 53).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 37) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 752) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 725) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 37) (by decide) (tt := u) (by omega) (rs := [725, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_54 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 38) ⟨.tensorCopy 54, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 54, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 54).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 54).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 38) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 753) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 727) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 38) (by decide) (tt := u) (by omega) (rs := [727, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_55 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 39) ⟨.tensorCopy 55, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 55, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 55).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 55).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 39) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 754) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 729) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 39) (by decide) (tt := u) (by omega) (rs := [729, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_56 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 40) ⟨.tensorCopy 56, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 56, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 56).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 56).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 40) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 755) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 731) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 40) (by decide) (tt := u) (by omega) (rs := [731, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_57 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 41) ⟨.tensorCopy 57, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 57, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 57).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 57).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 41) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 756) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 733) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 41) (by decide) (tt := u) (by omega) (rs := [733, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_58 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 42) ⟨.tensorCopy 58, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 58, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 58).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 58).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 42) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 757) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 735) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 42) (by decide) (tt := u) (by omega) (rs := [735, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_59 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 43) ⟨.tensorCopy 59, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 59, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 59).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 59).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 43) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 758) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 737) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 43) (by decide) (tt := u) (by omega) (rs := [737, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_60 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 44) ⟨.tensorCopy 60, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 60, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 60).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 60).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 44) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 759) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 739) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 44) (by decide) (tt := u) (by omega) (rs := [739, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_61 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 45) ⟨.tensorCopy 61, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 61, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 61).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 61).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 45) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 760) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 741) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 45) (by decide) (tt := u) (by omega) (rs := [741, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_62 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 46) ⟨.tensorCopy 62, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 62, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 62).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 62).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 46) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 761) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 743) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 46) (by decide) (tt := u) (by omega) (rs := [743, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_63 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 47) ⟨.tensorCopy 63, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 63, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 63).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 63).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 47) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 762) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 745) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 47) (by decide) (tt := u) (by omega) (rs := [745, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_64 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 48) ⟨.tensorCopy 64, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 64, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 64).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 64).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 48) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 763) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 747) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 48) (by decide) (tt := u) (by omega) (rs := [747, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_65 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 49) ⟨.tensorCopy 65, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 65, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 65).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 65).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 49) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 764) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 49) (by decide) (tt := u) (by omega) (rs := [681, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_66 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 50) ⟨.tensorCopy 66, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 66, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 66).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 66).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 50) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 765) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 719) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 50) (by decide) (tt := u) (by omega) (rs := [719, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_67 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 51) ⟨.tensorCopy 67, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 67, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 67).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 67).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 51) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 766) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 721) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 51) (by decide) (tt := u) (by omega) (rs := [721, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_68 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 52) ⟨.tensorCopy 68, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 68, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 68).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 68).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 52) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 767) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 723) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 52) (by decide) (tt := u) (by omega) (rs := [723, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_69 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 53) ⟨.tensorCopy 69, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 69, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 69).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 69).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 53) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 768) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 725) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 53) (by decide) (tt := u) (by omega) (rs := [725, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_70 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 54) ⟨.tensorCopy 70, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 70, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 70).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 70).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 54) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 769) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 727) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 54) (by decide) (tt := u) (by omega) (rs := [727, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_71 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 55) ⟨.tensorCopy 71, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 71, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 71).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 71).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 55) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 770) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 729) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 55) (by decide) (tt := u) (by omega) (rs := [729, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_72 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 56) ⟨.tensorCopy 72, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 72, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 72).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 72).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 56) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 771) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 731) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 56) (by decide) (tt := u) (by omega) (rs := [731, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_73 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 57) ⟨.tensorCopy 73, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 73, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 73).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 73).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 57) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 772) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 733) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 57) (by decide) (tt := u) (by omega) (rs := [733, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_74 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 58) ⟨.tensorCopy 74, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 74, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 74).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 74).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 58) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 773) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 735) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 58) (by decide) (tt := u) (by omega) (rs := [735, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_75 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 59) ⟨.tensorCopy 75, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 75, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 75).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 75).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 59) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 774) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 737) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 59) (by decide) (tt := u) (by omega) (rs := [737, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_76 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 60) ⟨.tensorCopy 76, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 76, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 76).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 76).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 60) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 775) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 739) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 60) (by decide) (tt := u) (by omega) (rs := [739, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_77 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 61) ⟨.tensorCopy 77, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 77, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 77).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 77).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 61) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 776) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 741) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 61) (by decide) (tt := u) (by omega) (rs := [741, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_78 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 62) ⟨.tensorCopy 78, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 78, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 78).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 78).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 62) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 777) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 743) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 62) (by decide) (tt := u) (by omega) (rs := [743, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_79 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 63) ⟨.tensorCopy 79, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 79, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 79).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 79).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 63) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 778) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 745) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 63) (by decide) (tt := u) (by omega) (rs := [745, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_80 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 64) ⟨.tensorCopy 80, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 80, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 80).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 80).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 64) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 779) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 747) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 64) (by decide) (tt := u) (by omega) (rs := [747, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_81 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 65) ⟨.tensorCopy 81, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 81, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 81).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 81).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 65) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 780) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2879) (by lit_mem) (i := 5) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1
  exact ev_tile hpre hg (i := 65) (by decide) (tt := u) (by omega) (rs := [681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 .nil))

theorem ev_load_82 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 66) ⟨.tensorCopy 82, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 82, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 82).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 82).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 66) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 781) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2880) (by lit_mem) (i := 6) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 66) (by decide) (tt := u) (by omega) (rs := [681, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_83 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 67) ⟨.tensorCopy 83, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 83, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 83).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 83).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 67) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 782) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2880) (by lit_mem) (i := 6) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 719) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 67) (by decide) (tt := u) (by omega) (rs := [719, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_84 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 68) ⟨.tensorCopy 84, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 84, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 84).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 84).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 68) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 783) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2881) (by lit_mem) (i := 7) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 68) (by decide) (tt := u) (by omega) (rs := [681, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_85 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 69) ⟨.tensorCopy 85, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 85, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 85).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 85).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 0 u 69) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 784) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2881) (by lit_mem) (i := 7) rfl
  have rb := reg_w hat (r := 680) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2871) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 719) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 681) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 717) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 69) (by decide) (tt := u) (by omega) (rs := [719, 681, 717]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

set_option maxRecDepth 8000 in
/-- **Every load position of copy 0 is good for the event fired at it.** -/
theorem good_loadA (hpre : Pre P L mem0) (hg : g < L.threads) (u : Nat) (i : Fin 70)
    (h : RefAt P g (.load 0 u i) ⟨(Pos.load 0 u i).site, w, p, x⟩)
    (hat : (code L g).AtD ⟨(Pos.load 0 u i).site, w, p, x⟩ t)
    (hc : kernel.code[(Pos.load 0 u i).site.pc]? = some ins)
    (hf : Fires (Pos.load 0 u i).site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g (.load 0 u i) w p x e := by
  fin_cases i
  · exact good_issue hpre (by decide) (ev_load_16 hpre hg h hat hc hf)
      (next_tensorCopy_16 w p x e) (st_load_16 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_17 hpre hg h hat hc hf)
      (next_tensorCopy_17 w p x e) (st_load_17 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_18 hpre hg h hat hc hf)
      (next_tensorCopy_18 w p x e) (st_load_18 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_19 hpre hg h hat hc hf)
      (next_tensorCopy_19 w p x e) (st_load_19 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_20 hpre hg h hat hc hf)
      (next_tensorCopy_20 w p x e) (st_load_20 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_21 hpre hg h hat hc hf)
      (next_tensorCopy_21 w p x e) (st_load_21 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_22 hpre hg h hat hc hf)
      (next_tensorCopy_22 w p x e) (st_load_22 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_23 hpre hg h hat hc hf)
      (next_tensorCopy_23 w p x e) (st_load_23 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_24 hpre hg h hat hc hf)
      (next_tensorCopy_24 w p x e) (st_load_24 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_25 hpre hg h hat hc hf)
      (next_tensorCopy_25 w p x e) (st_load_25 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_26 hpre hg h hat hc hf)
      (next_tensorCopy_26 w p x e) (st_load_26 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_27 hpre hg h hat hc hf)
      (next_tensorCopy_27 w p x e) (st_load_27 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_28 hpre hg h hat hc hf)
      (next_tensorCopy_28 w p x e) (st_load_28 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_29 hpre hg h hat hc hf)
      (next_tensorCopy_29 w p x e) (st_load_29 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_30 hpre hg h hat hc hf)
      (next_tensorCopy_30 w p x e) (st_load_30 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_31 hpre hg h hat hc hf)
      (next_tensorCopy_31 w p x e) (st_load_31 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_32 hpre hg h hat hc hf)
      (next_tensorCopy_32 w p x e) (st_load_32 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_33 hpre hg h hat hc hf)
      (next_tensorCopy_33 w p x e) (st_load_33 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_34 hpre hg h hat hc hf)
      (next_tensorCopy_34 w p x e) (st_load_34 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_35 hpre hg h hat hc hf)
      (next_tensorCopy_35 w p x e) (st_load_35 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_36 hpre hg h hat hc hf)
      (next_tensorCopy_36 w p x e) (st_load_36 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_37 hpre hg h hat hc hf)
      (next_tensorCopy_37 w p x e) (st_load_37 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_38 hpre hg h hat hc hf)
      (next_tensorCopy_38 w p x e) (st_load_38 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_39 hpre hg h hat hc hf)
      (next_tensorCopy_39 w p x e) (st_load_39 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_40 hpre hg h hat hc hf)
      (next_tensorCopy_40 w p x e) (st_load_40 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_41 hpre hg h hat hc hf)
      (next_tensorCopy_41 w p x e) (st_load_41 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_42 hpre hg h hat hc hf)
      (next_tensorCopy_42 w p x e) (st_load_42 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_43 hpre hg h hat hc hf)
      (next_tensorCopy_43 w p x e) (st_load_43 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_44 hpre hg h hat hc hf)
      (next_tensorCopy_44 w p x e) (st_load_44 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_45 hpre hg h hat hc hf)
      (next_tensorCopy_45 w p x e) (st_load_45 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_46 hpre hg h hat hc hf)
      (next_tensorCopy_46 w p x e) (st_load_46 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_47 hpre hg h hat hc hf)
      (next_tensorCopy_47 w p x e) (st_load_47 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_48 hpre hg h hat hc hf)
      (next_tensorCopy_48 w p x e) (st_load_48 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_49 hpre hg h hat hc hf)
      (next_tensorCopy_49 w p x e) (st_load_49 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_50 hpre hg h hat hc hf)
      (next_tensorCopy_50 w p x e) (st_load_50 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_51 hpre hg h hat hc hf)
      (next_tensorCopy_51 w p x e) (st_load_51 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_52 hpre hg h hat hc hf)
      (next_tensorCopy_52 w p x e) (st_load_52 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_53 hpre hg h hat hc hf)
      (next_tensorCopy_53 w p x e) (st_load_53 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_54 hpre hg h hat hc hf)
      (next_tensorCopy_54 w p x e) (st_load_54 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_55 hpre hg h hat hc hf)
      (next_tensorCopy_55 w p x e) (st_load_55 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_56 hpre hg h hat hc hf)
      (next_tensorCopy_56 w p x e) (st_load_56 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_57 hpre hg h hat hc hf)
      (next_tensorCopy_57 w p x e) (st_load_57 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_58 hpre hg h hat hc hf)
      (next_tensorCopy_58 w p x e) (st_load_58 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_59 hpre hg h hat hc hf)
      (next_tensorCopy_59 w p x e) (st_load_59 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_60 hpre hg h hat hc hf)
      (next_tensorCopy_60 w p x e) (st_load_60 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_61 hpre hg h hat hc hf)
      (next_tensorCopy_61 w p x e) (st_load_61 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_62 hpre hg h hat hc hf)
      (next_tensorCopy_62 w p x e) (st_load_62 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_63 hpre hg h hat hc hf)
      (next_tensorCopy_63 w p x e) (st_load_63 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_64 hpre hg h hat hc hf)
      (next_tensorCopy_64 w p x e) (st_load_64 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_65 hpre hg h hat hc hf)
      (next_tensorCopy_65 w p x e) (st_load_65 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_66 hpre hg h hat hc hf)
      (next_tensorCopy_66 w p x e) (st_load_66 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_67 hpre hg h hat hc hf)
      (next_tensorCopy_67 w p x e) (st_load_67 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_68 hpre hg h hat hc hf)
      (next_tensorCopy_68 w p x e) (st_load_68 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_69 hpre hg h hat hc hf)
      (next_tensorCopy_69 w p x e) (st_load_69 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_70 hpre hg h hat hc hf)
      (next_tensorCopy_70 w p x e) (st_load_70 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_71 hpre hg h hat hc hf)
      (next_tensorCopy_71 w p x e) (st_load_71 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_72 hpre hg h hat hc hf)
      (next_tensorCopy_72 w p x e) (st_load_72 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_73 hpre hg h hat hc hf)
      (next_tensorCopy_73 w p x e) (st_load_73 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_74 hpre hg h hat hc hf)
      (next_tensorCopy_74 w p x e) (st_load_74 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_75 hpre hg h hat hc hf)
      (next_tensorCopy_75 w p x e) (st_load_75 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_76 hpre hg h hat hc hf)
      (next_tensorCopy_76 w p x e) (st_load_76 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_77 hpre hg h hat hc hf)
      (next_tensorCopy_77 w p x e) (st_load_77 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_78 hpre hg h hat hc hf)
      (next_tensorCopy_78 w p x e) (st_load_78 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_79 hpre hg h hat hc hf)
      (next_tensorCopy_79 w p x e) (st_load_79 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_80 hpre hg h hat hc hf)
      (next_tensorCopy_80 w p x e) (st_load_80 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_81 hpre hg h hat hc hf)
      (next_tensorCopy_81 w p x e) (st_load_81 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_82 hpre hg h hat hc hf)
      (next_tensorCopy_82 w p x e) (st_load_82 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_83 hpre hg h hat hc hf)
      (next_tensorCopy_83 w p x e) (st_load_83 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_84 hpre hg h hat hc hf)
      (next_tensorCopy_84 w p x e) (st_load_84 hpre hg h)
  · have hev := ev_load_85 hpre hg h hat hc hf
    exact good_plain hev (next_tensorCopy_85 w p x e) (st_last0 hpre h)
      (ledEv_issue hpre hev)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end
end

section

public section

/-! # The tensor loads of copy 1 of the tile body: events and steps

For each of the 70 load sites of the copy, `ev_load_<site>` reads the operand registers of the
`cp.async.bulk.tensor` instruction off the concrete state (`reg_w`, `reg_g`: the registers are
live at the site and have the kinds the instruction needs), rewrites them with the closed forms
of the invariant and concludes the event in closed form by `ev_tile` (`Shapes.lean`).
`good_loadB` is the case analysis over the 70 positions: the event, the machine's
successor (`next_tensorCopy_<site>`), the step lemma of the site and the ledger. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

theorem ev_load_86 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 0) ⟨.tensorCopy 86, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 86, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 86).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 86).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 0) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 803) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 0) (by decide) (tt := u + 1) (by omega) (rs := [805, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_87 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 1) ⟨.tensorCopy 87, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 87, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 87).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 87).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 1) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 807) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 808) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 1) (by decide) (tt := u + 1) (by omega) (rs := [808, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_88 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 2) ⟨.tensorCopy 88, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 88, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 88).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 88).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 2) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 810) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 811) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 2) (by decide) (tt := u + 1) (by omega) (rs := [811, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_89 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 3) ⟨.tensorCopy 89, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 89, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 89).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 89).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 3) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 812) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 813) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 3) (by decide) (tt := u + 1) (by omega) (rs := [813, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_90 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 4) ⟨.tensorCopy 90, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 90, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 90).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 90).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 4) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 814) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 815) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 4) (by decide) (tt := u + 1) (by omega) (rs := [815, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_91 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 5) ⟨.tensorCopy 91, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 91, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 91).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 91).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 5) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 816) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 817) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 5) (by decide) (tt := u + 1) (by omega) (rs := [817, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_92 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 6) ⟨.tensorCopy 92, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 92, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 92).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 92).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 6) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 818) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 819) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 6) (by decide) (tt := u + 1) (by omega) (rs := [819, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_93 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 7) ⟨.tensorCopy 93, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 93, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 93).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 93).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 7) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 820) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 821) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 7) (by decide) (tt := u + 1) (by omega) (rs := [821, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_94 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 8) ⟨.tensorCopy 94, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 94, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 94).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 94).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 8) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 822) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 823) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 8) (by decide) (tt := u + 1) (by omega) (rs := [823, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_95 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 9) ⟨.tensorCopy 95, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 95, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 95).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 95).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 9) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 824) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 825) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 9) (by decide) (tt := u + 1) (by omega) (rs := [825, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_96 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 10) ⟨.tensorCopy 96, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 96, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 96).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 96).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 10) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 826) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 827) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 10) (by decide) (tt := u + 1) (by omega) (rs := [827, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_97 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 11) ⟨.tensorCopy 97, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 97, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 97).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 97).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 11) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 828) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 829) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 11) (by decide) (tt := u + 1) (by omega) (rs := [829, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_98 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 12) ⟨.tensorCopy 98, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 98, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 98).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 98).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 12) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 830) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 831) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 12) (by decide) (tt := u + 1) (by omega) (rs := [831, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_99 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 13) ⟨.tensorCopy 99, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 99, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 99).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 99).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 13) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 832) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 833) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 13) (by decide) (tt := u + 1) (by omega) (rs := [833, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_100 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 14) ⟨.tensorCopy 100, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 100, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 100).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 100).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 14) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 834) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 835) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 14) (by decide) (tt := u + 1) (by omega) (rs := [835, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_101 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 15) ⟨.tensorCopy 101, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 101, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 101).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 101).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 15) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 836) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 837) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 806) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 809) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 15) (by decide) (tt := u + 1) (by omega) (rs := [837, 806, 809]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_102 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 16) ⟨.tensorCopy 102, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 102, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 102).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 102).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 16) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 838) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2875) (by lit_mem) (i := 1) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 839) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0
  exact ev_tile hpre hg (i := 16) (by decide) (tt := u + 1) (by omega) (rs := [839]) hf
    rm rd rb rp (.cons r0 .nil)

theorem ev_load_103 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 17) ⟨.tensorCopy 103, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 103, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 103).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 103).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 17) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 840) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 17) (by decide) (tt := u + 1) (by omega) (rs := [805, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_104 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 18) ⟨.tensorCopy 104, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 104, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 104).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 104).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 18) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 842) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 843) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 18) (by decide) (tt := u + 1) (by omega) (rs := [843, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_105 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 19) ⟨.tensorCopy 105, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 105, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 105).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 105).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 19) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 844) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 845) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 19) (by decide) (tt := u + 1) (by omega) (rs := [845, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_106 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 20) ⟨.tensorCopy 106, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 106, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 106).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 106).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 20) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 846) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 847) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 20) (by decide) (tt := u + 1) (by omega) (rs := [847, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_107 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 21) ⟨.tensorCopy 107, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 107, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 107).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 107).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 21) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 848) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 849) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 21) (by decide) (tt := u + 1) (by omega) (rs := [849, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_108 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 22) ⟨.tensorCopy 108, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 108, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 108).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 108).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 22) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 850) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 851) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 22) (by decide) (tt := u + 1) (by omega) (rs := [851, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_109 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 23) ⟨.tensorCopy 109, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 109, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 109).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 109).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 23) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 852) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 853) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 23) (by decide) (tt := u + 1) (by omega) (rs := [853, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_110 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 24) ⟨.tensorCopy 110, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 110, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 110).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 110).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 24) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 854) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 855) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 24) (by decide) (tt := u + 1) (by omega) (rs := [855, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_111 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 25) ⟨.tensorCopy 111, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 111, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 111).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 111).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 25) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 856) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 857) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 25) (by decide) (tt := u + 1) (by omega) (rs := [857, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_112 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 26) ⟨.tensorCopy 112, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 112, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 112).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 112).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 26) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 858) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 859) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 26) (by decide) (tt := u + 1) (by omega) (rs := [859, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_113 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 27) ⟨.tensorCopy 113, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 113, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 113).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 113).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 27) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 860) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 861) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 27) (by decide) (tt := u + 1) (by omega) (rs := [861, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_114 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 28) ⟨.tensorCopy 114, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 114, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 114).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 114).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 28) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 862) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 863) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 28) (by decide) (tt := u + 1) (by omega) (rs := [863, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_115 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 29) ⟨.tensorCopy 115, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 115, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 115).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 115).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 29) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 864) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 865) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 29) (by decide) (tt := u + 1) (by omega) (rs := [865, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_116 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 30) ⟨.tensorCopy 116, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 116, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 116).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 116).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 30) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 866) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 867) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 30) (by decide) (tt := u + 1) (by omega) (rs := [867, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_117 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 31) ⟨.tensorCopy 117, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 117, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 117).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 117).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 31) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 868) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 869) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 31) (by decide) (tt := u + 1) (by omega) (rs := [869, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_118 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 32) ⟨.tensorCopy 118, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 118, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 118).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 118).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 32) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 870) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 871) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 32) (by decide) (tt := u + 1) (by omega) (rs := [871, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_119 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 33) ⟨.tensorCopy 119, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 119, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 119).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 119).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 33) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 872) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 33) (by decide) (tt := u + 1) (by omega) (rs := [805, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_120 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 34) ⟨.tensorCopy 120, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 120, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 120).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 120).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 34) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 873) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 843) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 34) (by decide) (tt := u + 1) (by omega) (rs := [843, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_121 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 35) ⟨.tensorCopy 121, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 121, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 121).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 121).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 35) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 874) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 845) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 35) (by decide) (tt := u + 1) (by omega) (rs := [845, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_122 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 36) ⟨.tensorCopy 122, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 122, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 122).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 122).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 36) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 875) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 847) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 36) (by decide) (tt := u + 1) (by omega) (rs := [847, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_123 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 37) ⟨.tensorCopy 123, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 123, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 123).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 123).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 37) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 876) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 849) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 37) (by decide) (tt := u + 1) (by omega) (rs := [849, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_124 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 38) ⟨.tensorCopy 124, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 124, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 124).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 124).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 38) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 877) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 851) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 38) (by decide) (tt := u + 1) (by omega) (rs := [851, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_125 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 39) ⟨.tensorCopy 125, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 125, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 125).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 125).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 39) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 878) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 853) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 39) (by decide) (tt := u + 1) (by omega) (rs := [853, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_126 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 40) ⟨.tensorCopy 126, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 126, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 126).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 126).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 40) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 879) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 855) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 40) (by decide) (tt := u + 1) (by omega) (rs := [855, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_127 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 41) ⟨.tensorCopy 127, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 127, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 127).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 127).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 41) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 880) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 857) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 41) (by decide) (tt := u + 1) (by omega) (rs := [857, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_128 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 42) ⟨.tensorCopy 128, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 128, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 128).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 128).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 42) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 881) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 859) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 42) (by decide) (tt := u + 1) (by omega) (rs := [859, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_129 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 43) ⟨.tensorCopy 129, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 129, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 129).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 129).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 43) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 882) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 861) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 43) (by decide) (tt := u + 1) (by omega) (rs := [861, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_130 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 44) ⟨.tensorCopy 130, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 130, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 130).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 130).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 44) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 883) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 863) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 44) (by decide) (tt := u + 1) (by omega) (rs := [863, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_131 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 45) ⟨.tensorCopy 131, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 131, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 131).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 131).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 45) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 884) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 865) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 45) (by decide) (tt := u + 1) (by omega) (rs := [865, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_132 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 46) ⟨.tensorCopy 132, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 132, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 132).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 132).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 46) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 885) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 867) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 46) (by decide) (tt := u + 1) (by omega) (rs := [867, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_133 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 47) ⟨.tensorCopy 133, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 133, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 133).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 133).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 47) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 886) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 869) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 47) (by decide) (tt := u + 1) (by omega) (rs := [869, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_134 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 48) ⟨.tensorCopy 134, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 134, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 134).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 134).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 48) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 887) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 871) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 48) (by decide) (tt := u + 1) (by omega) (rs := [871, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_135 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 49) ⟨.tensorCopy 135, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 135, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 135).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 135).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 49) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 888) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 49) (by decide) (tt := u + 1) (by omega) (rs := [805, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_136 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 50) ⟨.tensorCopy 136, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 136, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 136).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 136).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 50) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 889) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 843) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 50) (by decide) (tt := u + 1) (by omega) (rs := [843, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_137 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 51) ⟨.tensorCopy 137, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 137, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 137).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 137).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 51) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 890) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 845) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 51) (by decide) (tt := u + 1) (by omega) (rs := [845, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_138 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 52) ⟨.tensorCopy 138, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 138, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 138).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 138).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 52) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 891) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 847) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 52) (by decide) (tt := u + 1) (by omega) (rs := [847, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_139 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 53) ⟨.tensorCopy 139, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 139, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 139).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 139).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 53) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 892) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 849) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 53) (by decide) (tt := u + 1) (by omega) (rs := [849, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_140 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 54) ⟨.tensorCopy 140, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 140, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 140).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 140).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 54) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 893) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 851) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 54) (by decide) (tt := u + 1) (by omega) (rs := [851, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_141 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 55) ⟨.tensorCopy 141, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 141, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 141).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 141).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 55) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 894) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 853) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 55) (by decide) (tt := u + 1) (by omega) (rs := [853, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_142 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 56) ⟨.tensorCopy 142, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 142, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 142).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 142).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 56) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 895) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 855) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 56) (by decide) (tt := u + 1) (by omega) (rs := [855, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_143 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 57) ⟨.tensorCopy 143, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 143, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 143).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 143).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 57) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 896) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 857) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 57) (by decide) (tt := u + 1) (by omega) (rs := [857, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_144 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 58) ⟨.tensorCopy 144, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 144, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 144).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 144).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 58) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 897) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 859) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 58) (by decide) (tt := u + 1) (by omega) (rs := [859, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_145 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 59) ⟨.tensorCopy 145, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 145, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 145).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 145).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 59) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 898) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 861) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 59) (by decide) (tt := u + 1) (by omega) (rs := [861, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_146 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 60) ⟨.tensorCopy 146, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 146, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 146).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 146).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 60) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 899) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 863) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 60) (by decide) (tt := u + 1) (by omega) (rs := [863, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_147 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 61) ⟨.tensorCopy 147, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 147, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 147).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 147).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 61) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 900) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 865) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 61) (by decide) (tt := u + 1) (by omega) (rs := [865, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_148 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 62) ⟨.tensorCopy 148, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 148, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 148).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 148).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 62) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 901) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 867) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 62) (by decide) (tt := u + 1) (by omega) (rs := [867, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_149 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 63) ⟨.tensorCopy 149, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 149, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 149).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 149).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 63) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 902) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 869) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 63) (by decide) (tt := u + 1) (by omega) (rs := [869, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_150 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 64) ⟨.tensorCopy 150, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 150, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 150).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 150).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 64) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 903) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 871) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 64) (by decide) (tt := u + 1) (by omega) (rs := [871, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_151 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 65) ⟨.tensorCopy 151, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 151, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 151).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 151).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 65) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 904) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2879) (by lit_mem) (i := 5) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1
  exact ev_tile hpre hg (i := 65) (by decide) (tt := u + 1) (by omega) (rs := [805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 .nil))

theorem ev_load_152 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 66) ⟨.tensorCopy 152, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 152, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 152).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 152).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 66) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 905) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2880) (by lit_mem) (i := 6) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 66) (by decide) (tt := u + 1) (by omega) (rs := [805, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_153 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 67) ⟨.tensorCopy 153, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 153, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 153).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 153).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 67) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 906) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2880) (by lit_mem) (i := 6) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 843) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 67) (by decide) (tt := u + 1) (by omega) (rs := [843, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_154 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 68) ⟨.tensorCopy 154, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 154, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 154).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 154).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 68) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 907) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2881) (by lit_mem) (i := 7) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 68) (by decide) (tt := u + 1) (by omega) (rs := [805, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_155 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 69) ⟨.tensorCopy 155, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 155, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 155).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 155).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 1 u 69) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 908) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2881) (by lit_mem) (i := 7) rfl
  have rb := reg_w hat (r := 804) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2872) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 843) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 805) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 841) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 69) (by decide) (tt := u + 1) (by omega) (rs := [843, 805, 841]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

set_option maxRecDepth 8000 in
/-- **Every load position of copy 1 is good for the event fired at it.** -/
theorem good_loadB (hpre : Pre P L mem0) (hg : g < L.threads) (u : Nat) (i : Fin 70)
    (h : RefAt P g (.load 1 u i) ⟨(Pos.load 1 u i).site, w, p, x⟩)
    (hat : (code L g).AtD ⟨(Pos.load 1 u i).site, w, p, x⟩ t)
    (hc : kernel.code[(Pos.load 1 u i).site.pc]? = some ins)
    (hf : Fires (Pos.load 1 u i).site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g (.load 1 u i) w p x e := by
  fin_cases i
  · exact good_issue hpre (by decide) (ev_load_86 hpre hg h hat hc hf)
      (next_tensorCopy_86 w p x e) (st_load_86 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_87 hpre hg h hat hc hf)
      (next_tensorCopy_87 w p x e) (st_load_87 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_88 hpre hg h hat hc hf)
      (next_tensorCopy_88 w p x e) (st_load_88 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_89 hpre hg h hat hc hf)
      (next_tensorCopy_89 w p x e) (st_load_89 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_90 hpre hg h hat hc hf)
      (next_tensorCopy_90 w p x e) (st_load_90 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_91 hpre hg h hat hc hf)
      (next_tensorCopy_91 w p x e) (st_load_91 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_92 hpre hg h hat hc hf)
      (next_tensorCopy_92 w p x e) (st_load_92 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_93 hpre hg h hat hc hf)
      (next_tensorCopy_93 w p x e) (st_load_93 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_94 hpre hg h hat hc hf)
      (next_tensorCopy_94 w p x e) (st_load_94 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_95 hpre hg h hat hc hf)
      (next_tensorCopy_95 w p x e) (st_load_95 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_96 hpre hg h hat hc hf)
      (next_tensorCopy_96 w p x e) (st_load_96 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_97 hpre hg h hat hc hf)
      (next_tensorCopy_97 w p x e) (st_load_97 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_98 hpre hg h hat hc hf)
      (next_tensorCopy_98 w p x e) (st_load_98 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_99 hpre hg h hat hc hf)
      (next_tensorCopy_99 w p x e) (st_load_99 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_100 hpre hg h hat hc hf)
      (next_tensorCopy_100 w p x e) (st_load_100 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_101 hpre hg h hat hc hf)
      (next_tensorCopy_101 w p x e) (st_load_101 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_102 hpre hg h hat hc hf)
      (next_tensorCopy_102 w p x e) (st_load_102 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_103 hpre hg h hat hc hf)
      (next_tensorCopy_103 w p x e) (st_load_103 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_104 hpre hg h hat hc hf)
      (next_tensorCopy_104 w p x e) (st_load_104 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_105 hpre hg h hat hc hf)
      (next_tensorCopy_105 w p x e) (st_load_105 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_106 hpre hg h hat hc hf)
      (next_tensorCopy_106 w p x e) (st_load_106 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_107 hpre hg h hat hc hf)
      (next_tensorCopy_107 w p x e) (st_load_107 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_108 hpre hg h hat hc hf)
      (next_tensorCopy_108 w p x e) (st_load_108 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_109 hpre hg h hat hc hf)
      (next_tensorCopy_109 w p x e) (st_load_109 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_110 hpre hg h hat hc hf)
      (next_tensorCopy_110 w p x e) (st_load_110 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_111 hpre hg h hat hc hf)
      (next_tensorCopy_111 w p x e) (st_load_111 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_112 hpre hg h hat hc hf)
      (next_tensorCopy_112 w p x e) (st_load_112 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_113 hpre hg h hat hc hf)
      (next_tensorCopy_113 w p x e) (st_load_113 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_114 hpre hg h hat hc hf)
      (next_tensorCopy_114 w p x e) (st_load_114 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_115 hpre hg h hat hc hf)
      (next_tensorCopy_115 w p x e) (st_load_115 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_116 hpre hg h hat hc hf)
      (next_tensorCopy_116 w p x e) (st_load_116 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_117 hpre hg h hat hc hf)
      (next_tensorCopy_117 w p x e) (st_load_117 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_118 hpre hg h hat hc hf)
      (next_tensorCopy_118 w p x e) (st_load_118 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_119 hpre hg h hat hc hf)
      (next_tensorCopy_119 w p x e) (st_load_119 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_120 hpre hg h hat hc hf)
      (next_tensorCopy_120 w p x e) (st_load_120 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_121 hpre hg h hat hc hf)
      (next_tensorCopy_121 w p x e) (st_load_121 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_122 hpre hg h hat hc hf)
      (next_tensorCopy_122 w p x e) (st_load_122 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_123 hpre hg h hat hc hf)
      (next_tensorCopy_123 w p x e) (st_load_123 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_124 hpre hg h hat hc hf)
      (next_tensorCopy_124 w p x e) (st_load_124 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_125 hpre hg h hat hc hf)
      (next_tensorCopy_125 w p x e) (st_load_125 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_126 hpre hg h hat hc hf)
      (next_tensorCopy_126 w p x e) (st_load_126 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_127 hpre hg h hat hc hf)
      (next_tensorCopy_127 w p x e) (st_load_127 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_128 hpre hg h hat hc hf)
      (next_tensorCopy_128 w p x e) (st_load_128 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_129 hpre hg h hat hc hf)
      (next_tensorCopy_129 w p x e) (st_load_129 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_130 hpre hg h hat hc hf)
      (next_tensorCopy_130 w p x e) (st_load_130 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_131 hpre hg h hat hc hf)
      (next_tensorCopy_131 w p x e) (st_load_131 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_132 hpre hg h hat hc hf)
      (next_tensorCopy_132 w p x e) (st_load_132 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_133 hpre hg h hat hc hf)
      (next_tensorCopy_133 w p x e) (st_load_133 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_134 hpre hg h hat hc hf)
      (next_tensorCopy_134 w p x e) (st_load_134 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_135 hpre hg h hat hc hf)
      (next_tensorCopy_135 w p x e) (st_load_135 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_136 hpre hg h hat hc hf)
      (next_tensorCopy_136 w p x e) (st_load_136 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_137 hpre hg h hat hc hf)
      (next_tensorCopy_137 w p x e) (st_load_137 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_138 hpre hg h hat hc hf)
      (next_tensorCopy_138 w p x e) (st_load_138 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_139 hpre hg h hat hc hf)
      (next_tensorCopy_139 w p x e) (st_load_139 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_140 hpre hg h hat hc hf)
      (next_tensorCopy_140 w p x e) (st_load_140 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_141 hpre hg h hat hc hf)
      (next_tensorCopy_141 w p x e) (st_load_141 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_142 hpre hg h hat hc hf)
      (next_tensorCopy_142 w p x e) (st_load_142 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_143 hpre hg h hat hc hf)
      (next_tensorCopy_143 w p x e) (st_load_143 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_144 hpre hg h hat hc hf)
      (next_tensorCopy_144 w p x e) (st_load_144 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_145 hpre hg h hat hc hf)
      (next_tensorCopy_145 w p x e) (st_load_145 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_146 hpre hg h hat hc hf)
      (next_tensorCopy_146 w p x e) (st_load_146 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_147 hpre hg h hat hc hf)
      (next_tensorCopy_147 w p x e) (st_load_147 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_148 hpre hg h hat hc hf)
      (next_tensorCopy_148 w p x e) (st_load_148 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_149 hpre hg h hat hc hf)
      (next_tensorCopy_149 w p x e) (st_load_149 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_150 hpre hg h hat hc hf)
      (next_tensorCopy_150 w p x e) (st_load_150 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_151 hpre hg h hat hc hf)
      (next_tensorCopy_151 w p x e) (st_load_151 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_152 hpre hg h hat hc hf)
      (next_tensorCopy_152 w p x e) (st_load_152 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_153 hpre hg h hat hc hf)
      (next_tensorCopy_153 w p x e) (st_load_153 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_154 hpre hg h hat hc hf)
      (next_tensorCopy_154 w p x e) (st_load_154 hpre hg h)
  · have hev := ev_load_155 hpre hg h hat hc hf
    exact good_plain hev (next_tensorCopy_155 w p x e) (st_last1 hpre h)
      (ledEv_issue hpre hev)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end
end

end

section

/-! # Producer trace and protocol guarantees -/

section

public section

/-! # The tensor loads of copy 2 of the tile body: events and steps

For each of the 70 load sites of the copy, `ev_load_<site>` reads the operand registers of the
`cp.async.bulk.tensor` instruction off the concrete state (`reg_w`, `reg_g`: the registers are
live at the site and have the kinds the instruction needs), rewrites them with the closed forms
of the invariant and concludes the event in closed form by `ev_tile` (`Shapes.lean`).
`good_loadC` is the case analysis over the 70 positions: the event, the machine's
successor (`next_tensorCopy_<site>`), the step lemma of the site and the ledger. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

theorem ev_load_156 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 0) ⟨.tensorCopy 156, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 156, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 156).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 156).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 0) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 932) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 0) (by decide) (tt := u) (by omega) (rs := [934, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_157 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 1) ⟨.tensorCopy 157, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 157, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 157).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 157).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 1) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 936) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 937) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 1) (by decide) (tt := u) (by omega) (rs := [937, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_158 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 2) ⟨.tensorCopy 158, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 158, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 158).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 158).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 2) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 939) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 940) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 2) (by decide) (tt := u) (by omega) (rs := [940, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_159 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 3) ⟨.tensorCopy 159, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 159, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 159).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 159).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 3) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 941) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 942) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 3) (by decide) (tt := u) (by omega) (rs := [942, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_160 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 4) ⟨.tensorCopy 160, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 160, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 160).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 160).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 4) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 943) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 944) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 4) (by decide) (tt := u) (by omega) (rs := [944, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_161 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 5) ⟨.tensorCopy 161, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 161, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 161).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 161).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 5) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 945) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 946) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 5) (by decide) (tt := u) (by omega) (rs := [946, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_162 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 6) ⟨.tensorCopy 162, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 162, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 162).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 162).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 6) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 947) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 948) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 6) (by decide) (tt := u) (by omega) (rs := [948, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_163 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 7) ⟨.tensorCopy 163, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 163, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 163).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 163).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 7) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 949) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 950) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 7) (by decide) (tt := u) (by omega) (rs := [950, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_164 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 8) ⟨.tensorCopy 164, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 164, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 164).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 164).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 8) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 951) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 952) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 8) (by decide) (tt := u) (by omega) (rs := [952, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_165 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 9) ⟨.tensorCopy 165, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 165, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 165).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 165).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 9) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 953) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 954) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 9) (by decide) (tt := u) (by omega) (rs := [954, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_166 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 10) ⟨.tensorCopy 166, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 166, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 166).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 166).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 10) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 955) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 956) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 10) (by decide) (tt := u) (by omega) (rs := [956, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_167 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 11) ⟨.tensorCopy 167, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 167, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 167).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 167).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 11) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 957) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 958) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 11) (by decide) (tt := u) (by omega) (rs := [958, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_168 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 12) ⟨.tensorCopy 168, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 168, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 168).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 168).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 12) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 959) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 960) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 12) (by decide) (tt := u) (by omega) (rs := [960, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_169 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 13) ⟨.tensorCopy 169, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 169, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 169).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 169).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 13) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 961) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 962) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 13) (by decide) (tt := u) (by omega) (rs := [962, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_170 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 14) ⟨.tensorCopy 170, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 170, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 170).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 170).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 14) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 963) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 964) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 14) (by decide) (tt := u) (by omega) (rs := [964, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_171 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 15) ⟨.tensorCopy 171, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 171, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 171).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 171).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 15) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 965) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2873) (by lit_mem) (i := 0) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 966) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 935) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 938) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 15) (by decide) (tt := u) (by omega) (rs := [966, 935, 938]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_172 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 16) ⟨.tensorCopy 172, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 172, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 172).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 172).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 16) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 967) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2875) (by lit_mem) (i := 1) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 968) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0
  exact ev_tile hpre hg (i := 16) (by decide) (tt := u) (by omega) (rs := [968]) hf
    rm rd rb rp (.cons r0 .nil)

theorem ev_load_173 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 17) ⟨.tensorCopy 173, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 173, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 173).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 173).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 17) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 969) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 17) (by decide) (tt := u) (by omega) (rs := [934, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_174 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 18) ⟨.tensorCopy 174, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 174, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 174).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 174).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 18) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 971) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 972) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 18) (by decide) (tt := u) (by omega) (rs := [972, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_175 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 19) ⟨.tensorCopy 175, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 175, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 175).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 175).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 19) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 973) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 974) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 19) (by decide) (tt := u) (by omega) (rs := [974, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_176 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 20) ⟨.tensorCopy 176, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 176, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 176).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 176).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 20) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 975) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 976) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 20) (by decide) (tt := u) (by omega) (rs := [976, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_177 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 21) ⟨.tensorCopy 177, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 177, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 177).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 177).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 21) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 977) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 978) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 21) (by decide) (tt := u) (by omega) (rs := [978, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_178 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 22) ⟨.tensorCopy 178, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 178, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 178).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 178).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 22) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 979) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 980) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 22) (by decide) (tt := u) (by omega) (rs := [980, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_179 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 23) ⟨.tensorCopy 179, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 179, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 179).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 179).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 23) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 981) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 982) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 23) (by decide) (tt := u) (by omega) (rs := [982, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_180 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 24) ⟨.tensorCopy 180, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 180, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 180).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 180).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 24) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 983) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 984) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 24) (by decide) (tt := u) (by omega) (rs := [984, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_181 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 25) ⟨.tensorCopy 181, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 181, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 181).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 181).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 25) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 985) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 986) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 25) (by decide) (tt := u) (by omega) (rs := [986, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_182 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 26) ⟨.tensorCopy 182, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 182, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 182).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 182).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 26) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 987) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 988) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 26) (by decide) (tt := u) (by omega) (rs := [988, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_183 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 27) ⟨.tensorCopy 183, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 183, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 183).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 183).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 27) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 989) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 990) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 27) (by decide) (tt := u) (by omega) (rs := [990, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_184 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 28) ⟨.tensorCopy 184, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 184, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 184).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 184).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 28) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 991) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 992) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 28) (by decide) (tt := u) (by omega) (rs := [992, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_185 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 29) ⟨.tensorCopy 185, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 185, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 185).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 185).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 29) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 993) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 994) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 29) (by decide) (tt := u) (by omega) (rs := [994, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_186 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 30) ⟨.tensorCopy 186, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 186, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 186).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 186).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 30) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 995) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 996) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 30) (by decide) (tt := u) (by omega) (rs := [996, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_187 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 31) ⟨.tensorCopy 187, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 187, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 187).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 187).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 31) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 997) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 998) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 31) (by decide) (tt := u) (by omega) (rs := [998, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_188 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 32) ⟨.tensorCopy 188, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 188, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 188).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 188).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 32) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 999) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2876) (by lit_mem) (i := 2) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 1000) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 32) (by decide) (tt := u) (by omega) (rs := [1000, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_189 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 33) ⟨.tensorCopy 189, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 189, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 189).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 189).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 33) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1001) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 33) (by decide) (tt := u) (by omega) (rs := [934, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_190 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 34) ⟨.tensorCopy 190, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 190, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 190).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 190).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 34) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1002) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 972) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 34) (by decide) (tt := u) (by omega) (rs := [972, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_191 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 35) ⟨.tensorCopy 191, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 191, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 191).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 191).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 35) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1003) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 974) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 35) (by decide) (tt := u) (by omega) (rs := [974, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_192 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 36) ⟨.tensorCopy 192, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 192, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 192).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 192).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 36) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1004) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 976) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 36) (by decide) (tt := u) (by omega) (rs := [976, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_193 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 37) ⟨.tensorCopy 193, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 193, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 193).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 193).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 37) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1005) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 978) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 37) (by decide) (tt := u) (by omega) (rs := [978, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_194 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 38) ⟨.tensorCopy 194, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 194, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 194).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 194).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 38) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1006) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 980) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 38) (by decide) (tt := u) (by omega) (rs := [980, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_195 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 39) ⟨.tensorCopy 195, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 195, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 195).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 195).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 39) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1007) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 982) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 39) (by decide) (tt := u) (by omega) (rs := [982, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_196 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 40) ⟨.tensorCopy 196, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 196, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 196).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 196).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 40) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1008) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 984) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 40) (by decide) (tt := u) (by omega) (rs := [984, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_197 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 41) ⟨.tensorCopy 197, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 197, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 197).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 197).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 41) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1009) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 986) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 41) (by decide) (tt := u) (by omega) (rs := [986, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_198 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 42) ⟨.tensorCopy 198, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 198, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 198).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 198).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 42) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1010) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 988) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 42) (by decide) (tt := u) (by omega) (rs := [988, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_199 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 43) ⟨.tensorCopy 199, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 199, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 199).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 199).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 43) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1011) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 990) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 43) (by decide) (tt := u) (by omega) (rs := [990, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_200 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 44) ⟨.tensorCopy 200, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 200, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 200).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 200).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 44) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1012) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 992) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 44) (by decide) (tt := u) (by omega) (rs := [992, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_201 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 45) ⟨.tensorCopy 201, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 201, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 201).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 201).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 45) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1013) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 994) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 45) (by decide) (tt := u) (by omega) (rs := [994, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_202 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 46) ⟨.tensorCopy 202, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 202, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 202).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 202).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 46) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1014) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 996) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 46) (by decide) (tt := u) (by omega) (rs := [996, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_203 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 47) ⟨.tensorCopy 203, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 203, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 203).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 203).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 47) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1015) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 998) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 47) (by decide) (tt := u) (by omega) (rs := [998, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_204 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 48) ⟨.tensorCopy 204, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 204, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 204).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 204).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 48) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1016) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2877) (by lit_mem) (i := 3) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 1000) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 48) (by decide) (tt := u) (by omega) (rs := [1000, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_205 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 49) ⟨.tensorCopy 205, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 205, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 205).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 205).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 49) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1017) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 49) (by decide) (tt := u) (by omega) (rs := [934, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_206 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 50) ⟨.tensorCopy 206, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 206, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 206).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 206).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 50) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1018) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 972) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 50) (by decide) (tt := u) (by omega) (rs := [972, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_207 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 51) ⟨.tensorCopy 207, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 207, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 207).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 207).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 51) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1019) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 974) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 51) (by decide) (tt := u) (by omega) (rs := [974, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_208 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 52) ⟨.tensorCopy 208, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 208, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 208).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 208).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 52) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1020) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 976) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 52) (by decide) (tt := u) (by omega) (rs := [976, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_209 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 53) ⟨.tensorCopy 209, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 209, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 209).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 209).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 53) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1021) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 978) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 53) (by decide) (tt := u) (by omega) (rs := [978, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_210 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 54) ⟨.tensorCopy 210, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 210, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 210).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 210).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 54) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1022) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 980) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 54) (by decide) (tt := u) (by omega) (rs := [980, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_211 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 55) ⟨.tensorCopy 211, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 211, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 211).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 211).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 55) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1023) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 982) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 55) (by decide) (tt := u) (by omega) (rs := [982, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_212 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 56) ⟨.tensorCopy 212, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 212, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 212).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 212).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 56) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1024) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 984) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 56) (by decide) (tt := u) (by omega) (rs := [984, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_213 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 57) ⟨.tensorCopy 213, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 213, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 213).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 213).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 57) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1025) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 986) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 57) (by decide) (tt := u) (by omega) (rs := [986, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_214 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 58) ⟨.tensorCopy 214, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 214, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 214).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 214).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 58) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1026) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 988) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 58) (by decide) (tt := u) (by omega) (rs := [988, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_215 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 59) ⟨.tensorCopy 215, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 215, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 215).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 215).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 59) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1027) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 990) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 59) (by decide) (tt := u) (by omega) (rs := [990, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_216 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 60) ⟨.tensorCopy 216, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 216, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 216).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 216).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 60) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1028) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 992) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 60) (by decide) (tt := u) (by omega) (rs := [992, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_217 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 61) ⟨.tensorCopy 217, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 217, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 217).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 217).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 61) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1029) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 994) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 61) (by decide) (tt := u) (by omega) (rs := [994, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_218 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 62) ⟨.tensorCopy 218, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 218, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 218).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 218).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 62) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1030) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 996) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 62) (by decide) (tt := u) (by omega) (rs := [996, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_219 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 63) ⟨.tensorCopy 219, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 219, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 219).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 219).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 63) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1031) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 998) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 63) (by decide) (tt := u) (by omega) (rs := [998, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_220 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 64) ⟨.tensorCopy 220, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 220, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 220).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 220).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 64) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1032) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2878) (by lit_mem) (i := 4) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 1000) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 64) (by decide) (tt := u) (by omega) (rs := [1000, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_221 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 65) ⟨.tensorCopy 221, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 221, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 221).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 221).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 65) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1033) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2879) (by lit_mem) (i := 5) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1
  exact ev_tile hpre hg (i := 65) (by decide) (tt := u) (by omega) (rs := [934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 .nil))

theorem ev_load_222 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 66) ⟨.tensorCopy 222, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 222, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 222).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 222).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 66) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1034) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2880) (by lit_mem) (i := 6) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 66) (by decide) (tt := u) (by omega) (rs := [934, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_223 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 67) ⟨.tensorCopy 223, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 223, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 223).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 223).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 67) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1035) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2880) (by lit_mem) (i := 6) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 972) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 67) (by decide) (tt := u) (by omega) (rs := [972, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_224 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 68) ⟨.tensorCopy 224, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 224, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 224).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 224).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 68) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1036) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2881) (by lit_mem) (i := 7) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 68) (by decide) (tt := u) (by omega) (rs := [934, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

theorem ev_load_225 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 69) ⟨.tensorCopy 225, w, p, x⟩)
    (hat : (code L g).AtD ⟨.tensorCopy 225, w, p, x⟩ t)
    (hc : kernel.code[(Site.tensorCopy 225).pc]? = some ins)
    (hf : Fires (Site.tensorCopy 225).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Ev P L g (.load 2 u 69) e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  obtain ⟨-, h⟩ := h
  load_facts
  have rd := reg_w hat (r := 1037) (by lit_mem) (n := 32) rfl
  have rm := reg_g hat (r := 2881) (by lit_mem) (i := 7) rfl
  have rb := reg_w hat (r := 933) (by lit_mem) (n := 32) rfl
  have rp := reg_w hat (r := 2874) (by lit_mem) (n := 64) rfl
  have r0 := reg_w hat (r := 972) (by lit_mem) (n := 32) rfl
  have r1 := reg_w hat (r := 934) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 970) (by lit_mem) (n := 32) rfl
  simp only [h] at rd rb r0 r1 r2
  exact ev_tile hpre hg (i := 69) (by decide) (tt := u) (by omega) (rs := [972, 934, 970]) hf
    rm rd rb rp (.cons r0 (.cons r1 (.cons r2 .nil)))

set_option maxRecDepth 8000 in
/-- **Every load position of copy 2 is good for the event fired at it.** -/
theorem good_loadC (hpre : Pre P L mem0) (hg : g < L.threads) (u : Nat) (i : Fin 70)
    (h : RefAt P g (.load 2 u i) ⟨(Pos.load 2 u i).site, w, p, x⟩)
    (hat : (code L g).AtD ⟨(Pos.load 2 u i).site, w, p, x⟩ t)
    (hc : kernel.code[(Pos.load 2 u i).site.pc]? = some ins)
    (hf : Fires (Pos.load 2 u i).site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g (.load 2 u i) w p x e := by
  fin_cases i
  · exact good_issue hpre (by decide) (ev_load_156 hpre hg h hat hc hf)
      (next_tensorCopy_156 w p x e) (st_load_156 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_157 hpre hg h hat hc hf)
      (next_tensorCopy_157 w p x e) (st_load_157 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_158 hpre hg h hat hc hf)
      (next_tensorCopy_158 w p x e) (st_load_158 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_159 hpre hg h hat hc hf)
      (next_tensorCopy_159 w p x e) (st_load_159 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_160 hpre hg h hat hc hf)
      (next_tensorCopy_160 w p x e) (st_load_160 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_161 hpre hg h hat hc hf)
      (next_tensorCopy_161 w p x e) (st_load_161 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_162 hpre hg h hat hc hf)
      (next_tensorCopy_162 w p x e) (st_load_162 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_163 hpre hg h hat hc hf)
      (next_tensorCopy_163 w p x e) (st_load_163 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_164 hpre hg h hat hc hf)
      (next_tensorCopy_164 w p x e) (st_load_164 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_165 hpre hg h hat hc hf)
      (next_tensorCopy_165 w p x e) (st_load_165 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_166 hpre hg h hat hc hf)
      (next_tensorCopy_166 w p x e) (st_load_166 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_167 hpre hg h hat hc hf)
      (next_tensorCopy_167 w p x e) (st_load_167 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_168 hpre hg h hat hc hf)
      (next_tensorCopy_168 w p x e) (st_load_168 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_169 hpre hg h hat hc hf)
      (next_tensorCopy_169 w p x e) (st_load_169 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_170 hpre hg h hat hc hf)
      (next_tensorCopy_170 w p x e) (st_load_170 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_171 hpre hg h hat hc hf)
      (next_tensorCopy_171 w p x e) (st_load_171 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_172 hpre hg h hat hc hf)
      (next_tensorCopy_172 w p x e) (st_load_172 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_173 hpre hg h hat hc hf)
      (next_tensorCopy_173 w p x e) (st_load_173 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_174 hpre hg h hat hc hf)
      (next_tensorCopy_174 w p x e) (st_load_174 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_175 hpre hg h hat hc hf)
      (next_tensorCopy_175 w p x e) (st_load_175 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_176 hpre hg h hat hc hf)
      (next_tensorCopy_176 w p x e) (st_load_176 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_177 hpre hg h hat hc hf)
      (next_tensorCopy_177 w p x e) (st_load_177 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_178 hpre hg h hat hc hf)
      (next_tensorCopy_178 w p x e) (st_load_178 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_179 hpre hg h hat hc hf)
      (next_tensorCopy_179 w p x e) (st_load_179 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_180 hpre hg h hat hc hf)
      (next_tensorCopy_180 w p x e) (st_load_180 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_181 hpre hg h hat hc hf)
      (next_tensorCopy_181 w p x e) (st_load_181 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_182 hpre hg h hat hc hf)
      (next_tensorCopy_182 w p x e) (st_load_182 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_183 hpre hg h hat hc hf)
      (next_tensorCopy_183 w p x e) (st_load_183 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_184 hpre hg h hat hc hf)
      (next_tensorCopy_184 w p x e) (st_load_184 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_185 hpre hg h hat hc hf)
      (next_tensorCopy_185 w p x e) (st_load_185 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_186 hpre hg h hat hc hf)
      (next_tensorCopy_186 w p x e) (st_load_186 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_187 hpre hg h hat hc hf)
      (next_tensorCopy_187 w p x e) (st_load_187 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_188 hpre hg h hat hc hf)
      (next_tensorCopy_188 w p x e) (st_load_188 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_189 hpre hg h hat hc hf)
      (next_tensorCopy_189 w p x e) (st_load_189 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_190 hpre hg h hat hc hf)
      (next_tensorCopy_190 w p x e) (st_load_190 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_191 hpre hg h hat hc hf)
      (next_tensorCopy_191 w p x e) (st_load_191 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_192 hpre hg h hat hc hf)
      (next_tensorCopy_192 w p x e) (st_load_192 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_193 hpre hg h hat hc hf)
      (next_tensorCopy_193 w p x e) (st_load_193 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_194 hpre hg h hat hc hf)
      (next_tensorCopy_194 w p x e) (st_load_194 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_195 hpre hg h hat hc hf)
      (next_tensorCopy_195 w p x e) (st_load_195 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_196 hpre hg h hat hc hf)
      (next_tensorCopy_196 w p x e) (st_load_196 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_197 hpre hg h hat hc hf)
      (next_tensorCopy_197 w p x e) (st_load_197 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_198 hpre hg h hat hc hf)
      (next_tensorCopy_198 w p x e) (st_load_198 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_199 hpre hg h hat hc hf)
      (next_tensorCopy_199 w p x e) (st_load_199 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_200 hpre hg h hat hc hf)
      (next_tensorCopy_200 w p x e) (st_load_200 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_201 hpre hg h hat hc hf)
      (next_tensorCopy_201 w p x e) (st_load_201 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_202 hpre hg h hat hc hf)
      (next_tensorCopy_202 w p x e) (st_load_202 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_203 hpre hg h hat hc hf)
      (next_tensorCopy_203 w p x e) (st_load_203 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_204 hpre hg h hat hc hf)
      (next_tensorCopy_204 w p x e) (st_load_204 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_205 hpre hg h hat hc hf)
      (next_tensorCopy_205 w p x e) (st_load_205 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_206 hpre hg h hat hc hf)
      (next_tensorCopy_206 w p x e) (st_load_206 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_207 hpre hg h hat hc hf)
      (next_tensorCopy_207 w p x e) (st_load_207 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_208 hpre hg h hat hc hf)
      (next_tensorCopy_208 w p x e) (st_load_208 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_209 hpre hg h hat hc hf)
      (next_tensorCopy_209 w p x e) (st_load_209 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_210 hpre hg h hat hc hf)
      (next_tensorCopy_210 w p x e) (st_load_210 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_211 hpre hg h hat hc hf)
      (next_tensorCopy_211 w p x e) (st_load_211 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_212 hpre hg h hat hc hf)
      (next_tensorCopy_212 w p x e) (st_load_212 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_213 hpre hg h hat hc hf)
      (next_tensorCopy_213 w p x e) (st_load_213 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_214 hpre hg h hat hc hf)
      (next_tensorCopy_214 w p x e) (st_load_214 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_215 hpre hg h hat hc hf)
      (next_tensorCopy_215 w p x e) (st_load_215 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_216 hpre hg h hat hc hf)
      (next_tensorCopy_216 w p x e) (st_load_216 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_217 hpre hg h hat hc hf)
      (next_tensorCopy_217 w p x e) (st_load_217 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_218 hpre hg h hat hc hf)
      (next_tensorCopy_218 w p x e) (st_load_218 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_219 hpre hg h hat hc hf)
      (next_tensorCopy_219 w p x e) (st_load_219 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_220 hpre hg h hat hc hf)
      (next_tensorCopy_220 w p x e) (st_load_220 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_221 hpre hg h hat hc hf)
      (next_tensorCopy_221 w p x e) (st_load_221 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_222 hpre hg h hat hc hf)
      (next_tensorCopy_222 w p x e) (st_load_222 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_223 hpre hg h hat hc hf)
      (next_tensorCopy_223 w p x e) (st_load_223 hpre hg h)
  · exact good_issue hpre (by decide) (ev_load_224 hpre hg h hat hc hf)
      (next_tensorCopy_224 w p x e) (st_load_224 hpre hg h)
  · have hev := ev_load_225 hpre hg h hat hc hf
    exact good_plain hev (next_tensorCopy_225 w p x e) (st_last2 hpre h)
      (ledEv_issue hpre hev)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end
end

section

public section

/-! # The reference invariant of the Producer phase along a thread of the load warp

`producer_inv`: in a consistent execution, let a thread of the load warp be at the phase's entry
before its event `k0` (the state at `bar_5` with the entry facts and the entry ledger:
`Entry`, `ledEntry` of `Interface.lean`). Then before each of its later events the state of its
machine satisfies the invariant of the phase (`Inv`: a position, its register facts, its
ledger), or the thread has left the phase through its exit (`Out` held at an earlier position:
the state at `bar_7` with the exit facts and the exit ledger).

`producer_good`: at a state of the invariant, the event the thread fires is the closed-form
event of the position (`Ev`), the machine has a successor state for it, and that state is a
successor of the position. So in this phase the machine never stops following a thread
(`producer_followed`) and never declares it dead: no control transition of the phase is dead,
and no breakpoint site is reached (the successor of a position is a position or the exit, and no
position is at a breakpoint).

Hypotheses, stated exactly: `hpre : Pre P L mem0` (the launch facts and ranges; with it the
generated machine is sound, `Thread.sound`, which gives the concrete state and the firing fact
of each event; tracking is not assumed); consistency `hX`; `hg : g < L.threads`;
`hw : warp g = 4` (the thread is in the load warp). No hypothesis about returned values is
needed in this phase: it has no election and no shuffle, and the flags of the lane-0 check come
from the entry.

The proof is one step per position (`good_at`: the case analysis over the positions; the 210
load positions are in the generated files `LoadsA.lean`, `LoadsB.lean`, `LoadsC.lean`) and the
induction along the trace (`phase_from`, the variant of `phase_inv` of `Ref/Lib.lean` that
starts at a given trace position). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ### The induction of a phase that starts at a given trace position -/

/-- **A phase invariant from a trace position on.** If the invariant `I` holds for the state
before event `k0`, and every step from a state with `I` leads to a state with `I` or to the
exit condition `E`, then before every later event `I` holds or `E` held at an earlier
position. -/
theorem phase_from {K : Kernel} {A : List Assumption} {C : (g : Nat) → PCC.Code K A L g}
    (hC : ∀ g < L.threads, (C g).Sound) (hX : Consistent L K A mem0 X)
    (I E : Nat → (C g).D → Prop) {k0 : Nat} {s0 : (C g).D}
    (h0 : Frame.stateAt C X g k0 = some (some s0)) (hI0 : I k0 s0)
    (hs : ∀ (k : Nat) (e : Event) (s s' : (C g).D) (t : TState) (ins : Instr)
      (o : Option TState), X.get (g, k) = some e → Frame.stateAt C X g k = some (some s) →
      I k s → (C g).AtD s t → K.code[(C g).pc s]? = some ins →
      Fires ((C g).pc s) (eventTmpl A L g t ins.op) e o → (∀ pc f, e ≠ ⟨pc, .ub f⟩) →
      (C g).next s e = some (some s') → I (k + 1) s' ∨ E (k + 1) s') :
    ∀ k s, k0 ≤ k → k < (X.tr g).length → Frame.stateAt C X g k = some (some s) →
      I k s ∨ ∃ j ≤ k, ∃ s1, Frame.stateAt C X g j = some (some s1) ∧ E j s1 := by
  have key := phase_inv (C := C) (X := X) (g := g) hC hX (fun k s => k < k0 ∨ I k s) E
    (by
      rcases Nat.eq_zero_or_pos k0 with rfl | hpos
      · rw [Frame.stateAt_zero] at h0
        obtain rfl := Option.some.inj (Option.some.inj h0)
        exact .inr hI0
      · exact .inl hpos)
    (by
      intro k e s s' t ins o he hσ hI hat hc hf hub hn
      rcases hI with hlt | hI
      · rcases Nat.lt_or_ge (k + 1) k0 with h1 | h1
        · exact .inl (.inl h1)
        · have hk : k + 1 = k0 := by omega
          have hσ' : Frame.stateAt C X g (k + 1) = some (some s') := by
            rw [Frame.stateAt_succ he, hσ]
            exact hn
          rw [hk, h0] at hσ'
          obtain rfl := Option.some.inj (Option.some.inj hσ')
          exact .inl (.inr (hk ▸ hI0))
      · rcases hs k e s s' t ins o he hσ hI hat hc hf hub hn with h | h
        · exact .inl (.inr h)
        · exact .inr h)
  intro k s hk0 hk hσ
  rcases key k s hk hσ with (hlt | hI) | hE
  · omega
  · exact .inl hI
  · exact .inr hE

/-! ### One step from every position -/

/-- **Every position of the phase is good for the event fired at it.** -/
theorem good_at (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warp g = 4) (pos : Pos)
    (h : RefAt P g pos ⟨pos.site, w, p, x⟩) (hat : (code L g).AtD ⟨pos.site, w, p, x⟩ t)
    (hc : kernel.code[pos.site.pc]? = some ins)
    (hf : Fires pos.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g pos w p x e := by
  cases pos with
  | entry => exact good_entry hpre hg hw h hc hf
  | poll c u =>
    fin_cases c
    · exact good_poll0 hpre h hat hc hf
    · exact good_poll1 hpre h hat hc hf
    · exact good_poll2 hpre h hat hc hf
  | arrive c u =>
    fin_cases c
    · exact good_arrive0 hpre hg h hat hc hf
    · exact good_arrive1 hpre hg h hat hc hf
    · exact good_arrive2 hpre hg h hat hc hf
  | load c u i =>
    fin_cases c
    · exact good_loadA hpre hg u i h hat hc hf
    · exact good_loadB hpre hg u i h hat hc hf
    · exact good_loadC hpre hg u i h hat hc hf
  | tail j =>
    fin_cases j
    · exact good_tail0 hpre h hat hc hf
    · exact good_tail1 hpre h hat hc hf
    · exact good_tail2 hpre h hat hc hf

/-- One more event in the ledger of a prefix. -/
theorem ledOf_succ {k : Nat} (he : X.get (g, k) = some e) :
    ledOf L (g / L.block) ((X.tr g).take (k + 1)) =
      ledOf L (g / L.block) ((X.tr g).take k) + ledEv L (g / L.block) e := by
  simp only [ledOf, ledEv, Led.add_def, okPolls, V5.okPolls, arrivals, count_snoc _ he]

/-- The thread machine of every launched thread is sound under the precondition. -/
theorem machineSound (hpre : Pre P L mem0) : ∀ g < L.threads, (code L g).Sound :=
  fun _ hg => Thread.sound hpre hg

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) (hw : warp g = 4)
include hpre hX hg hw

/-- **An event at a state of the invariant**: the position is good for it. -/
theorem producer_good {k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P L X g k s) :
    ∃ pos w p x, s = ⟨pos.site, w, p, x⟩ ∧ RefAt P g pos s ∧
      ledOf L (g / L.block) ((X.tr g).take k) = led P g pos ∧ Good P L g pos w p x e := by
  obtain ⟨pos, hr, hl⟩ := hI
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := Frame.fired_site (machineSound hpre) hX he hσ
  exact ⟨pos, w, p, x, rfl, hr, hl, good_at hpre hg hw pos hr hat hc hf⟩

/-- The step of the induction. -/
theorem inv_step {k : Nat} {s s' : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P L X g k s)
    (hn : Thread.next L g s e = some (some s')) :
    Inv P L X g (k + 1) s' ∨ Out P L X g (k + 1) s' := by
  obtain ⟨pos, w, p, x, rfl, hr, hl, -, d', hd', hsucc⟩ :=
    producer_good hpre hX hg hw he hσ hI
  rw [hd'] at hn
  obtain rfl := Option.some.inj (Option.some.inj hn)
  rcases hsucc with ⟨pos', h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨pos', h1, by rw [ledOf_succ he, hl, h2]⟩
  · exact .inr ⟨h1, by rw [ledOf_succ he, hl, h2]⟩

/-- **The reference invariant of the Producer phase.** From the entry before event `k0`: before
each later event of the thread the state of its machine is at a position of the phase with the
position's register facts and ledger, or the thread has left the phase through its exit. -/
theorem producer_inv {k0 : Nat} {s0 : D}
    (h0 : Frame.stateAt (code L) X g k0 = some (some s0)) (hE : Entry P g s0)
    (hL0 : ledOf L (g / L.block) ((X.tr g).take k0) = ledEntry g)
    {k : Nat} {s : D} (hk0 : k0 ≤ k) (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    Inv P L X g k s ∨ ∃ j ≤ k, ∃ s1, Frame.stateAt (code L) X g j = some (some s1) ∧
      Out P L X g j s1 := by
  have hI0 : Inv P L X g k0 s0 :=
    ⟨.entry, ⟨hE.site, hE.tid, hE.p85, hE.p86, hE.p87, hE.p88, hE.scan, hE.elected⟩, hL0⟩
  refine phase_from (C := code L) (machineSound hpre) hX (Inv P L X g) (Out P L X g) h0 hI0 ?_
    k s hk0 hk hσ
  intro k e s s' t ins o he hσ hI _ _ _ _ hn
  exact inv_step hpre hX hg hw he hσ hI hn

/-- **The machine follows the thread through the Producer phase**: at a state of the invariant
the successor along the thread's event is a state. -/
theorem producer_followed {k : Nat} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P L X g k s) :
    ∃ s', Thread.next L g s e = some (some s') := by
  obtain ⟨pos, w, p, x, rfl, -, -, -, d', hd', -⟩ :=
    producer_good hpre hX hg hw he hσ hI
  exact ⟨d', hd'⟩

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end
end

section

public section

/-! # Exports of the Producer phase: facts about the events of a thread of the load warp

What the layers above read off the reference invariant of the Producer phase (instructions
1403 to 2105, and the `bar.sync 0` at 1402 that enters it). Two levels:

**Position level** (no trace, no machine): from the register facts of a position (`RefAt`), the
ledger of the events before it (`ledOf … = led P g pos`) and the closed form of the event
(`Ev`):

* `poll_shape`, `arrive_shape`, `issue_shape`, `bar_shape`: an event of each kind, in closed
  form over a tile index `tt`, with the counts the contracts of the protocol layer ask for
  (`Proof/Protocol/LoadRing.lean`): the successful polls of the "empty" mbarrier of the stage,
  the arrivals on its "full" mbarrier, the loads completing on it, six `bar.sync 0`;
* `ev_not_ub`, `ev_kinds`: an event of the phase is no undefined behaviour and is a barrier
  arrival, a poll, an mbarrier arrival or a tensor load issue;
* `tileAt`, `leftAt`: the tile index and the number of counted events left, as functions of
  the position (for the progress instance and the termination bound), with `tileAt_le` and
  `left_led` (the events left plus the events counted so far are constant);
* `counts_at`: at every position the load leader has arrived on, and issued 70 loads to, the
  "full" mbarrier of a stage once per earlier tile of the stage.

**Trace level**: `Entered P L X g k0` says that the thread is at the phase's entry before its
event `k0` (the condition the earlier phases prove); `Left P L X g k` that it left the phase at
or before event `k`. `event_at` gives, for an event `k ≥ k0` at a followed state, a position
with its facts, ledger, closed-form event and a successor state, or `Left`. The corollaries
have the shape of the contract fields, for the events of this phase:

| theorem | contract field |
|---|---|
| `full_arrive_producer` | `LoadFacts.full_arrive` |
| `full_issue_producer` | `LoadFacts.full_issue`, `no_tensor_empty`; `StoreFacts.no_tensor`; fill |
| `empty_poll_producer` | `LoadFacts.empty_poll`; progress `poll` |
| `use_ev_producer` | `InitFacts.use_ev`; `SafetyFacts.mbarFrame` |
| `noUb_producer` | `SafetyFacts.loadNoUb` (the control half) |
| `bar_producer` | `BarFacts` (the sixth `bar.sync 0`) |
| `issues_le_producer` | `LifeFacts.full_issues` (the bound up to the phase's exit) |
| `progress_producer` | progress `tile_le`, `bar0`, `arrLoadFull` |
| `left_dec_producer` | progress `left_dec` |

The tensor loads' destination footprint is `tileLoad_writeLoc` (which bytes of the block's
shared window the load at position `i` of tile `tt` writes: `InInput`, and the piece `i` by
`pieceOf`). On the source side: `tileLoad_bounds` (the statement of `SafetyFacts.loadBounds`
for the copy of a tile load: only the loads of `v` and `beta` can select an element outside
their tensor) and `tileLoad_ok` (routing, validity and a non-empty box: the first three parts
of the progress premise `TensorSources`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses loadLeader bar0Before loadBytes InInput)

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### The tile index and the counted events left -/

/-- **The tile index of a position**: 0 at the entry, the tile being worked on inside the tile
loop, the tile count at the tail. -/
@[expose]
def tileAt (P : Params) (g : Nat) : Pos → Nat
  | .entry => 0
  | .poll c u => tile c u
  | .arrive c u => tile c u
  | .load c u _ => tile c u
  | .tail _ => tilesOf P g

/-- **The counted events left** in the phase at a position (every event but a failed poll
counts): 72 per tile from the poll on, and the three polls of the tail; at the entry also its
`bar.sync 0` (for a lane other than the leader nothing else). -/
@[expose]
def leftAt (P : Params) (g : Nat) : Pos → Nat
  | .entry => if tid g = 128 then 72 * tilesOf P g + 4 else 1
  | .poll c u => 72 * (tilesOf P g - tile c u) + 3
  | .arrive c u => 72 * (tilesOf P g - tile c u) + 2
  | .load c u i => 72 * (tilesOf P g - tile c u) + 1 - i.val
  | .tail j => 3 - j.val

/-- The events of a ledger that count: the barrier arrivals, the mbarrier arrivals, the load
issues and the successful polls. -/
@[expose]
def Led.counted (l : Led) : Nat := l.bars + l.arrs + l.issues + l.polls

/-- The counted events of a thread of the load warp from the launch to the phase's exit. -/
@[expose]
def countedExit (P : Params) (g : Nat) : Nat := if tid g = 128 then 72 * tilesOf P g + 27 else 7

variable {pos : Pos} {d : D}

/-- A state at a position other than the entry is a state of the load leader. -/
theorem lead_of (hr : RefAt P g pos d) (hp : pos ≠ .entry) : tid g = 128 := by
  have h := hr.pos
  cases pos with
  | entry => exact absurd rfl hp
  | poll c u => simp only [AtPos, Lead] at h; exact h.1.1
  | arrive c u => simp only [AtPos, Lead] at h; exact h.1.1
  | load c u i => simp only [AtPos, Lead] at h; exact h.1.1
  | tail j => simp only [AtPos] at h; exact h.1

/-- Inside the tile loop the tile index is below the tile count. -/
theorem tile_lt (hr : RefAt P g pos d) :
    (∀ c u, pos = .poll c u → tile c u < tilesOf P g) ∧
    (∀ c u, pos = .arrive c u → tile c u < tilesOf P g) ∧
    (∀ c u i, pos = .load c u i → tile c u < tilesOf P g) := by
  have h := hr.pos
  refine ⟨?_, ?_, ?_⟩
  · rintro c u rfl
    simp only [AtPos] at h
    fin_cases c <;> simp only [finVal, Loop, Rem] at h
    · show u < tilesOf P g; omega
    · show u + 1 < tilesOf P g; omega
    · show u < tilesOf P g; omega
  · rintro c u rfl
    simp only [AtPos] at h
    fin_cases c <;> simp only [finVal, Loop, Rem] at h
    · show u < tilesOf P g; omega
    · show u + 1 < tilesOf P g; omega
    · show u < tilesOf P g; omega
  · rintro c u i rfl
    simp only [AtPos] at h
    fin_cases c <;> simp only [finVal, Loop, Rem] at h
    · show u < tilesOf P g; omega
    · show u + 1 < tilesOf P g; omega
    · show u < tilesOf P g; omega

/-- The tile index is at most the tile count. -/
theorem tileAt_le (hr : RefAt P g pos d) : tileAt P g pos ≤ tilesOf P g := by
  obtain ⟨h1, h2, h3⟩ := tile_lt hr
  cases pos with
  | entry => exact Nat.zero_le _
  | poll c u => exact Nat.le_of_lt (h1 c u rfl)
  | arrive c u => exact Nat.le_of_lt (h2 c u rfl)
  | load c u i => exact Nat.le_of_lt (h3 c u i rfl)
  | tail j => exact le_rfl

/-- **The events left and the events counted so far add up to the events of the thread up to
the phase's exit.** -/
theorem left_led (hr : RefAt P g pos d) :
    leftAt P g pos + (led P g pos).counted = countedExit P g := by
  obtain ⟨h1, h2, h3⟩ := tile_lt hr
  cases pos with
  | entry =>
    simp only [leftAt, led, ledEntry, Led.counted, countedExit]
    split_ifs <;> omega
  | poll c u =>
    have ht := lead_of hr (by simp)
    have := h1 c u rfl
    simp only [leftAt, led, ledAt, Led.counted, countedExit, ht, ↓reduceIte]
    omega
  | arrive c u =>
    have ht := lead_of hr (by simp)
    have := h2 c u rfl
    simp only [leftAt, led, ledAt, Led.counted, countedExit, ht, ↓reduceIte]
    omega
  | load c u i =>
    have ht := lead_of hr (by simp)
    have := h3 c u i rfl
    have := i.isLt
    simp only [leftAt, led, ledAt, Led.counted, countedExit, ht, ↓reduceIte]
    omega
  | tail j =>
    have ht := lead_of hr (by simp)
    have := j.isLt
    simp only [leftAt, led, ledAt, Led.counted, countedExit, ht, ↓reduceIte]
    omega

/-- The counted events at the exit. -/
theorem exit_counted (P : Params) (g : Nat) : (ledExit P g).counted = countedExit P g := by
  unfold ledExit countedExit
  split_ifs
  · simp only [ledAt, Led.counted]
    omega
  · rfl

/-- The ledger of an event counts it once when it counts (every event of the phase but a failed
poll), and not otherwise. -/
theorem ledEv_counted (L : Launch) (c : Nat) {e : Event} (h : Ev P L g pos e) :
    (ledEv L c e).counted = if e.counts then 1 else 0 := by
  cases pos with
  | entry => rw [show e = _ from h]; rfl
  | poll c u => obtain ⟨ok, rfl⟩ := h; cases ok <;> rfl
  | arrive c u => rw [show e = _ from h]; rfl
  | load c u i => rw [show e = _ from h]; rfl
  | tail j => obtain ⟨ok, rfl⟩ := h; cases ok <;> rfl

/-! ### Ledger projections -/

section
variable {es : List Event} {a b n : Nat} (hl : ledOf L (g / L.block) es = ledAt a b n)
include hl

theorem led_bars : es.countP (Execution.isBarId 0) = 6 := congrArg Led.bars hl

theorem led_e (s : Fin 3) : okPolls (emptyLoc L (g / L.block) s) es = (a + 2 - s.val) / 3 := by
  fin_cases s
  · exact congrArg Led.e0 hl
  · exact congrArg Led.e1 hl
  · exact congrArg Led.e2 hl

theorem led_a (s : Fin 3) : arrivals (fullLoc L (g / L.block) s) es = (b + 2 - s.val) / 3 := by
  fin_cases s
  · exact congrArg Led.a0 hl
  · exact congrArg Led.a1 hl
  · exact congrArg Led.a2 hl

theorem led_i (s : Fin 3) :
    es.countP (issuesTo (fullLoc L (g / L.block) s)) = issuedOn n s.val := by
  fin_cases s
  · exact congrArg Led.i0 hl
  · exact congrArg Led.i1 hl
  · exact congrArg Led.i2 hl

end

/-- The number of tiles `t' < t` on stage `s`, in the protocol layer's notation. -/
theorem uses_eq (t s : Nat) : uses 3 t s = (t + 2 - s) / 3 := rfl

/-- The loads on the "full" mbarrier of the stage of tile `tt` before the load at position `i`
of that tile. -/
theorem issuedOn_stage (tt i : Nat) (hi : i < 70) :
    issuedOn (70 * tt + i) (stage tt).val = 70 * (tt / 3) + i := by
  have h1 : (70 * tt + i) / 70 = tt := by omega
  have h2 : (70 * tt + i) % 70 = i := by omega
  have h3 : tt % 3 < 3 := Nat.mod_lt _ (by decide)
  simp only [issuedOn, stage, h1, h2, ↓reduceIte]
  omega

/-! ### The events of the phase, by kind -/

variable {es : List Event} {e : Event}

/-- An event of the phase is no undefined behaviour. -/
theorem ev_not_ub (h : Ev P L g pos e) : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  intro pc f he
  subst he
  cases pos with
  | entry => cases h
  | poll c u => obtain ⟨ok, h⟩ := h; cases h
  | arrive c u => cases h
  | load c u i => cases h
  | tail j => obtain ⟨ok, h⟩ := h; cases h

/-- An event of the phase is at the instruction of its position. -/
theorem ev_pc (h : Ev P L g pos e) : e.pc = pos.site.pc := by
  cases pos with
  | entry => rw [show e = _ from h]; rfl
  | poll c u => obtain ⟨ok, rfl⟩ := h; rfl
  | arrive c u => rw [show e = _ from h]
  | load c u i => rw [show e = _ from h]
  | tail j => obtain ⟨ok, rfl⟩ := h; rfl

/-- **A barrier event of the phase** is the `bar.sync 0` at instruction 1402, the thread's
sixth. -/
theorem bar_shape (hl : ledOf L (g / L.block) es = led P g pos) {pc id : Nat} {cnt : Option Nat}
    {mode : BarMode} (hev : Ev P L g pos ⟨pc, .bar id cnt mode⟩) :
    pos = .entry ∧ pc = 1402 ∧ id = 0 ∧ cnt = none ∧ mode = .sync ∧
      es.countP (Execution.isBarId 0) = 5 := by
  cases pos with
  | entry =>
    cases hev
    exact ⟨rfl, rfl, rfl, rfl, rfl, congrArg Led.bars hl⟩
  | poll c u => obtain ⟨ok, h⟩ := hev; cases h
  | arrive c u => cases hev
  | load c u i => cases hev
  | tail j => obtain ⟨ok, h⟩ := hev; cases h

/-- **A poll of the phase**: the load leader's, of the "empty" mbarrier of the stage of a tile
index `tt` (in the loop the tile being loaded, in the tail `T + j`), with the parity `par tt`,
acquiring; before it the leader has polled that mbarrier successfully `tt / 3` times, which is
once per earlier tile of the stage, and made six `bar.sync 0`. -/
theorem poll_shape (hr : RefAt P g pos d) (hl : ledOf L (g / L.block) es = led P g pos)
    {pc q : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (hev : Ev P L g pos ⟨pc, .wait m q ok acq sc⟩) :
    ∃ tt, m = emptyLoc L (g / L.block) (stage tt) ∧ q = par tt ∧ acq = true ∧ sc = .cta ∧
      tid g = 128 ∧ okPolls m es = tt / 3 ∧
      okPolls m es = uses 3 (tileAt P g pos) (stage tt).val ∧
      es.countP (Execution.isBarId 0) = 6 := by
  have ht := lead_of hr (by rintro rfl; cases hev)
  cases pos with
  | entry => cases hev
  | arrive c u => cases hev
  | load c u i => cases hev
  | poll c u =>
    obtain ⟨ok', h⟩ := hev
    cases h
    have h3 : tile c u % 3 < 3 := Nat.mod_lt _ (by decide)
    refine ⟨tile c u, rfl, rfl, rfl, rfl, ht, ?_, ?_, led_bars hl⟩
    · rw [led_e hl]; simp only [stage]; omega
    · rw [led_e hl]; rfl
  | tail j =>
    obtain ⟨ok', h⟩ := hev
    cases h
    have h3 : (tilesOf P g + j.val) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hj := j.isLt
    refine ⟨tilesOf P g + j.val, rfl, rfl, rfl, rfl, ht, ?_, ?_, led_bars hl⟩
    · rw [led_e hl]; simp only [stage]; omega
    · rw [led_e hl]; simp only [stage, tileAt, uses_eq]; omega

/-- **An arrival of the phase**: the load leader's, on the "full" mbarrier of the stage of a
tile `tt < T`, expecting 17984 bytes; before it the leader has arrived on that mbarrier
`tt / 3` times and polled the stage's "empty" mbarrier successfully `tt / 3 + 1` times. -/
theorem arrive_shape (hr : RefAt P g pos d) (hl : ledOf L (g / L.block) es = led P g pos)
    {pc tx cnt : Nat} {m : Loc} {rel : Bool} {sc : MbarScope}
    (hev : Ev P L g pos ⟨pc, .arrive m tx cnt rel sc⟩) :
    ∃ tt, tt < tilesOf P g ∧ tileAt P g pos = tt ∧ m = fullLoc L (g / L.block) (stage tt) ∧
      tx = 17984 ∧ cnt = 1 ∧ rel = true ∧ sc = .cta ∧ tid g = 128 ∧
      arrivals m es = tt / 3 ∧ okPolls (emptyLoc L (g / L.block) (stage tt)) es = tt / 3 + 1 ∧
      es.countP (Execution.isBarId 0) = 6 := by
  have ht := lead_of hr (by rintro rfl; cases hev)
  obtain ⟨-, h2, -⟩ := tile_lt hr
  cases pos with
  | entry => cases hev
  | poll c u => obtain ⟨ok, h⟩ := hev; cases h
  | load c u i => cases hev
  | tail j => obtain ⟨ok, h⟩ := hev; cases h
  | arrive c u =>
    cases hev
    have h3 : tile c u % 3 < 3 := Nat.mod_lt _ (by decide)
    refine ⟨tile c u, h2 c u rfl, rfl, rfl, rfl, rfl, rfl, rfl, ht, ?_, ?_, led_bars hl⟩
    · rw [led_a hl]; simp only [stage]; omega
    · rw [led_e hl]; simp only [stage]; omega

/-- **A tensor load of the phase**: the load leader's load at a position `i < 70` of a tile
`tt < T`: the copy `tileLoad P L g tt i` through the map of parameter object `mapFin i`; before
it the leader has issued `70 (tt / 3) + i` loads on the "full" mbarrier of the tile's stage,
polled the stage's "empty" mbarrier successfully `tt / 3 + 1` times and arrived on the "full"
one `tt / 3 + 1` times. -/
theorem issue_shape (hr : RefAt P g pos d) (hl : ledOf L (g / L.block) es = led P g pos)
    {pc al : Nat} {sp : TensorCopy.Spec} (hev : Ev P L g pos ⟨pc, .tensorIssue al sp⟩) :
    ∃ tt i, tt < tilesOf P g ∧ i < 70 ∧ tileAt P g pos = tt ∧ al = P.objectBase (mapFin i) ∧
      sp = tileLoad P L g tt i ∧ tid g = 128 ∧
      es.countP (issuesTo (fullLoc L (g / L.block) (stage tt))) = 70 * (tt / 3) + i ∧
      okPolls (emptyLoc L (g / L.block) (stage tt)) es = tt / 3 + 1 ∧
      arrivals (fullLoc L (g / L.block) (stage tt)) es = tt / 3 + 1 ∧
      es.countP (Execution.isBarId 0) = 6 := by
  have ht := lead_of hr (by rintro rfl; cases hev)
  obtain ⟨-, -, h2⟩ := tile_lt hr
  cases pos with
  | entry => cases hev
  | poll c u => obtain ⟨ok, h⟩ := hev; cases h
  | arrive c u => cases hev
  | tail j => obtain ⟨ok, h⟩ := hev; cases h
  | load c u i =>
    cases hev
    have h3 : tile c u % 3 < 3 := Nat.mod_lt _ (by decide)
    have hi := i.isLt
    refine ⟨tile c u, i.val, h2 c u i rfl, hi, rfl, rfl, rfl, ht, ?_, ?_, ?_, led_bars hl⟩
    · rw [led_i hl]
      exact issuedOn_stage _ _ hi
    · rw [led_e hl]; simp only [stage]; omega
    · rw [led_a hl]; simp only [stage]; omega

/-- **Counts at every position of the load leader**, for progress: for each stage `s`, one
arrival on the "full" mbarrier and 70 loads completing on it per earlier tile of the stage (the
tiles below the position's tile index). -/
theorem counts_at (hr : RefAt P g pos d) (hl : ledOf L (g / L.block) es = led P g pos)
    (s : Fin 3) :
    uses 3 (tileAt P g pos) s.val ≤ arrivals (fullLoc L (g / L.block) s) es ∧
      70 * uses 3 (tileAt P g pos) s.val ≤
        es.countP (issuesTo (fullLoc L (g / L.block) s)) := by
  have hs := s.isLt
  cases pos with
  | entry => simp only [tileAt, uses_eq]; omega
  | poll c u =>
    rw [led_a hl, led_i hl]
    simp only [tileAt, uses_eq, issuedOn]
    rw [show 70 * tile c u / 70 = tile c u by omega]
    omega
  | arrive c u =>
    rw [led_a hl, led_i hl]
    simp only [tileAt, uses_eq, issuedOn]
    rw [show 70 * tile c u / 70 = tile c u by omega]
    omega
  | load c u i =>
    have hi := i.isLt
    rw [led_a hl, led_i hl]
    simp only [tileAt, uses_eq, issuedOn]
    rw [show (70 * tile c u + i.val) / 70 = tile c u by omega]
    omega
  | tail j =>
    rw [led_a hl, led_i hl]
    simp only [tileAt, uses_eq, issuedOn]
    rw [show 70 * tilesOf P g / 70 = tilesOf P g by omega]
    omega

/-- **The loads on a "full" mbarrier never exceed 70 per use of its stage**, at a position. -/
theorem issues_le_at (hr : RefAt P g pos d) (hl : ledOf L (g / L.block) es = led P g pos)
    (s : Fin 3) :
    es.countP (issuesTo (fullLoc L (g / L.block) s)) ≤ 70 * uses 3 (tilesOf P g) s.val := by
  have hs := s.isLt
  obtain ⟨h1, h2, h3⟩ := tile_lt hr
  cases pos with
  | entry =>
    have h : es.countP (issuesTo (fullLoc L (g / L.block) s)) = 0 := by
      simp only [led, ledEntry] at hl
      fin_cases s
      · exact congrArg Led.i0 hl
      · exact congrArg Led.i1 hl
      · exact congrArg Led.i2 hl
    omega
  | poll c u =>
    have := h1 c u rfl
    rw [led_i hl]
    simp only [uses_eq, issuedOn]
    rw [show 70 * tile c u / 70 = tile c u by omega]
    split_ifs <;> omega
  | arrive c u =>
    have := h2 c u rfl
    rw [led_i hl]
    simp only [uses_eq, issuedOn]
    rw [show 70 * tile c u / 70 = tile c u by omega]
    split_ifs <;> omega
  | load c u i =>
    have hi := i.isLt
    have := h3 c u i rfl
    rw [led_i hl]
    simp only [uses_eq, issuedOn]
    rw [show (70 * tile c u + i.val) / 70 = tile c u by omega,
      show (70 * tile c u + i.val) % 70 = i.val by omega]
    split_ifs <;> omega
  | tail j =>
    rw [led_i hl]
    simp only [uses_eq, issuedOn]
    rw [show 70 * tilesOf P g / 70 = tilesOf P g by omega]
    split_ifs <;> omega

/-! ### The destination footprint of a tile load -/

/-- **The position of the load that writes a byte of an input buffer**, from the byte's offset
in the buffer (0 to 18047): the owner function `Owners.piece` of the union-region contract
(`Proof/Protocol/UnionClass.lean`) can be chosen as
`fun l => pieceOf ((l.addr - (L.sharedBase + 32768)) % 18048)`. The 64 bytes from offset 4160
are written by no load (they are attributed to position 16 here). -/
@[expose]
def pieceOf (off : Nat) : Nat :=
  if off < 4096 then off / 256 else if off < 4224 then 16
  else if off < 16512 then 17 + (off - 4224) / 256 else if off < 17024 then 65
  else 66 + (off - 17024) / 256

/-- The bytes a load moves, in the protocol layer's notation. -/
theorem mapBytes_eq (i : Nat) (hi : i < 70) : mapBytes (mapFin i) = loadBytes i := by
  interval_cases i <;> rfl

/-- The destination offsets as a function of the position: three runs of 256-byte pieces,
with the 64 bytes of `beta` (and a 64-byte hole) after the first and the 512 bytes of `g_total`
after the second. -/
theorem dstAbs_form (i : Nat) (hi : i < 70) :
    dstAbs i = 32768 +
      (if i ≤ 16 then 256 * i else if i ≤ 65 then 256 * i - 128 else 256 * i + 128) := by
  interval_cases i <;> rfl

/-- **Where the load at position `i` of tile `tt` writes**: every byte it writes is in the
`loadBytes i` bytes from offset `dstAbs i` of the stage's part of the block's shared window; it
is a byte of input buffer `tt % 3`, and its piece is `i`. -/
theorem tileLoad_writeLoc (hpre : Pre P L mem0) {tt i x y k : Nat} {l : Loc} (hi : i < 70)
    (h : TensorCopy.writeLoc (tileLoad P L g tt i) x y k = some l) :
    InInput L (g / L.block) (stage tt).val l ∧
      P.sharedBase + 18048 * (tt % 3) + dstAbs i ≤ l.addr ∧
      l.addr < P.sharedBase + 18048 * (tt % 3) + dstAbs i + loadBytes i ∧
      pieceOf ((l.addr - (L.sharedBase + 32768)) % 18048) = i := by
  obtain ⟨h1, h2, h3, h4⟩ := writeLoc_range h
  rw [mapBytes_eq i hi] at h4
  have h5 : tt % 3 < 3 := Nat.mod_lt _ (by decide)
  have hb := hpre.sharedBase
  have hd := dstAbs_form i hi
  refine ⟨⟨h1, h2, ?_, ?_⟩, h3, h4, ?_⟩
  · simp only [stage]
    split_ifs at hd <;> omega
  · simp only [stage]
    simp only [loadBytes] at h4
    split_ifs at hd h4 <;> omega
  · simp only [loadBytes] at h4
    obtain ⟨o, ho, hol⟩ : ∃ o, l.addr = P.sharedBase + 32768 + 18048 * (tt % 3) + o ∧
        o < 18048 :=
      ⟨l.addr - (P.sharedBase + 32768 + 18048 * (tt % 3)), by split_ifs at hd <;> omega,
        by split_ifs at hd h4 <;> omega⟩
    have hmod : (l.addr - (L.sharedBase + 32768)) % 18048 = o := by
      rw [hb, ho, show P.sharedBase + 32768 + 18048 * (tt % 3) + o - (P.sharedBase + 32768) =
        o + 18048 * (tt % 3) by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hol]
    rw [hmod]
    simp only [pieceOf]
    split_ifs at hd h4 ⊢ <;> omega

/-! ### The source side of a tile load -/

/-- **`SafetyFacts.loadBounds` for a tile load**: a load that selects an element outside its
tensor through a large-class map is a load of the values `v` (positions 0 to 15: the tile's 16
token rows may reach past the last token of the batch) or of the gate logits `beta` (position
16). The loads of the six workspace arrays stay inside their tensors: the features (or
columns) `c0 .. c0 + 7` and the rows `0 .. 15` exist, and the slot of a tile of the block is a
slot of the workspace (`slot_lt`). -/
theorem tileLoad_bounds (hpre : Pre P L mem0) (hg : g < L.threads) {tt i : Nat}
    (ht : tt < tilesOf P g) (hi : i < 70)
    (hoob : TensorHasOob (tileLoad P L g tt i).descriptor (tileLoad P L g tt i).origin
      (tileLoad P L g tt i).rows)
    (hlarge : (tileLoad P L g tt i).descriptor.allocationClass = .large) :
    ((tileLoad P L g tt i).descriptor.base = P.valuesBase ∧ P.allocation 0 = .large) ∨
      ((tileLoad P L g tt i).descriptor.base = P.logitsBase ∧ P.allocation 1 = .large) := by
  interval_cases i <;> first
    | exact .inl ⟨rfl, hlarge⟩
    | exact .inr ⟨rfl, hlarge⟩
    | exact absurd hoob (noOob3 (fun _ => rfl) rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl)
        (Nat.le_of_ble_eq_true rfl) (slot_lt hpre hg ht))
    | exact absurd hoob (noOob2 (fun _ => rfl) rfl rfl rfl (Nat.le_of_ble_eq_true rfl)
        (slot_lt hpre hg ht))

/-- **The first three parts of the progress premise `TensorSources` for a tile load**: the
copy is routed to the issuer's own block, its descriptor is valid, and its box is not empty. -/
theorem tileLoad_ok (hpre : Pre P L mem0) (hg : g < L.threads) (tt : Nat) {i : Nat}
    (hi : i < 70) :
    TensorCopy.RoutingOk L (g / L.block) (tileLoad P L g tt i) ∧
      TensorDescriptor.Valid (tileLoad P L g tt i).descriptor ∧
      0 < TensorTransfer.bytes (tileLoad P L g tt i).descriptor := by
  refine ⟨ownRoute hpre hg _ _, preMap_valid hpre (mapFin i), ?_⟩
  rw [tileLoad, loadSpec_bytes, mapBytes_eq i hi]
  unfold loadBytes
  split_ifs <;> decide

/-! ### Along the trace -/

/-- **The thread is at the entry of the Producer phase before its event `k0`**: the state is
the entry state, the ledger is the entry ledger, and the thread has polled the state mbarrier
of its block successfully (in the startup phase). The phases before this one prove it for
every thread of the load warp. -/
structure Entered (P : Params) (L : Launch) (X : Execution) (g k0 : Nat) : Prop where
  state : ∃ s0, Frame.stateAt (code L) X g k0 = some (some s0) ∧ Entry P g s0
  led : ledOf L (g / L.block) ((X.tr g).take k0) = ledEntry g
  polled : 1 ≤ okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k0)

/-- The thread left the Producer phase at or before its event `k`. -/
@[expose]
def Left (P : Params) (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  ∃ j ≤ k, ∃ s1, Frame.stateAt (code L) X g j = some (some s1) ∧ Out P L X g j s1

/-- A thread that entered has polled the state mbarrier at every later position. -/
theorem Entered.polled_at {k0 k : Nat} (h : Entered P L X g k0) (hk : k0 ≤ k) :
    1 ≤ okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k) :=
  le_trans h.polled ((List.take_sublist_take_left hk).countP_le)

/-- A thread of block `c` with index 128 in its block is the load leader of `c`. -/
theorem leader_eq (hpre : Pre P L mem0) (ht : tid g = 128) :
    g = loadLeader L (g / L.block) := by
  simp only [loadLeader, Protocol.thr, hpre.block]
  unfold tid at ht
  omega

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) (hw : warp g = 4) {k0 k : Nat} (hen : Entered P L X g k0) (hk0 : k0 ≤ k)
include hpre hX hg hw hen hk0

/-- **A state of the thread from the entry on** is at a position with its facts and ledger, or
the thread has left the phase. -/
theorem state_at {s : D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (∃ pos, RefAt P g pos s ∧ ledOf L (g / L.block) ((X.tr g).take k) = led P g pos) ∨
      Left P L X g k := by
  obtain ⟨s0, h0, hE⟩ := hen.state
  exact producer_inv hpre hX hg hw h0 hE hen.led hk0 hk hσ

/-- **An event of the thread from the entry on** is the closed-form event of a position whose
register facts and ledger hold, and the machine has a successor state for it; or the thread has
left the phase (then the event belongs to the epilogue). -/
theorem event_at {s : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (∃ pos, RefAt P g pos s ∧ ledOf L (g / L.block) ((X.tr g).take k) = led P g pos ∧
      Ev P L g pos e ∧ ∃ s', Thread.next L g s e = some (some s')) ∨ Left P L X g k := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases state_at hpre hX hg hw hen hk0 hk hσ with hI | h
  · obtain ⟨pos, w, p, x, rfl, hr, hl, hev, d', hd', -⟩ :=
      producer_good hpre hX hg hw he hσ hI
    exact .inl ⟨pos, hr, hl, hev, d', hd'⟩
  · exact .inr h

/-- **`SafetyFacts.loadNoUb`, control half**: an event of the phase is no undefined
behaviour. -/
theorem noUb_producer {s : D} {pc : Nat} {f : Fault} (he : X.get (g, k) = some ⟨pc, .ub f⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) : Left P L X g k := by
  rcases event_at hpre hX hg hw hen hk0 he hσ with ⟨pos, -, -, hev, -⟩ | h
  · exact absurd rfl (ev_not_ub hev pc f)
  · exact h

/-- **`BarFacts`**: a barrier event from the entry on, inside the phase, is the thread's sixth
`bar.sync 0`, at instruction 1402. -/
theorem bar_producer {s : D} {pc id : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt mode⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (pc = 1402 ∧ id = 0 ∧ cnt = none ∧ mode = .sync ∧ bar0Before X (g, k) = 5) ∨
      Left P L X g k := by
  rcases event_at hpre hX hg hw hen hk0 he hσ with ⟨pos, -, hl, hev, -⟩ | h
  · obtain ⟨-, h1, h2, h3, h4, h5⟩ := bar_shape hl hev
    exact .inl ⟨h1, h2, h3, h4, h5⟩
  · exact .inr h

/-- **`LoadFacts.full_arrive`**: an arrival of the phase on the "full" mbarrier of a stage. -/
theorem full_arrive_producer {s : D} {pc tx cnt : Nat} {m : Loc} {rel : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .arrive m tx cnt rel sc⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (∃ st : Fin 3, m = (Bar.loadFull st).loc L (g / L.block) ∧ g = loadLeader L (g / L.block) ∧
      tx = 17984 ∧ cnt = 1 ∧ rel = true ∧ sc = .cta ∧ bar0Before X (g, k) = 6 ∧
      arrivals ((Bar.loadFull st).loc L (g / L.block)) ((X.tr g).take k) + 1 ≤
        okPolls ((Bar.loadEmpty st).loc L (g / L.block)) ((X.tr g).take k)) ∨
      Left P L X g k := by
  rcases event_at hpre hX hg hw hen hk0 he hσ with ⟨pos, hr, hl, hev, -⟩ | h
  · obtain ⟨tt, -, -, rfl, rfl, rfl, rfl, rfl, ht, ha, hp, hb⟩ := arrive_shape hr hl hev
    refine .inl ⟨stage tt, rfl, leader_eq hpre ht, rfl, rfl, rfl, rfl, hb, ?_⟩
    show arrivals (fullLoc L (g / L.block) (stage tt)) _ + 1 ≤
      okPolls (emptyLoc L (g / L.block) (stage tt)) _
    omega
  · exact .inr h

/-- **`LoadFacts.full_issue`** (and `no_tensor_empty`, `StoreFacts.no_tensor`,
`SafetyFacts.loadFill`): a tensor load of the phase completes on the "full" mbarrier of a
stage; it is the load leader's load at position `i` of a tile `tt`, where `i` is the number of
its earlier loads on that mbarrier modulo 70; it moves `loadBytes i` bytes, fills with zero,
and follows `count / 70 + 1` successful polls of the stage's "empty" mbarrier and as many
arrivals on the "full" one; six `bar.sync 0` and a successful poll of the state mbarrier
precede it. -/
theorem full_issue_producer {s : D} {pc al : Nat} {sp : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (∃ tt i, tt < tilesOf P g ∧ i < 70 ∧ al = P.objectBase (mapFin i) ∧
      sp = tileLoad P L g tt i ∧ sp.mbar = (Bar.loadFull (stage tt)).loc L (g / L.block) ∧
      g = loadLeader L (g / L.block) ∧
      ((X.tr g).take k).countP (issuesTo ((Bar.loadFull (stage tt)).loc L (g / L.block))) % 70
        = i ∧
      TensorTransfer.bytes sp.descriptor = loadBytes i ∧
      sp.descriptor.fill = .zero ∧ sp.descriptor.format ≠ .f64 ∧
      ((X.tr g).take k).countP (issuesTo ((Bar.loadFull (stage tt)).loc L (g / L.block))) / 70
        + 1 ≤ okPolls ((Bar.loadEmpty (stage tt)).loc L (g / L.block)) ((X.tr g).take k) ∧
      ((X.tr g).take k).countP (issuesTo ((Bar.loadFull (stage tt)).loc L (g / L.block))) / 70
        + 1 ≤ arrivals ((Bar.loadFull (stage tt)).loc L (g / L.block)) ((X.tr g).take k) ∧
      bar0Before X (g, k) = 6 ∧
      1 ≤ okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k)) ∨ Left P L X g k := by
  rcases event_at hpre hX hg hw hen hk0 he hσ with ⟨pos, hr, hl, hev, -⟩ | h
  · obtain ⟨tt, i, htt, hi, -, rfl, rfl, ht, hc, hp, ha, hb⟩ := issue_shape hr hl hev
    have hc' : ((X.tr g).take k).countP
        (issuesTo ((Bar.loadFull (stage tt)).loc L (g / L.block))) = 70 * (tt / 3) + i := hc
    have hbytes : TensorTransfer.bytes (tileLoad P L g tt i).descriptor = loadBytes i := by
      rw [tileLoad, loadSpec_bytes]
      interval_cases i <;> rfl
    refine .inl ⟨tt, i, htt, hi, rfl, rfl, ?_, leader_eq hpre ht, ?_, hbytes,
      (loadSpec_fill ..).1, (loadSpec_fill ..).2, ?_, ?_, hb, hen.polled_at hk0⟩
    · rw [tileLoad, loadSpec_mbar, fullLoc_eq hpre]
    · rw [hc']; omega
    · rw [hc']
      show _ ≤ okPolls (emptyLoc L (g / L.block) (stage tt)) _
      omega
    · rw [hc']
      show _ ≤ arrivals (fullLoc L (g / L.block) (stage tt)) _
      omega
  · exact .inr h

/-- **`LoadFacts.empty_poll`** (and the progress field `poll`): a poll of the phase is the load
leader's, of the "empty" mbarrier of a stage, acquiring, with the parity of its earlier
successful polls of that mbarrier plus one; these are at most one per earlier tile of the
stage. -/
theorem empty_poll_producer {s : D} {pc q : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .wait m q ok acq sc⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (∃ pos st, RefAt P g pos s ∧ m = (Bar.loadEmpty st).loc L (g / L.block) ∧
      g = loadLeader L (g / L.block) ∧ acq = true ∧ sc = .cta ∧
      q % 2 = (okPolls m ((X.tr g).take k) + 1) % 2 ∧
      okPolls m ((X.tr g).take k) = uses 3 (tileAt P g pos) st.val ∧
      bar0Before X (g, k) = 6) ∨ Left P L X g k := by
  rcases event_at hpre hX hg hw hen hk0 he hσ with ⟨pos, hr, hl, hev, -⟩ | h
  · obtain ⟨tt, rfl, rfl, rfl, rfl, ht, hp, hu, hb⟩ := poll_shape hr hl hev
    refine .inl ⟨pos, stage tt, hr, rfl, leader_eq hpre ht, rfl, rfl, ?_, hu, hb⟩
    rw [hp]
    simp only [par]
    omega
  · exact .inr h

/-- **`InitFacts.use_ev`** (and `SafetyFacts.mbarFrame`): an event of the phase that names an
mbarrier names one of the six mbarriers of the load pipeline of the thread's own block, after
the `bar.sync 0` that publishes it (the first; the thread has made six). -/
theorem use_ev_producer {s : D} {e : Event} {m : Loc} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hm : Protocol.MbarOf e m) :
    (∃ b : Bar, m = b.loc L (g / L.block) ∧ b.gen + 1 ≤ bar0Before X (g, k)) ∨
      Left P L X g k := by
  rcases event_at hpre hX hg hw hen hk0 he hσ with ⟨pos, hr, hl, hev, -⟩ | h
  · refine .inl ?_
    obtain ⟨pc, kd⟩ := e
    cases pos with
    | entry => cases hev; exact hm.elim
    | poll c u =>
      obtain ⟨ok, h⟩ := id hev
      cases h
      obtain ⟨tt, -, -, -, -, -, -, -, hb⟩ := poll_shape hr hl hev
      exact ⟨.loadEmpty (stage (tile c u)), hm, by
        rw [show bar0Before X (g, k) = 6 from hb]; exact (by decide : 0 + 1 ≤ 6)⟩
    | arrive c u =>
      cases id hev
      obtain ⟨tt, -, -, -, -, -, -, -, -, -, -, hb⟩ := arrive_shape hr hl hev
      exact ⟨.loadFull (stage (tile c u)), hm, by
        rw [show bar0Before X (g, k) = 6 from hb]; exact (by decide : 0 + 1 ≤ 6)⟩
    | load c u i =>
      cases id hev
      obtain ⟨tt, j, -, -, -, -, -, -, -, -, -, hb⟩ := issue_shape hr hl hev
      refine ⟨.loadFull (stage (tile c u)), ?_, by
        rw [show bar0Before X (g, k) = 6 from hb]; exact (by decide : 0 + 1 ≤ 6)⟩
      rw [← show (tileLoad P L g (tile c u) i.val).mbar = m from hm, tileLoad, loadSpec_mbar,
        fullLoc_eq hpre]
    | tail j =>
      obtain ⟨ok, h⟩ := id hev
      cases h
      obtain ⟨tt, -, -, -, -, -, -, -, hb⟩ := poll_shape hr hl hev
      exact ⟨.loadEmpty (stage (tilesOf P g + j.val)), hm,
        by rw [show bar0Before X (g, k) = 6 from hb]; exact (by decide : 0 + 1 ≤ 6)⟩
  · exact .inr h

/-- **Progress `tile_le`, `bar0`, `arrLoadFull`** at a state of the phase: the tile index is at
most the tile count; the thread has made five `bar.sync 0` at the entry and six after it; and
the load leader has arrived on, and issued 70 loads to, the "full" mbarrier of each stage once
per tile below the tile index. -/
theorem progress_producer {s : D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (∃ pos, RefAt P g pos s ∧ tileAt P g pos ≤ tilesOf P g ∧
      bar0Before X (g, k) = (if pos = .entry then 5 else 6) ∧
      ∀ st : Fin 3,
        uses 3 (tileAt P g pos) st.val ≤
          arrivals ((Bar.loadFull st).loc L (g / L.block)) ((X.tr g).take k) ∧
        70 * uses 3 (tileAt P g pos) st.val ≤
          ((X.tr g).take k).countP (issuesTo ((Bar.loadFull st).loc L (g / L.block)))) ∨
      Left P L X g k := by
  rcases state_at hpre hX hg hw hen hk0 hk hσ with ⟨pos, hr, hl⟩ | h
  · refine .inl ⟨pos, hr, tileAt_le hr, ?_, fun st => counts_at hr hl st⟩
    have hb : bar0Before X (g, k) = (led P g pos).bars := congrArg Led.bars hl
    rw [hb]
    cases pos <;> simp [led, ledEntry, ledAt]
  · exact .inr h

/-- **`LifeFacts.full_issues`, up to the exit of the phase**: the loads the thread has issued on
the "full" mbarrier of a stage are at most 70 per tile of the stage. -/
theorem issues_le_producer {s : D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (st : Fin 3) :
    ((X.tr g).take k).countP (issuesTo ((Bar.loadFull st).loc L (g / L.block))) ≤
      70 * uses 3 (tilesOf P g) st.val ∨ Left P L X g k := by
  rcases state_at hpre hX hg hw hen hk0 hk hσ with ⟨pos, hr, hl⟩ | h
  · exact .inl (issues_le_at hr hl st)
  · exact .inr h

/-- **Progress `left_dec`**: a step inside the phase lowers the counted events left by one when
the event counts (every event but a failed poll). The successor is at a position `pos'` of the
phase, or at the exit, where no counted event of the phase is left. -/
theorem left_dec_producer {s s' : D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hn : Thread.next L g s e = some (some s')) :
    (∃ pos, RefAt P g pos s ∧
      ((∃ pos', RefAt P g pos' s' ∧
          leftAt P g pos' + (if e.counts then 1 else 0) = leftAt P g pos) ∨
        (Exit P g s' ∧ (if e.counts then 1 else 0) = leftAt P g pos))) ∨ Left P L X g k := by
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases state_at hpre hX hg hw hen hk0 hk hσ with hI | h
  · obtain ⟨pos, w, p, x, rfl, hr, hl, hev, d', hd', hsucc⟩ :=
      producer_good hpre hX hg hw he hσ hI
    rw [hd'] at hn
    obtain rfl := Option.some.inj (Option.some.inj hn)
    have h1 := left_led hr
    have h2 := ledEv_counted L (g / L.block) hev
    refine .inl ⟨pos, hr, ?_⟩
    rcases hsucc with ⟨pos', hr', hl'⟩ | ⟨hE, hl'⟩
    · have h3 := left_led hr'
      rw [hl'] at h3
      simp only [Led.counted, Led.add_def] at h1 h2 h3
      exact .inl ⟨pos', hr', by omega⟩
    · have h3 := exit_counted P g
      rw [hl'] at h3
      simp only [Led.counted, Led.add_def] at h1 h2 h3
      exact .inr ⟨hE, by omega⟩
  · exact .inr h

end

/-! ### After the phase -/

/-- **After the phase**: the exit state and its ledger held at an earlier position. -/
theorem left_exit {k : Nat} (h : Left P L X g k) :
    ∃ j ≤ k, ∃ s1, Frame.stateAt (code L) X g j = some (some s1) ∧ Exit P g s1 ∧
      ledOf L (g / L.block) ((X.tr g).take j) = ledExit P g :=
  let ⟨j, hj, s1, h1, h2, h3⟩ := h
  ⟨j, hj, s1, h1, h2, h3⟩

/-- The counts of the load leader at the exit, per stage `s`: one successful poll of the
"empty" mbarrier per tile of the stage and one more (the tail), one arrival on the "full"
mbarrier and 70 loads completing on it per tile of the stage. -/
theorem exit_counts {es : List Event} (ht : tid g = 128)
    (hl : ledOf L (g / L.block) es = ledExit P g) (s : Fin 3) :
    okPolls (emptyLoc L (g / L.block) s) es = uses 3 (tilesOf P g) s.val + 1 ∧
      arrivals (fullLoc L (g / L.block) s) es = uses 3 (tilesOf P g) s.val ∧
      es.countP (issuesTo (fullLoc L (g / L.block) s)) = 70 * uses 3 (tilesOf P g) s.val := by
  have hs := s.isLt
  simp only [ledExit, ht, ↓reduceIte] at hl
  rw [led_e hl, led_a hl, led_i hl]
  simp only [uses_eq, issuedOn]
  rw [show 70 * tilesOf P g / 70 = tilesOf P g by omega]
  refine ⟨by omega, trivial, ?_⟩
  split_ifs <;> omega

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end
end

section

public section

/-! # The Producer share of the direct safety facts

`Proof/Top/Wire.lean: DirectFacts` lists the fields of the safety facts that the protocol
contract does not give: footprints of memory accesses, operands of tensor copies, absence of
undefined-behaviour events. This file proves the share of the Producer phase (instructions 1403
to 2105, and the `bar.sync 0` at 1402 that enters it), in the shapes of the startup phase's
`Ref/Startup/Direct.lean`. Every theorem is about an operation whose issuing event is fired at
a followed state `Frame.stateAt (code L) X g k = some (some s)` of a thread of the load warp
that entered the phase (`Entered P L X g k0`, `k0 ≤ k`), and has the second alternative
`Left P L X g k` ("the thread has left the phase").

The phase touches memory in one way only (`touch_producer`, and `memTouches_producer` in the
vocabulary of `Execution.MemTouches`): the asynchronous loads of the tiles. A touched access is
one byte that the copy `tileLoad P L g tt i` of a tile `tt < T` and a position `i < 70` reads
(in global memory) or writes (in the shared window of the issuer's block). The phase has no
thread access, no `nc` read and no atomic: its other events are polls, arrivals and one
`bar.sync 0`.

* `memSpaces_producer`: field `memSpaces`.
* `sharedFrame_producer`: field `sharedFrame` (the destination of a load lies in the input
  buffers, bytes 32768 to 86912 of the window).
* `loadFill_producer`: field `loadFill` (every map of a tile load fills with zero and has
  bfloat16 or FP32 elements).
* `loadBounds_producer`: field `loadBounds` (only the loads of `v` and `beta` can select an
  element outside their tensor), from `tileLoad_bounds`.
* `globalReadFrame_producer`: field `globalReadFrame`, from `TileSource P L mem0`.
* `unionLoad_producer`: the field `load` of the protocol layer's `UnionFacts` for the loads of
  the phase, with the owner function `Owners.piece l = pieceOf ((l.addr - (L.sharedBase +
  32768)) % 18048)`.
* The control half of `loadNoUb` is `Exports.lean: noUb_producer`: an undefined-behaviour event
  at a followed state from the entry on belongs to a thread that has left the phase. The phase
  has no data instruction, so there is no data half.

`TileSource P L mem0` is the one fact not derived here: every global byte that a tile load reads
is allocated in the launch memory and is no byte of the output and no byte of the final state.
It is a property of the eight tensor maps, of the coordinates `coords P g tt i` and of the
precondition's layout of the inputs; the source side of the tensor loads is the work of the
`Ref/Source/` files. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.Kernels.FlashKdaFwd.Frame
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (loadBytes)

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **What an operation of the phase touches**: one byte that the load at a position `i < 70`
of a tile `tt < T` reads or writes. -/
@[expose]
def Touch (P : Params) (L : Launch) (g : Nat) (a : Acc) : Prop :=
  ∃ tt i, tt < tilesOf P g ∧ i < 70 ∧ a.size = 1 ∧ ∃ x y z,
    TensorCopy.readLoc (tileLoad P L g tt i) x y z = some a.loc ∨
      TensorCopy.writeLoc (tileLoad P L g tt i) x y z = some a.loc

/-- **The source footprint of the tile loads** (not derived in this file): every global byte
that the load at position `i` of a tile `tt` of a block reads is allocated in the launch memory
and is no output byte and no byte of the final state. -/
@[expose]
def TileSource (P : Params) (L : Launch) (mem0 : Mem0) : Prop :=
  ∀ g < L.threads, ∀ tt < tilesOf P g, ∀ i < 70, ∀ x y z l,
    TensorCopy.readLoc (tileLoad P L g tt i) x y z = some l →
      mem0 l ≠ none ∧ ¬ P.OutputByte l ∧ ¬ P.StateByte l

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
  (hg : g < L.threads) (hw : warp g = 4) {k0 k : Nat} (hen : Entered P L X g k0) (hk0 : k0 ≤ k)
include hpre hX hg hw hen hk0

/-- **What an event of the phase accesses or issues an access of.** -/
theorem touch_producer {e : Event} {a : Acc} {s : D} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (ha : AccessOf e a ∨ AsyncOf e a) :
    Touch P L g a ∨ Left P L X g k := by
  rcases event_at hpre hX hg hw hen hk0 he hσ with ⟨pos, hr, hl, hev, -⟩ | h
  · refine .inl ?_
    obtain ⟨pc, kd⟩ := e
    cases pos with
    | entry =>
      cases hev
      rcases ha with ha | ha <;> exact ha.elim
    | poll c u =>
      obtain ⟨ok, h⟩ := hev
      cases h
      rcases ha with ha | ha <;> exact ha.elim
    | arrive c u =>
      cases hev
      rcases ha with ha | ha <;> exact ha.elim
    | tail j =>
      obtain ⟨ok, h⟩ := hev
      cases h
      rcases ha with ha | ha <;> exact ha.elim
    | load c u i =>
      have hk := hev
      simp only [Ev, Event.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      obtain ⟨tt, j, htt, hj, -, -, hsp, -⟩ := issue_shape hr hl hev
      rcases ha with ha | ha
      · exact ha.elim
      · rw [hsp] at ha
        exact ⟨tt, j, htt, hj, ha⟩
  · exact .inr h

/-- **What a memory operation issued in the phase touches** (`Execution.MemTouches`: thread
accesses, `nc` reads and the stages of asynchronous operations, pending or performed). -/
theorem memTouches_producer {r : AsyncCopy.Ref} {a : Acc} {s : D} (hr : r.issuer = (g, k))
    (ht : X.MemTouches r a) (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    Touch P L g a ∨ Left P L X g k := by
  rcases ht with ⟨w, hi⟩ | ⟨i, bs, hri, pc, hnc⟩
  · obtain ⟨e, he, ha⟩ := Protocol.intent_issuer hi
    rw [hr] at he
    exact touch_producer hpre hX hg hw hen hk0 he hσ ha
  · subst hri
    have hi : i = (g, k) := hr
    subst hi
    exact touch_producer hpre hX hg hw hen hk0 hnc hσ (.inl rfl)

/-- **`DirectFacts.memSpaces` for the Producer phase.** -/
theorem memSpaces_producer {r : AsyncCopy.Ref} {a : Acc} {s : D} (hr : r.issuer = (g, k))
    (ht : X.MemTouches r a) (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (a.loc.space = .shared ∨ a.loc.space = .global) ∨ Left P L X g k := by
  rcases memTouches_producer hpre hX hg hw hen hk0 hr ht hσ with
    ⟨tt, i, -, -, -, x, y, z, h | h⟩ | h
  · exact .inl (.inr (Execution.tensor_readLoc_global h))
  · exact .inl (.inl (writeLoc_range h).1)
  · exact .inr h

/-- **`DirectFacts.sharedFrame` for the Producer phase**: a shared byte the phase touches is a
byte of an input buffer (bytes 32768 to 86912) of the window of the issuer's own block. -/
theorem sharedFrame_producer {r : AsyncCopy.Ref} {a : Acc} {s : D} (hr : r.issuer = (g, k))
    (ht : X.MemTouches r a) (hsh : a.loc.space = .shared)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (a.loc.cta = g / L.block ∧ P.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ P.sharedBase + 98304) ∨ Left P L X g k := by
  rcases memTouches_producer hpre hX hg hw hen hk0 hr ht hσ with
    ⟨tt, i, -, hi, hs, x, y, z, h | h⟩ | h
  · rw [Execution.tensor_readLoc_global h] at hsh
    cases hsh
  · obtain ⟨⟨-, hc, -, -⟩, hlo, hhi, -⟩ := tileLoad_writeLoc hpre hi h
    have h3 : tt % 3 < 3 := Nat.mod_lt _ (by decide)
    have hd := dstAbs_form i hi
    have hb : loadBytes i ≤ 512 := by
      unfold loadBytes
      split_ifs <;> decide
    refine .inl ⟨hc, ?_, ?_⟩
    · split_ifs at hd <;> omega
    · simp only [loadBytes] at hhi
      split_ifs at hd hhi <;> omega
  · exact .inr h

/-- **`DirectFacts.globalReadFrame` for the Producer phase**: a global byte the phase touches
(it writes none) is allocated and is no output byte and no byte of the final state. -/
theorem globalReadFrame_producer (hsrc : TileSource P L mem0) {r : AsyncCopy.Ref} {a : Acc}
    {l : Loc} {s : D} (hr : r.issuer = (g, k)) (ht : X.MemTouches r a) (hc : a.Covers l)
    (hgl : l.space = .global) (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (mem0 l ≠ none ∧ ¬ P.OutputByte l ∧ ¬ P.StateByte l) ∨ Left P L X g k := by
  rcases memTouches_producer hpre hX hg hw hen hk0 hr ht hσ with
    ⟨tt, i, htt, hi, hs, x, y, z, h | h⟩ | h
  · obtain rfl : a.loc = l := Protocol.covers_one hs hc
    exact .inl (hsrc g hg tt htt i hi x y z _ h)
  · have h1 := (writeLoc_range h).1
    rw [← hc.1, hgl] at h1
    cases h1
  · exact .inr h

/-- **`DirectFacts.loadFill` for the Producer phase**: the map of every tile load fills
out-of-bounds elements with zero and has bfloat16 or FP32 elements. -/
theorem loadFill_producer {pc al : Nat} {sp : TensorCopy.Spec} {s : D}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (sp.descriptor.fill = .zero ∧ sp.descriptor.format ≠ .f64) ∨ Left P L X g k := by
  rcases full_issue_producer hpre hX hg hw hen hk0 he hσ with
    ⟨tt, i, -, -, -, -, -, -, -, -, h1, h2, -⟩ | h
  · exact .inl ⟨h1, h2⟩
  · exact .inr h

/-- **`DirectFacts.loadBounds` for the Producer phase**: a tile load that selects an
out-of-bounds element through a large-class map is a load of the values `v` or of the gate
logits `beta`. -/
theorem loadBounds_producer {pc al : Nat} {sp : TensorCopy.Spec} {s : D}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (TensorHasOob sp.descriptor sp.origin sp.rows → sp.descriptor.allocationClass = .large →
      (sp.descriptor.base = P.valuesBase ∧ P.allocation 0 = .large) ∨
        (sp.descriptor.base = P.logitsBase ∧ P.allocation 1 = .large)) ∨ Left P L X g k := by
  rcases full_issue_producer hpre hX hg hw hen hk0 he hσ with ⟨tt, i, htt, hi, -, rfl, -⟩ | h
  · exact .inl (tileLoad_bounds hpre hg htt hi)
  · exact .inr h

/-- **`UnionFacts.load` for the Producer phase** (`Proof/Protocol/UnionClass.lean`): a byte of
the union region that a tensor load of the phase writes is of the class `tile` of the load's
stage, for every choice of owner functions whose `piece` is `pieceOf` of the byte's offset in
its input buffer. -/
theorem unionLoad_producer {O : Protocol.Owners}
    (hO : ∀ l : Loc, O.piece l = pieceOf ((l.addr - (L.sharedBase + 32768)) % 18048))
    {pc al x y z c : Nat} {sp : TensorCopy.Spec} {l : Loc} {s : D}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hwl : TensorCopy.writeLoc sp x y z = some l) (hu : Protocol.InUnion L c l) :
    Protocol.LoadClass L X O c g k sp l ∨ Left P L X g k := by
  rcases full_issue_producer hpre hX hg hw hen hk0 he hσ with
    ⟨tt, i, htt, hi, -, rfl, hm, -, hcnt, -, -, -, -, -, hbar, hpoll⟩ | h
  · obtain ⟨hin, -, -, hp⟩ := tileLoad_writeLoc hpre hi hwl
    obtain rfl : c = g / L.block := hu.2.1.symm.trans hin.2.1
    exact .inl (.tile (stage tt) hm hbar hin (by rw [hO, hp, hcnt]) hpoll)
  · exact .inr h

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end
end

section

public section

/-! # The Producer share of the progress contract

`Proof/Schedule/Defs.lean: RefProgress` is what the progress instance needs from the
reference layer about a followed state `d` of a thread and the counts over its earlier events.
This file proves the share of the Producer phase (a thread of the load warp between its
`bar.sync 0` at instruction 1402 and the one at 3113), in the pattern of the startup phase's
`Ref/Startup/Progress.lean`: the statements do not import the progress files; each is in the
terms the field unfolds to (the field is named in the docstring), for a state that satisfies the
phase invariant `Inv` or, where it matters, the exit condition `Out`.

* `site_pc`, `region_producer`, `kind_producer`: field `region` (a state of the phase is at an
  instruction from 1402 to 2105; the thread is of the load warp by hypothesis) and the
  vacuous cases of `collAt`, `tile_matrix`, `exitAt` (a state of the phase is at a barrier, a
  poll, an arrival or a tensor copy: never at an election, a shuffle, a matrix instruction or
  the exit).
* `tileOf`, `leftOf`: the tile index and the counted events left as functions of the STATE
  (its site and the register `%r1797`), for the contract's `Nums.tile` and `Nums.left`;
  `tileOf_eq`, `leftOf_eq`: they are the position's `tileAt` and `leftAt` of `Exports.lean`.
  `tilesOf_cta`: the tile count is the protocol layer's `ctaTiles P (g / L.block)`.
* `tile_producer`: fields `tile_le`, `tile_start`, `arrLoadFull`. `leftOf_dec`: field
  `left_dec`.
* `bar0_producer`, `bar0_out`: field `bar0` (`bar0Of d.site.pc` unfolded:
  `(bar0Pcs.filter (· < pc)).length`).
* `fires_ev`: the template-level form of the closed-form events: every event that a concrete
  state of the phase can fire is the event `Ev` of its position.
* `poll_producer`: field `poll` at the six poll sites: the polled mbarrier is `Bar.loadEmpty
  st` of the thread's block, the thread is the load leader, its successful polls of it are
  `uses 3 (tileOf P g s) st` (= `roundOf (.loadEmpty st)` of the tile index), the instruction
  is past 1402, and every wait event the state fires is on that mbarrier with the parity of
  those polls plus one (`Bar.delta = 1`). `pollStage_producer`: field `pollStage` is vacuous in
  the phase (such an event is on no "full" mbarrier).
* `barStep_producer`: field `barStep` for the one barrier of the phase (1402): sub-step 0, a
  later instruction, and the successor is a position of the load leader with tile index 0 or,
  for a lane other than lane 0, the exit state at 3113.
* `frame_producer`: every class of events that no event of the phase belongs to (`Untouched`)
  keeps its count from the entry to every state of the phase and to its exit. With `ev_kinds`
  (an event of the phase is a barrier arrival, a poll, an mbarrier arrival or a tensor load
  issue; `untouched_of_kinds`) and `ev_state_free` (it is no arrival on, no load completing on
  and no successful poll of the state mbarrier) this gives the fields `coll` (no warp
  collective in the phase: the count is the entry's, six for the load warp) and `arrState`
  (`state_counts_producer`: the counts on the state mbarrier are those at the entry).

`tile_end` is the convention at the exit state (instruction 3113), which belongs to the
epilogue. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar uses loadLeader bar0Before bar0Pcs)

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-! ### Where the states of the phase are -/

/-- The tensor-copy sites of the phase are at the instructions 1470 to 2067. -/
theorem copy_pc : ∀ j : Fin 258, 16 ≤ j.val → j.val < 226 →
    1402 < (Site.tensorCopy j).pc ∧ (Site.tensorCopy j).pc ≤ 2105 := by
  decide +kernel

/-- The poll sites of the phase (three of the loop, three of the tail) are at the instructions
1443 to 2103. -/
theorem wait_pc : ∀ j : Fin 10, 1 ≤ j.val → j.val < 7 →
    1402 < (Site.mbarWait j).pc ∧ (Site.mbarWait j).pc ≤ 2105 := by
  decide +kernel

/-- The arrival sites of the phase are at the instructions 1451 to 1877. -/
theorem arrive_pc : ∀ j : Fin 7, 1 ≤ j.val → j.val < 4 →
    1402 < (Site.mbarArrive j).pc ∧ (Site.mbarArrive j).pc ≤ 2105 := by
  decide +kernel

/-- **The instruction of a position**: 1402 at the entry, between 1403 and 2105 elsewhere. -/
theorem site_pc (pos : Pos) :
    (pos = .entry ∧ pos.site.pc = 1402) ∨
      (pos ≠ .entry ∧ 1402 < pos.site.pc ∧ pos.site.pc ≤ 2105) := by
  cases pos with
  | entry => exact .inl ⟨rfl, rfl⟩
  | poll c u =>
    have hc := c.isLt
    exact .inr ⟨by simp, wait_pc ⟨c.val + 1, by omega⟩ (by simp) (by simp only; omega)⟩
  | arrive c u =>
    have hc := c.isLt
    exact .inr ⟨by simp, arrive_pc ⟨c.val + 1, by omega⟩ (by simp) (by simp only; omega)⟩
  | load c u i =>
    have hc := c.isLt
    have hi := i.isLt
    exact .inr ⟨by simp, copy_pc ⟨16 + (70 * c.val + i.val), by omega⟩ (by simp) (by
      simp only; omega)⟩
  | tail j =>
    have hj := j.isLt
    exact .inr ⟨by simp, wait_pc ⟨j.val + 4, by omega⟩ (by simp) (by simp only; omega)⟩

/-- **Field `region`**: a state of the phase is at an instruction from 1402 to 2105. -/
theorem region_producer {k : Nat} {s : D} (hI : Inv P L X g k s) :
    1402 ≤ s.site.pc ∧ s.site.pc ≤ 2105 := by
  obtain ⟨pos, hr, -⟩ := hI
  rw [hr.site]
  rcases site_pc pos with ⟨-, h⟩ | ⟨-, h1, h2⟩ <;> omega

/-- **The kind of site of a state of the phase**: a barrier, a poll, an arrival or a tensor
copy (so the fields `collAt`, `tile_matrix` and `exitAt` are vacuous in the phase). -/
theorem kind_producer {k : Nat} {s : D} (hI : Inv P L X g k s) :
    (∃ j, s.site = .bar j) ∨ (∃ j, s.site = .mbarWait j) ∨ (∃ j, s.site = .mbarArrive j) ∨
      ∃ j, s.site = .tensorCopy j := by
  obtain ⟨pos, hr, -⟩ := hI
  rw [hr.site]
  cases pos with
  | entry => exact .inl ⟨_, rfl⟩
  | poll c u => exact .inr (.inl ⟨_, rfl⟩)
  | arrive c u => exact .inr (.inr (.inl ⟨_, rfl⟩))
  | load c u i => exact .inr (.inr (.inr ⟨_, rfl⟩))
  | tail j => exact .inr (.inl ⟨_, rfl⟩)

/-! ### The tile index and the events left, read off a state

`Exports.lean` gives the tile index `tileAt P g pos` and the counted events left
`leftAt P g pos` as functions of the ghost position. The progress contract wants them as
functions of the state (`Nums.tile`, `Nums.left`); `tileOf` and `leftOf` read them off the site
and one register, and agree with the position's at every state of the phase. -/

/-- The tile count of the thread's block, in the protocol layer's terms (the right-hand side is
`Protocol.ctaTiles P (g / L.block)` unfolded). -/
theorem tilesOf_cta (hpre : Pre P L mem0) (g : Nat) :
    tilesOf P g = tiles (P.length (g / L.block % P.sequences)) := by
  simp only [tilesOf, seqOf, hpre.block]

/-- The base index of the unrolled tile loop, read off a state: register `%r1797` (the loop
counter that both copies of the unrolled loop and the remainder keep). -/
@[expose]
def baseOf (d : D) : Nat := (d.w 2103).toNat

/-- **The tile index of a state of the phase, read off the state**: at a site of the tile loop
the base index, plus one in the second copy of the unrolled loop (the poll at 1650, the arrival
at 1658, the tensor copies 86 to 155); the tile count at the three polls of the tail; 0 at the
barrier. -/
@[expose]
def tileOf (P : Params) (g : Nat) (d : D) : Nat :=
  match d.site with
  | .mbarWait j => if j.val < 4 then baseOf d + (if j.val = 2 then 1 else 0) else tilesOf P g
  | .mbarArrive j => baseOf d + (if j.val = 2 then 1 else 0)
  | .tensorCopy j => baseOf d + (if (j.val - 16) / 70 = 1 then 1 else 0)
  | _ => 0

/-- **The counted events left in the phase, read off a state** (`leftAt` in the terms of the
site): 72 per tile from the poll on and the three polls of the tail; at the barrier also the
barrier's own event, and nothing else for a lane other than the leader. -/
@[expose]
def leftOf (P : Params) (g : Nat) (d : D) : Nat :=
  match d.site with
  | .mbarWait j => if j.val < 4 then 72 * (tilesOf P g - tileOf P g d) + 3 else 7 - j.val
  | .mbarArrive _ => 72 * (tilesOf P g - tileOf P g d) + 2
  | .tensorCopy j => 72 * (tilesOf P g - tileOf P g d) + 1 - (j.val - 16) % 70
  | _ => if tid g = 128 then 72 * tilesOf P g + 4 else 1

/-- At a position of the tile loop the register `%r1797` holds the base index. -/
theorem base_eq (hpre : Pre P L mem0) {pos : Pos} {d : D} (hr : RefAt P g pos d) :
    (∀ c u, pos = .poll c u → baseOf d = u) ∧ (∀ c u, pos = .arrive c u → baseOf d = u) ∧
      ∀ c u i, pos = .load c u i → baseOf d = u := by
  obtain ⟨h1, h2, h3⟩ := tile_lt hr
  have hT := tiles_lt hpre g
  have hle : ∀ (c : Fin 3) (u : Nat), tile c u < tilesOf P g → u < 2 ^ 64 := by
    intro c u h
    simp only [tile] at h
    split_ifs at h <;> omega
  have h := hr.pos
  refine ⟨?_, ?_, ?_⟩
  · rintro c u rfl
    simp only [AtPos] at h
    have hw : d.w 2103 = W u := by
      fin_cases c <;> simp only [finVal, Loop, Rem] at h <;> simp only [h]
    rw [baseOf, hw, toNat_W (hle c u (h1 c u rfl))]
  · rintro c u rfl
    simp only [AtPos] at h
    have hw : d.w 2103 = W u := by
      fin_cases c <;> simp only [finVal, Loop, Rem] at h <;> simp only [h]
    rw [baseOf, hw, toNat_W (hle c u (h2 c u rfl))]
  · rintro c u i rfl
    simp only [AtPos] at h
    have hw : d.w 2103 = W u := by
      fin_cases c <;> simp only [finVal, Loop, Rem] at h <;> simp only [h]
    rw [baseOf, hw, toNat_W (hle c u (h3 c u i rfl))]

/-- **The tile index read off a state of the phase is the tile index of its position.** -/
theorem tileOf_eq (hpre : Pre P L mem0) {pos : Pos} {d : D} (hr : RefAt P g pos d) :
    tileOf P g d = tileAt P g pos := by
  obtain ⟨hb1, hb2, hb3⟩ := base_eq hpre hr
  have hs := hr.site
  cases pos with
  | entry => simp only [tileOf, hs, Pos.site, tileAt]
  | poll c u =>
    simp only [tileOf, hs, Pos.site, hb1 c u rfl, tileAt, tile]
    fin_cases c <;> simp
  | arrive c u =>
    simp only [tileOf, hs, Pos.site, hb2 c u rfl, tileAt, tile]
    fin_cases c <;> simp
  | load c u i =>
    have hi := i.isLt
    simp only [tileOf, hs, Pos.site, hb3 c u i rfl, tileAt, tile]
    rw [show (16 + (70 * c.val + i.val) - 16) / 70 = c.val by omega]
    split_ifs <;> omega
  | tail j =>
    have hj := j.isLt
    simp only [tileOf, hs, Pos.site, tileAt]
    split_ifs <;> first | rfl | omega

/-- **The counted events left read off a state of the phase are those of its position.** -/
theorem leftOf_eq (hpre : Pre P L mem0) {pos : Pos} {d : D} (hr : RefAt P g pos d) :
    leftOf P g d = leftAt P g pos := by
  have ht := tileOf_eq hpre hr
  have hs := hr.site
  cases pos with
  | entry => simp only [leftOf, hs, Pos.site, leftAt]
  | poll c u =>
    have hc := c.isLt
    simp only [leftOf, hs, Pos.site, ht, tileAt, leftAt]
    split_ifs <;> first | rfl | omega
  | arrive c u => simp only [leftOf, hs, Pos.site, ht, tileAt, leftAt]
  | load c u i =>
    have hi := i.isLt
    simp only [leftOf, hs, Pos.site, ht, tileAt, leftAt]
    rw [show (16 + (70 * c.val + i.val) - 16) % 70 = i.val by omega]
  | tail j =>
    have hj := j.isLt
    simp only [leftOf, hs, Pos.site, leftAt]
    split_ifs <;> omega

/-- **Fields `tile_le`, `tile_start` and `arrLoadFull`** at a state of the phase, with the tile
index read off the state: it is at most the tile count; it is 0 at the barrier (instruction
1402); and the thread has made one arrival on and issued 70 loads completing on the "full"
mbarrier of a stage for every earlier tile of that stage. -/
theorem tile_producer (hpre : Pre P L mem0) {k : Nat} {s : D} (hI : Inv P L X g k s) :
    tileOf P g s ≤ tilesOf P g ∧ (s.site.pc ≤ 1402 → tileOf P g s = 0) ∧ ∀ st : Fin 3,
      uses 3 (tileOf P g s) st.val ≤
          arrivals ((Bar.loadFull st).loc L (g / L.block)) ((X.tr g).take k) ∧
        70 * uses 3 (tileOf P g s) st.val ≤
          ((X.tr g).take k).countP (issuesTo ((Bar.loadFull st).loc L (g / L.block))) := by
  obtain ⟨pos, hr, hl⟩ := hI
  rw [tileOf_eq hpre hr]
  refine ⟨tileAt_le hr, fun hpc => ?_, fun st => counts_at hr hl st⟩
  rw [hr.site] at hpc
  rcases site_pc pos with ⟨rfl, -⟩ | ⟨-, h, -⟩
  · rfl
  · omega

/-- **Field `left_dec`** for a step of the phase, with the counted events left read off the
states: the successor is a state of the phase with one event less left when the event counts
(every event but a failed poll), or it is the exit state and the event was the last one left. -/
theorem leftOf_dec (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) (hw : warp g = 4) {k : Nat} {s s' : D} {e : Event}
    (he : X.get (g, k) = some e) (hσ : Frame.stateAt (code L) X g k = some (some s))
    (hI : Inv P L X g k s) (hn : Thread.next L g s e = some (some s')) :
    (Inv P L X g (k + 1) s' ∧ leftOf P g s' + (if e.counts then 1 else 0) = leftOf P g s) ∨
      (Out P L X g (k + 1) s' ∧ (if e.counts then 1 else 0) = leftOf P g s) := by
  obtain ⟨pos, w, p, x, rfl, hr, hl, hev, d', hd', hsucc⟩ :=
    producer_good hpre hX hg hw he hσ hI
  rw [hd'] at hn
  obtain rfl := Option.some.inj (Option.some.inj hn)
  have h1 := left_led hr
  have h2 := ledEv_counted L (g / L.block) hev
  rw [leftOf_eq hpre hr]
  rcases hsucc with ⟨pos', hr', hl'⟩ | ⟨hE, hl'⟩
  · have h3 := left_led hr'
    rw [hl'] at h3
    simp only [Led.counted, Led.add_def] at h1 h2 h3
    refine .inl ⟨⟨pos', hr', by rw [ledOf_succ he, hl, hl']⟩, ?_⟩
    rw [leftOf_eq hpre hr']
    omega
  · have h3 := exit_counted P g
    rw [hl'] at h3
    simp only [Led.counted, Led.add_def] at h1 h2 h3
    exact .inr ⟨⟨hE, by rw [ledOf_succ he, hl, hl']⟩, by omega⟩

/-! ### Field `bar0` -/

/-- Six `bar.sync 0` instructions lie below an instruction from 1403 to 3113. -/
theorem bar0_mid {pc : Nat} (h1 : 1402 < pc) (h2 : pc ≤ 3113) :
    (bar0Pcs.filter (· < pc)).length = 6 := by
  have e1 : decide (85 < pc) = true := decide_eq_true (by omega)
  have e2 : decide (110 < pc) = true := decide_eq_true (by omega)
  have e3 : decide (379 < pc) = true := decide_eq_true (by omega)
  have e4 : decide (620 < pc) = true := decide_eq_true (by omega)
  have e5 : decide (621 < pc) = true := decide_eq_true (by omega)
  have e6 : decide (1402 < pc) = true := decide_eq_true (by omega)
  have e7 : decide (3113 < pc) = false := decide_eq_false (by omega)
  have e8 : decide (3775 < pc) = false := decide_eq_false (by omega)
  have e9 : decide (3834 < pc) = false := decide_eq_false (by omega)
  simp [bar0Pcs, List.filter, e1, e2, e3, e4, e5, e6, e7, e8, e9]

/-- **The `bar.sync 0` count of a position** is the number of `bar.sync 0` instructions below
the position's instruction. -/
theorem led_bar0 (P : Params) (g : Nat) (pos : Pos) :
    (led P g pos).bars = (bar0Pcs.filter (· < pos.site.pc)).length := by
  rcases site_pc pos with ⟨rfl, -⟩ | ⟨hne, h1, h2⟩
  · rfl
  · rw [bar0_mid h1 (by omega)]
    cases pos with
    | entry => exact absurd rfl hne
    | poll c u => rfl
    | arrive c u => rfl
    | load c u i => rfl
    | tail j => rfl

/-- **Field `bar0`** at a state of the phase. -/
theorem bar0_producer {k : Nat} {s : D} (hI : Inv P L X g k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) = (bar0Pcs.filter (· < s.site.pc)).length := by
  obtain ⟨pos, hr, hl⟩ := hI
  rw [hr.site, ← led_bar0 P g pos, ← hl]
  rfl

/-- **Field `bar0`** at the exit of the phase. -/
theorem bar0_out {k : Nat} {s : D} (ho : Out P L X g k s) :
    ((X.tr g).take k).countP (Execution.isBarId 0) = (bar0Pcs.filter (· < s.site.pc)).length := by
  obtain ⟨he, hl⟩ := ho
  have h6 : (ledExit P g).bars = 6 := by
    unfold ledExit
    split_ifs <;> rfl
  rw [he.site, show ((X.tr g).take k).countP (Execution.isBarId 0) = (ledExit P g).bars from
    congrArg Led.bars hl, h6]
  rfl

/-! ### The events a state can fire -/

/-- **Every event that a concrete state of the phase can fire is the closed-form event of its
position** (the template-level form of `event_at`: no trace is involved). -/
theorem fires_ev (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warp g = 4) {pos : Pos}
    {s : D} (hr : RefAt P g pos s) {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L g).AtD s t) (hc : kernel.code[s.site.pc]? = some ins)
    (hf : Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) : Ev P L g pos e := by
  obtain ⟨site, w, p, x⟩ := s
  obtain rfl : site = pos.site := hr.site
  exact (good_at hpre hg hw pos hr hat hc hf).1

/-- An event of the phase is a barrier arrival, a poll, an mbarrier arrival or a tensor load
issue (so: no warp collective, no matrix event, no memory access, no exit). -/
theorem ev_kinds {pos : Pos} {e : Event} (h : Ev P L g pos e) :
    (∃ id cnt m, e.kind = .bar id cnt m) ∨ (∃ l q ok acq sc, e.kind = .wait l q ok acq sc) ∨
      (∃ l tx n rel sc, e.kind = .arrive l tx n rel sc) ∨ ∃ a sp, e.kind = .tensorIssue a sp := by
  cases pos with
  | entry => rw [show e = _ from h]; exact .inl ⟨_, _, _, rfl⟩
  | poll c u => obtain ⟨ok, rfl⟩ := h; exact .inr (.inl ⟨_, _, _, _, _, rfl⟩)
  | arrive c u => rw [show e = _ from h]; exact .inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))
  | load c u i => rw [show e = _ from h]; exact .inr (.inr (.inr ⟨_, _, rfl⟩))
  | tail j => obtain ⟨ok, rfl⟩ := h; exact .inr (.inl ⟨_, _, _, _, _, rfl⟩)

/-- An event of the phase is no arrival on, no load completing on and no successful poll of
the state mbarrier of the thread's block. -/
theorem ev_state_free (hpre : Pre P L mem0) {pos : Pos} {e : Event} (h : Ev P L g pos e) :
    arrivesOn (Bar.state.loc L (g / L.block)) e = false ∧
      issuesTo (Bar.state.loc L (g / L.block)) e = false ∧
      okPoll (Bar.state.loc L (g / L.block)) e = false := by
  have hne : ∀ st : Fin 3, emptyLoc L (g / L.block) st ≠ Bar.state.loc L (g / L.block) :=
    fun st h => by cases (Bar.loc_inj h).1
  have hnf : ∀ st : Fin 3, fullLoc L (g / L.block) st ≠ Bar.state.loc L (g / L.block) :=
    fun st h => by cases (Bar.loc_inj h).1
  cases pos with
  | entry => rw [show e = _ from h]; exact ⟨rfl, rfl, rfl⟩
  | poll c u =>
    obtain ⟨ok, rfl⟩ := h
    refine ⟨rfl, rfl, ?_⟩
    cases ok
    · rfl
    · simp [okPoll, sourceWaitSuccess, hne]
  | arrive c u =>
    rw [show e = _ from h]
    refine ⟨?_, rfl, rfl⟩
    simp [arrivesOn, sourceArrive, hnf]
  | load c u i =>
    rw [show e = _ from h]
    refine ⟨rfl, ?_, rfl⟩
    simp [issuesTo, tileLoad, fullLoc_eq hpre, hnf]
  | tail j =>
    obtain ⟨ok, rfl⟩ := h
    refine ⟨rfl, rfl, ?_⟩
    cases ok
    · rfl
    · simp [okPoll, sourceWaitSuccess, hne]

/-! ### Field `poll` -/

/-- **Field `poll`** at a poll state of the phase: the polled mbarrier is the "empty" mbarrier
of a stage `st` of the thread's block; the thread is the load leader; its successful polls of
that mbarrier so far are one per earlier tile of the stage (`roundOf (.loadEmpty st)` of the
tile index read off the state); the instruction is past 1402; and every wait event the state
can fire is on that mbarrier, with the parity of those polls plus one. -/
theorem poll_producer (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warp g = 4) {k : Nat}
    {s : D} (hI : Inv P L X g k s) (hpoll : ∃ j, s.site = .mbarWait j) :
    ∃ st : Fin 3, g = loadLeader L (g / L.block) ∧
      okPolls ((Bar.loadEmpty st).loc L (g / L.block)) ((X.tr g).take k) =
        uses 3 (tileOf P g s) st.val ∧ 1402 < s.site.pc ∧
      ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
        (code L g).AtD s t → kernel.code[s.site.pc]? = some ins →
        Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o →
        ∀ l q ok acq sc, e.kind = .wait l q ok acq sc →
          l = (Bar.loadEmpty st).loc L (g / L.block) ∧
            q % 2 = (okPolls l ((X.tr g).take k) + 1) % 2 := by
  obtain ⟨pos, hr, hl⟩ := hI
  obtain ⟨j, hj⟩ := hpoll
  have hne : pos ≠ .entry := by
    rintro rfl
    rw [hr.site] at hj
    cases hj
  have ht := lead_of hr hne
  have hpc : 1402 < s.site.pc := by
    rw [hr.site]
    rcases site_pc pos with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact absurd h hne
    · exact h
  -- the stage and the count, by position
  have key : ∃ tt, (∀ e, Ev P L g pos e → ∃ pc ok, e = ⟨pc,
      .wait (emptyLoc L (g / L.block) (stage tt)) (par tt) ok true .cta⟩) ∧
      okPolls (emptyLoc L (g / L.block) (stage tt)) ((X.tr g).take k) = tt / 3 ∧
      okPolls (emptyLoc L (g / L.block) (stage tt)) ((X.tr g).take k) =
        uses 3 (tileAt P g pos) (stage tt).val := by
    cases pos with
    | entry => exact absurd rfl hne
    | arrive c u => rw [hr.site] at hj; cases hj
    | load c u i => rw [hr.site] at hj; cases hj
    | poll c u =>
      have h3 : tile c u % 3 < 3 := Nat.mod_lt _ (by decide)
      refine ⟨tile c u, fun e he => ?_, ?_, ?_⟩
      · obtain ⟨ok, rfl⟩ := he
        exact ⟨_, ok, rfl⟩
      · rw [led_e hl]; simp only [stage]; omega
      · rw [led_e hl]; rfl
    | tail j' =>
      have h3 : (tilesOf P g + j'.val) % 3 < 3 := Nat.mod_lt _ (by decide)
      have hj' := j'.isLt
      refine ⟨tilesOf P g + j'.val, fun e he => ?_, ?_, ?_⟩
      · obtain ⟨ok, rfl⟩ := he
        exact ⟨_, ok, rfl⟩
      · rw [led_e hl]; simp only [stage]; omega
      · rw [led_e hl]; simp only [stage, tileAt, uses_eq]; omega
  obtain ⟨tt, hev, hp, hu⟩ := key
  refine ⟨stage tt, leader_eq hpre ht, by rw [tileOf_eq hpre hr]; exact hu, hpc, ?_⟩
  intro t ins e o hat hc hf l q ok acq sc hk
  obtain ⟨pc, ok', rfl⟩ := hev e (fires_ev hpre hg hw hr hat hc hf)
  cases hk
  refine ⟨rfl, ?_⟩
  rw [show okPolls ((Bar.loadEmpty (stage tt)).loc L (g / L.block)) ((X.tr g).take k) = tt / 3
    from hp]
  simp only [par]
  omega

/-- **Field `pollStage`** is vacuous in the phase: a wait event that a poll state of the phase
fires is on an "empty" mbarrier of the load pipeline, hence on no "full" mbarrier of the load
or of the store pipeline. -/
theorem pollStage_producer (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warp g = 4)
    {k : Nat} {s : D} (hI : Inv P L X g k s) (hpoll : ∃ j, s.site = .mbarWait j)
    {t : TState} {ins : Instr} {e : Event} {o : Option TState} (hat : (code L g).AtD s t)
    (hc : kernel.code[s.site.pc]? = some ins)
    (hf : Fires s.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) {l : Loc} {q : Nat}
    {ok acq : Bool} {sc : MbarScope} (hk : e.kind = .wait l q ok acq sc) :
    (∀ st : Fin 3, l ≠ (Bar.loadFull st).loc L (g / L.block)) ∧
      ∀ ot : Fin 2, l ≠ (Bar.storeFull ot).loc L (g / L.block) := by
  obtain ⟨st, -, -, -, hfire⟩ := poll_producer hpre hg hw hI hpoll
  obtain ⟨rfl, -⟩ := hfire hat hc hf l q ok acq sc hk
  exact ⟨fun st' h => (by cases (Bar.loc_inj h).1), fun ot h => (by cases (Bar.loc_inj h).1)⟩

/-! ### Field `barStep` -/

/-- A position whose ledger is the entry's plus one `bar.sync 0` has tile index 0. -/
theorem tile_of_led {pos : Pos} (h : led P g pos = led P g .entry + dBar) :
    tileAt P g pos = 0 := by
  have hb : (led P g pos).polls = 1 := by rw [h]; rfl
  cases pos with
  | entry =>
    have : (led P g .entry).bars = (led P g .entry + dBar).bars := congrArg Led.bars h
    simp [led, ledEntry, dBar, Led.add_def] at this
  | poll c u => simp only [led, ledAt] at hb; simp only [tileAt]; omega
  | arrive c u => simp only [led, ledAt] at hb; omega
  | load c u i => simp only [led, ledAt] at hb; omega
  | tail j => simp only [led, ledAt] at hb; simp only [tileAt]; omega

/-- **Field `barStep`** for the barrier of the phase: a barrier event at a state of the phase
is fired at the entry (instruction 1402, sub-step 0, tile index 0). The successor is at a later
instruction; it is a position of the load leader with tile index 0, or, for a lane other than
lane 0, the exit state at instruction 3113 (where the tile index is the tile count: the field's
"not smaller"). -/
theorem barStep_producer (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hg : g < L.threads) (hw : warp g = 4)
    {k pc id : Nat} {cnt : Option Nat} {m : BarMode} {s s' : D}
    (he : X.get (g, k) = some ⟨pc, .bar id cnt m⟩)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) (hI : Inv P L X g k s)
    (hn : Thread.next L g s ⟨pc, .bar id cnt m⟩ = some (some s')) :
    s.site.pc = 1402 ∧ s.site.sub = 0 ∧ s.site.pc < s'.site.pc ∧
      ((∃ pos', RefAt P g pos' s' ∧ tileAt P g pos' = 0) ∨ (tid g ≠ 128 ∧ Exit P g s')) := by
  obtain ⟨pos, w, p, x, rfl, hr, hl, hev, d', hd', hsucc⟩ :=
    producer_good hpre hX hg hw he hσ hI
  rw [hd'] at hn
  obtain rfl := Option.some.inj (Option.some.inj hn)
  obtain ⟨rfl, -⟩ := bar_shape hl hev
  have hdelta : ledEv L (g / L.block) ⟨pc, .bar id cnt m⟩ = dBar := by
    rw [show (⟨pc, .bar id cnt m⟩ : Event) = _ from hev]
    rfl
  rw [hdelta] at hsucc
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rcases hsucc with ⟨pos', hr', hl'⟩ | ⟨hE, -⟩
    · rw [hr'.site]
      rcases site_pc pos' with ⟨rfl, -⟩ | ⟨-, h, -⟩
      · have : (led P g .entry).bars = (led P g .entry + dBar).bars := congrArg Led.bars hl'
        simp [led, ledEntry, dBar, Led.add_def] at this
      · exact h
    · rw [hE.site]
      show (Site.bar 5).pc < (Site.bar 7).pc
      decide
  · rcases hsucc with ⟨pos', hr', hl'⟩ | ⟨hE, hl'⟩
    · exact .inl ⟨pos', hr', tile_of_led hl'⟩
    · refine .inr ⟨fun ht => ?_, hE⟩
      have : (ledExit P g).polls = (led P g .entry + dBar).polls := congrArg Led.polls hl'
      simp [ledExit, ht, ledAt, led, ledEntry, dBar, Led.add_def] at this

/-! ### Classes of events the phase does not touch -/

/-- A class of events that no event of the phase belongs to. -/
@[expose]
def Untouched (P : Params) (L : Launch) (g : Nat) (c : Event → Bool) : Prop :=
  ∀ pos e, Ev P L g pos e → c e = false

/-- A class that holds no barrier arrival, no poll, no mbarrier arrival and no tensor load issue
(the warp collectives, the matrix events, the memory accesses, the exit) is one that no event of
the phase belongs to. -/
theorem untouched_of_kinds {c : Event → Bool}
    (hc : ∀ e : Event, ((∃ id cnt m, e.kind = .bar id cnt m) ∨
      (∃ l q ok acq sc, e.kind = .wait l q ok acq sc) ∨
      (∃ l tx n rel sc, e.kind = .arrive l tx n rel sc) ∨ ∃ a sp, e.kind = .tensorIssue a sp) →
      c e = false) : Untouched P L g c :=
  fun _ e h => hc e (ev_kinds h)

/-- **A class of events that no event of the phase belongs to keeps its count through the
phase**: from the entry before event `k0`, at every later state of the phase, and at its exit,
the count of every such class over the thread's earlier events is the count at the entry. -/
theorem frame_producer (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hg : g < L.threads) (hw : warp g = 4) {k0 k : Nat} (hen : Entered P L X g k0)
    (hk0 : k0 ≤ k) {s : D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    (Inv P L X g k s ∧ ∀ c, Untouched P L g c →
        ((X.tr g).take k).countP c = ((X.tr g).take k0).countP c) ∨
      ∃ j ≤ k, ∃ s1, Frame.stateAt (code L) X g j = some (some s1) ∧ Out P L X g j s1 ∧
        ∀ c, Untouched P L g c → ((X.tr g).take j).countP c = ((X.tr g).take k0).countP c := by
  obtain ⟨s0, h0, hE⟩ := hen.state
  have hI0 : Inv P L X g k0 s0 :=
    ⟨.entry, ⟨hE.site, hE.tid, hE.p85, hE.p86, hE.p87, hE.p88, hE.scan, hE.elected⟩, hen.led⟩
  refine phase_from (C := code L) (machineSound hpre) hX
    (fun k s => Inv P L X g k s ∧ ∀ c, Untouched P L g c →
      ((X.tr g).take k).countP c = ((X.tr g).take k0).countP c)
    (fun j s1 => Out P L X g j s1 ∧ ∀ c, Untouched P L g c →
      ((X.tr g).take j).countP c = ((X.tr g).take k0).countP c)
    h0 ⟨hI0, fun _ _ => rfl⟩ ?_ k s hk0 hk hσ
  intro k e s s' t ins o he hσ hI _ _ _ _ hn
  obtain ⟨hI, hcnt⟩ := hI
  obtain ⟨pos, w, p, x, rfl, hr, hl, hev, -⟩ := producer_good hpre hX hg hw he hσ hI
  have hcount : ∀ c, Untouched P L g c →
      ((X.tr g).take (k + 1)).countP c = ((X.tr g).take k0).countP c := by
    intro c hc
    rw [count_snoc c he, hc pos e hev, hcnt c hc]
    rfl
  rcases inv_step hpre hX hg hw he hσ hI hn with h | h
  · exact .inl ⟨h, hcount⟩
  · exact .inr ⟨h, hcount⟩

/-- **Field `coll` and field `arrState` through the phase**: at every state of the phase, or at
the exit that the thread took at or before it, the events of a class that the phase does not
touch are those at the entry; the arrivals on, the loads completing on and the successful polls
of the state mbarrier of the thread's block are such classes (`ev_state_free`), and so is every
class of warp collectives, matrix events and memory accesses (`ev_kinds`). -/
theorem state_counts_producer (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hg : g < L.threads) (hw : warp g = 4)
    {k0 k : Nat} (hen : Entered P L X g k0) (hk0 : k0 ≤ k) {s : D} (hk : k < (X.tr g).length)
    (hσ : Frame.stateAt (code L) X g k = some (some s)) :
    ∃ j ≤ k, (j = k ∨ ∃ s1, Frame.stateAt (code L) X g j = some (some s1) ∧ Out P L X g j s1) ∧
      arrivals (Bar.state.loc L (g / L.block)) ((X.tr g).take j) =
        arrivals (Bar.state.loc L (g / L.block)) ((X.tr g).take k0) ∧
      ((X.tr g).take j).countP (issuesTo (Bar.state.loc L (g / L.block))) =
        ((X.tr g).take k0).countP (issuesTo (Bar.state.loc L (g / L.block))) ∧
      okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take j) =
        okPolls (Bar.state.loc L (g / L.block)) ((X.tr g).take k0) := by
  have ha : Untouched P L g (arrivesOn (Bar.state.loc L (g / L.block))) :=
    fun pos e h => (ev_state_free hpre h).1
  have hi : Untouched P L g (issuesTo (Bar.state.loc L (g / L.block))) :=
    fun pos e h => (ev_state_free hpre h).2.1
  have hp : Untouched P L g (okPoll (Bar.state.loc L (g / L.block))) :=
    fun pos e h => (ev_state_free hpre h).2.2
  rcases frame_producer hpre hX hg hw hen hk0 hk hσ with ⟨-, h⟩ | ⟨j, hj, s1, hs1, ho, h⟩
  · exact ⟨k, le_rfl, .inl rfl, h _ ha, h _ hi, h _ hp⟩
  · exact ⟨j, hj, .inr ⟨s1, hs1, ho⟩, h _ ha, h _ hi, h _ hp⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end
end

end
