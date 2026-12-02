-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Data.Shard0Code
public import Kernels.TmlFa4Fwd.Data.Shard1Code
public import Kernels.TmlFa4Fwd.Data.Shard3Code
public import Kernels.TmlFa4Fwd.Data.Shard4Code
public import Kernels.TmlFa4Fwd.Data.Shard5Code
public import Kernels.TmlFa4Fwd.Data.Shard6Code
public import Lemmas.V5.Cert.ShardLookup
import Tactics.KernelRfl

public section

/-! Instruction lookup by decoded 32-instruction chunks.

The chunked lookup is equal to the certified shard lookup. Closed checks can index a chunk
before indexing its instructions, which keeps their reductions short.
-/

namespace PTX.Kernels.TmlFa4Fwd.Proof.CodeLookup
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Cert

/-- Indexed lookup in full chunks followed by the final (possibly partial) chunk. -/
@[expose] def chunkInstr {α : Type} (chunks : List (List α)) (tail : List α) (i : Nat) : Option α :=
  match chunks[i / 32]? with
  | some chunk => chunk[i % 32]?
  | none => tail[i - chunks.length * 32]?

private theorem chunkInstr_eq {α : Type} (chunks : List (List α)) (tail : List α)
    (h : ∀ chunk ∈ chunks, chunk.length = 32) (i : Nat) :
    chunkInstr chunks tail i = (chunks.flatten ++ tail)[i]? := by
  induction chunks generalizing i with
  | nil => simp [chunkInstr]
  | cons chunk chunks ih =>
    have hlen := h chunk (by simp)
    have hrest : ∀ c ∈ chunks, (c : List α).length = 32 :=
      fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [List.flatten_cons, List.append_assoc]
    by_cases hi : i < 32
    · rw [List.getElem?_append_left (by omega)]
      simp [chunkInstr, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · have hdiv : i / 32 = (i - 32) / 32 + 1 := by omega
      have hmod : i % 32 = (i - 32) % 32 := by omega
      have htail : i - (chunks.length + 1) * 32 = i - 32 - chunks.length * 32 := by omega
      rw [List.getElem?_append_right (by omega), hlen]
      simpa [chunkInstr, List.length_cons, hdiv, hmod, htail] using ih hrest (i - 32)

/-- Chunked shard lookup preserves its out-of-range behavior. -/
@[expose] def atPc (chunks : List (List Instr)) (tail : List Instr) (base pc : Nat) :
    Option Instr :=
  if base ≤ pc then chunkInstr chunks tail (pc - base) else none

private theorem atPc_eq (chunks : List (List Instr)) (tail : List Instr) {base pc : Nat}
    (h : ∀ chunk ∈ chunks, chunk.length = 32) :
    atPc chunks tail base pc = shardInstr (chunks.flatten ++ tail) base pc := by
  simp only [atPc, shardInstr]
  split
  · exact chunkInstr_eq _ _ h _
  · rfl

@[expose] def chunks0 : List (List Instr) :=
  [Decoded.code0, Decoded.code1, Decoded.code2, Decoded.code3, Decoded.code4]

abbrev shard0Instr : Nat → Option Instr := atPc chunks0 Decoded.code5 Shard0.basePc

theorem shard0Instr_eq (pc : Nat) :
    shard0Instr pc = shardInstr Shard0.shardCode Shard0.basePc pc := by
  have hlen : ∀ c ∈ chunks0, (c : List Instr).length = 32 := by
    have h : chunks0.all (fun c => c.length == 32) = true := by decide +kernel
    exact fun c hc => beq_iff_eq.mp (List.all_eq_true.mp h c hc)
  have hcode : chunks0.flatten ++ Decoded.code5 = Shard0.shardCode := by kernel_rfl
  rw [shard0Instr, atPc_eq _ _ hlen, hcode]

@[expose] def chunks1 : List (List Instr) :=
  [Decoded.code6, Decoded.code7, Decoded.code8, Decoded.code9, Decoded.code10, Decoded.code11,
   Decoded.code12, Decoded.code13, Decoded.code14, Decoded.code15, Decoded.code16,
   Decoded.code17, Decoded.code18, Decoded.code19, Decoded.code20, Decoded.code21,
   Decoded.code22, Decoded.code23, Decoded.code24, Decoded.code25, Decoded.code26,
   Decoded.code27, Decoded.code28, Decoded.code29, Decoded.code30, Decoded.code31,
   Decoded.code32, Decoded.code33, Decoded.code34, Decoded.code35, Decoded.code36,
   Decoded.code37, Decoded.code38, Decoded.code39, Decoded.code40, Decoded.code41,
   Decoded.code42, Decoded.code43, Decoded.code44, Decoded.code45, Decoded.code46,
   Decoded.code47, Decoded.code48, Decoded.code49, Decoded.code50, Decoded.code51,
   Decoded.code52, Decoded.code53, Decoded.code54, Decoded.code55, Decoded.code56,
   Decoded.code57, Decoded.code58]

abbrev shard1Instr : Nat → Option Instr := atPc chunks1 Decoded.code59 Shard1.basePc

theorem shard1Instr_eq (pc : Nat) :
    shard1Instr pc = shardInstr Shard1.shardCode Shard1.basePc pc := by
  have hlen : ∀ c ∈ chunks1, (c : List Instr).length = 32 := by
    have h : chunks1.all (fun c => c.length == 32) = true := by decide +kernel
    exact fun c hc => beq_iff_eq.mp (List.all_eq_true.mp h c hc)
  have hcode : chunks1.flatten ++ Decoded.code59 = Shard1.shardCode := by kernel_rfl
  rw [shard1Instr, atPc_eq _ _ hlen, hcode]

@[expose] def chunks3 : List (List Instr) :=
  [Decoded.code87, Decoded.code88, Decoded.code89, Decoded.code90, Decoded.code91,
   Decoded.code92, Decoded.code93, Decoded.code94, Decoded.code95]

abbrev shard3Instr : Nat → Option Instr := atPc chunks3 Decoded.code96 Shard3.basePc

theorem shard3Instr_eq (pc : Nat) :
    shard3Instr pc = shardInstr Shard3.shardCode Shard3.basePc pc := by
  have hlen : ∀ c ∈ chunks3, (c : List Instr).length = 32 := by
    have h : chunks3.all (fun c => c.length == 32) = true := by decide +kernel
    exact fun c hc => beq_iff_eq.mp (List.all_eq_true.mp h c hc)
  have hcode : chunks3.flatten ++ Decoded.code96 = Shard3.shardCode := by kernel_rfl
  rw [shard3Instr, atPc_eq _ _ hlen, hcode]

@[expose] def chunks4 : List (List Instr) :=
  [Decoded.code97, Decoded.code98, Decoded.code99, Decoded.code100, Decoded.code101,
   Decoded.code102, Decoded.code103, Decoded.code104, Decoded.code105, Decoded.code106,
   Decoded.code107, Decoded.code108, Decoded.code109, Decoded.code110, Decoded.code111,
   Decoded.code112, Decoded.code113, Decoded.code114, Decoded.code115, Decoded.code116,
   Decoded.code117, Decoded.code118, Decoded.code119, Decoded.code120, Decoded.code121,
   Decoded.code122, Decoded.code123, Decoded.code124, Decoded.code125, Decoded.code126,
   Decoded.code127, Decoded.code128, Decoded.code129, Decoded.code130, Decoded.code131,
   Decoded.code132, Decoded.code133, Decoded.code134, Decoded.code135, Decoded.code136,
   Decoded.code137, Decoded.code138, Decoded.code139, Decoded.code140, Decoded.code141,
   Decoded.code142, Decoded.code143, Decoded.code144, Decoded.code145, Decoded.code146,
   Decoded.code147, Decoded.code148, Decoded.code149, Decoded.code150, Decoded.code151,
   Decoded.code152, Decoded.code153, Decoded.code154, Decoded.code155, Decoded.code156,
   Decoded.code157, Decoded.code158, Decoded.code159, Decoded.code160, Decoded.code161,
   Decoded.code162, Decoded.code163, Decoded.code164, Decoded.code165, Decoded.code166,
   Decoded.code167, Decoded.code168]

abbrev shard4Instr : Nat → Option Instr := atPc chunks4 Decoded.code169 Shard4.basePc

theorem shard4Instr_eq (pc : Nat) :
    shard4Instr pc = shardInstr Shard4.shardCode Shard4.basePc pc := by
  have hlen : ∀ c ∈ chunks4, (c : List Instr).length = 32 := by
    have h : chunks4.all (fun c => c.length == 32) = true := by decide +kernel
    exact fun c hc => beq_iff_eq.mp (List.all_eq_true.mp h c hc)
  have hcode : chunks4.flatten ++ Decoded.code169 = Shard4.shardCode := by kernel_rfl
  rw [shard4Instr, atPc_eq _ _ hlen, hcode]

@[expose] def chunks5 : List (List Instr) :=
  [Decoded.code170, Decoded.code171, Decoded.code172, Decoded.code173, Decoded.code174,
   Decoded.code175, Decoded.code176, Decoded.code177, Decoded.code178, Decoded.code179,
   Decoded.code180, Decoded.code181, Decoded.code182, Decoded.code183, Decoded.code184,
   Decoded.code185, Decoded.code186, Decoded.code187, Decoded.code188, Decoded.code189,
   Decoded.code190, Decoded.code191, Decoded.code192, Decoded.code193, Decoded.code194,
   Decoded.code195, Decoded.code196, Decoded.code197, Decoded.code198, Decoded.code199,
   Decoded.code200, Decoded.code201, Decoded.code202, Decoded.code203, Decoded.code204,
   Decoded.code205, Decoded.code206, Decoded.code207, Decoded.code208, Decoded.code209,
   Decoded.code210, Decoded.code211, Decoded.code212, Decoded.code213, Decoded.code214,
   Decoded.code215, Decoded.code216, Decoded.code217, Decoded.code218, Decoded.code219,
   Decoded.code220, Decoded.code221, Decoded.code222, Decoded.code223, Decoded.code224,
   Decoded.code225, Decoded.code226, Decoded.code227, Decoded.code228, Decoded.code229,
   Decoded.code230, Decoded.code231, Decoded.code232, Decoded.code233, Decoded.code234,
   Decoded.code235, Decoded.code236, Decoded.code237, Decoded.code238, Decoded.code239,
   Decoded.code240]

abbrev shard5Instr : Nat → Option Instr := atPc chunks5 Decoded.code241 Shard5.basePc

theorem shard5Instr_eq (pc : Nat) :
    shard5Instr pc = shardInstr Shard5.shardCode Shard5.basePc pc := by
  have hlen : ∀ c ∈ chunks5, (c : List Instr).length = 32 := by
    have h : chunks5.all (fun c => c.length == 32) = true := by decide +kernel
    exact fun c hc => beq_iff_eq.mp (List.all_eq_true.mp h c hc)
  have hcode : chunks5.flatten ++ Decoded.code241 = Shard5.shardCode := by kernel_rfl
  rw [shard5Instr, atPc_eq _ _ hlen, hcode]

@[expose] def chunks6 : List (List Instr) :=
  [Decoded.code242, Decoded.code243, Decoded.code244, Decoded.code245, Decoded.code246,
   Decoded.code247, Decoded.code248, Decoded.code249, Decoded.code250, Decoded.code251,
   Decoded.code252, Decoded.code253, Decoded.code254, Decoded.code255, Decoded.code256,
   Decoded.code257, Decoded.code258, Decoded.code259, Decoded.code260, Decoded.code261,
   Decoded.code262, Decoded.code263, Decoded.code264, Decoded.code265, Decoded.code266,
   Decoded.code267, Decoded.code268, Decoded.code269, Decoded.code270, Decoded.code271,
   Decoded.code272, Decoded.code273, Decoded.code274, Decoded.code275, Decoded.code276,
   Decoded.code277, Decoded.code278, Decoded.code279, Decoded.code280, Decoded.code281,
   Decoded.code282, Decoded.code283, Decoded.code284, Decoded.code285, Decoded.code286]

abbrev shard6Instr : Nat → Option Instr := atPc chunks6 Decoded.code287 Shard6.basePc

theorem shard6Instr_eq (pc : Nat) :
    shard6Instr pc = shardInstr Shard6.shardCode Shard6.basePc pc := by
  have hlen : ∀ c ∈ chunks6, (c : List Instr).length = 32 := by
    have h : chunks6.all (fun c => c.length == 32) = true := by decide +kernel
    exact fun c hc => beq_iff_eq.mp (List.all_eq_true.mp h c hc)
  have hcode : chunks6.flatten ++ Decoded.code287 = Shard6.shardCode := by kernel_rfl
  rw [shard6Instr, atPc_eq _ _ hlen, hcode]

end PTX.Kernels.TmlFa4Fwd.Proof.CodeLookup
