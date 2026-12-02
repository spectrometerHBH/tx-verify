-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard1
public import Kernels.TmlFa4Fwd.Proof.Lib.CodeLookup

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Lib.Paths1Check

open PTX PTX.V5.Cert

/-- Check the literal path using the decoded chunks of the loader shard. -/
@[expose] def checked (entries : List (Nat × Instr)) : Prop :=
  entries.map (fun e => CodeLookup.shard1Instr e.1) = entries.map (fun e => some e.2)

theorem check {entries : List (Nat × Instr)} (h : checked entries) :
    checkCodeTable Decoded.kernel entries := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [checked, List.map_cons, List.cons.injEq] at h
    simp only [checkCodeTable, List.map_cons, List.cons.injEq]
    have hentry := shard_code Cert.Shard1.shardCode_ok
      ((CodeLookup.shard1Instr_eq entry.1) ▸ h.1)
    exact ⟨hentry, ih h.2⟩

end PTX.Kernels.TmlFa4Fwd.Proof.Lib.Paths1Check
