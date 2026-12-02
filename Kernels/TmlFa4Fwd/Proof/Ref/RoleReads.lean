-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Trace

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.GReads
open PTX PTX.V5

/-- A 4-byte global word of an input: a cumulative query offset, a used-K length or a page-table
entry. -/
@[expose] def InWord (p : Params) (a : Acc) : Prop :=
  a.size = 4 ∧ ∃ n, a.loc = globalLoc n ∧
    ((∃ b ≤ p.batch, n = p.cuQBase + 4 * b) ∨ (∃ b < p.batch, n = p.usedKBase + 4 * b) ∨
      ∃ b < p.batch, ∃ i < (p.kLength b + 15) / 16,
        n = p.pageTableBase + 4 * (b * p.pageTableStride + i))

/-- **The global reads of role `r`** are of input words. -/
@[expose] def RoleReads (p : Params) (L : Launch) (X : Execution) (r : Role) : Prop :=
  ∀ {g k pc a bs}, g < L.threads → Thread.InRole p L X g k r →
    X.get (g, k) = some ⟨pc, .rd a bs⟩ → a.loc.space ≠ .shared → a.loc.space ≠ .local →
    InWord p a

end PTX.Kernels.TmlFa4Fwd.Proof.LocalUb.GReads
