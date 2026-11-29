-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Iface.MbarRows.Base

public section
namespace PTX.Kernels.InklingRelDecode.Proof
namespace MbarRow
open PTX PTX.Flow PTX.MbarRow

@[expose] def DispatchAt (L : Launch) (g pc : Nat) : Prop :=
  4 ≤ g % L.block / 32 ∧ ((2333 ≤ pc ∧ pc < 2344) ∨
    (2557 ≤ pc ∧ pc < 2560) ∨ (2853 ≤ pc ∧ pc < 2856))

@[expose] def dispatchSites : List PTX.MbarRow.Site :=
  []

theorem dispatch_sites : regionOk kernel.code 2333 2344 dispatchSites = true := by
  decide +kernel

theorem dispatch_sites_1 : regionOk kernel.code 2557 2560 [] = true := by
  decide +kernel

theorem dispatch_sites_2 : regionOk kernel.code 2853 2856 [] = true := by
  decide +kernel

/-- No instruction in these regions can name an mbarrier. -/
inductive DispatchUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where


end MbarRow

@[expose] def MbarRow.Dispatch (_Q : Params) (L : Launch) (X : Execution) : Prop :=
  Row L X (DispatchAt L) (DispatchUse L X)

end PTX.Kernels.InklingRelDecode.Proof
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
namespace MbarRow
open PTX PTX.Flow PTX.MbarRow

@[expose] def EpilogueAt (L : Launch) (g pc : Nat) : Prop :=
  g % L.block / 32 < 4 ∧ ((2565 ≤ pc ∧ pc < 2853) ∨ (2855 ≤ pc ∧ pc < 2856))

@[expose] def epilogueSites : List PTX.MbarRow.Site :=
  [⟨2565, none, .wait (.reg 1760)⟩]

theorem epilogue_sites : regionOk kernel.code 2565 2853 epilogueSites = true := by
  decide +kernel

theorem epilogue_sites_1 : regionOk kernel.code 2855 2856 [] = true := by
  decide +kernel

/-- The producer proves the register values selecting each object and parity
and the number of bytes of any tensor copy. The site check certifies the decoded operands. -/
inductive EpilogueUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where
  | finalWait (pc : e.pc = 2565) (addr : l = loc L g Iface.oFinal) (wait : Wait e l 0)

end MbarRow

@[expose] def MbarRow.Epilogue (_Q : Params) (L : Launch) (X : Execution) : Prop :=
  Row L X (EpilogueAt L) (EpilogueUse L X)

end PTX.Kernels.InklingRelDecode.Proof
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
namespace MbarRow
open PTX PTX.Flow PTX.MbarRow

@[expose] def LoaderAt (L : Launch) (g pc : Nat) : Prop :=
  g % L.block / 32 = 6 ∧ (2344 ≤ pc ∧ pc < 2422)

@[expose] def loaderSites : List PTX.MbarRow.Site :=
  [⟨2374, none, .wait (.reg 579)⟩,
   ⟨2378, some (20, false), .arrive (.imm 65536)⟩,
   ⟨2389, some (21, false), .issue .tile⟩,
   ⟨2391, some (21, false), .issue .tile⟩,
   ⟨2394, some (22, false), .issue .tile⟩,
   ⟨2396, some (22, false), .issue .tile⟩,
   ⟨2404, some (23, false), .issue .tile⟩,
   ⟨2406, some (23, false), .issue .tile⟩,
   ⟨2410, some (24, false), .issue .tile⟩,
   ⟨2412, some (24, false), .issue .tile⟩]

theorem loader_sites : regionOk kernel.code 2344 2422 loaderSites = true := by
  decide +kernel

@[expose] def loaderRound (Q : Params) (L : Launch) (X : Execution) (g k : Nat) :=
  Iface.preloadCount Q L (g / L.block) + roundAt X g k 2374

/-- The producer proves the register values selecting each object and parity
and the number of bytes of any tensor copy. The site check certifies the decoded operands. -/
inductive LoaderUse (Q : Params) (L : Launch) (X : Execution)
    (g k : Nat) (e : Event) (l : Loc) : Prop where
  | emptyWait (pc : e.pc = 2374)
      (addr : l = loc L g (Iface.kvEmpty (slot3 (loaderRound Q L X g k))))
      (wait : Wait e l (1 - loaderRound Q L X g k / 3 % 2))
  | readyArrive (pc : e.pc = 2378) (positive : 0 < roundAt X g k 2374)
      (addr : l = loc L g (Iface.kvReady (slot3 (loaderRound Q L X g k - 1))))
      (arr : Arrive e l 65536)
  | readyCopy (pc : e.pc ∈ [2389,2391,2394,2396,2404,2406,2410,2412])
      (positive : 0 < roundAt X g k 2374)
      (addr : l = loc L g (Iface.kvReady (slot3 (loaderRound Q L X g k - 1))))
      (issue : Issue e l 8192)

end MbarRow

@[expose] def MbarRow.Loader (Q : Params) (L : Launch) (X : Execution) : Prop :=
  Row L X (LoaderAt L) (LoaderUse Q L X)

end PTX.Kernels.InklingRelDecode.Proof
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
namespace MbarRow
open PTX PTX.Flow PTX.MbarRow

@[expose] def MmaAt (L : Launch) (g pc : Nat) : Prop :=
  g % L.block / 32 = 7 ∧ (2422 ≤ pc ∧ pc < 2557)

@[expose] def mmaSites : List PTX.MbarRow.Site :=
  [⟨2462, none, .wait (.reg 545)⟩,
   ⟨2499, some (10, false), .commit⟩,
   ⟨2510, none, .wait (.reg 558)⟩,
   ⟨2546, some (15, false), .commit⟩,
   ⟨2548, some (15, false), .commit⟩,
   ⟨2553, some (18, false), .commit⟩]

theorem mma_sites : regionOk kernel.code 2422 2557 mmaSites = true := by
  decide +kernel

/-- The producer proves the register values selecting each object and parity
and the number of bytes of any tensor copy. The site check certifies the decoded operands. -/
inductive MmaUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where
  | readyWait (pc : e.pc = 2462) (addr : l = loc L g (Iface.kvReady (slot3 (roundAt X g k 2462))))
      (wait : Wait e l (roundAt X g k 2462 / 3 % 2))
  | pWait (pc : e.pc = 2510) (addr : l = loc L g (Iface.pReady (slot2 (roundAt X g k 2510))))
      (wait : Wait e l (roundAt X g k 2510 / 2 % 2))
  | sCommit (pc : e.pc = 2499) (addr : l = loc L g (Iface.sReady (slot2 (roundAt X g k 2462 - 1))))
      (commit : Commit e l)
  | emptyCommit (pc : e.pc = 2546)
      (addr : l = loc L g (Iface.kvEmpty (slot3 (roundAt X g k 2510 - 1))))
      (commit : Commit e l)
  | doneCommit (pc : e.pc = 2548) (addr : l = loc L g Iface.oDone) (commit : Commit e l)
  | finalCommit (pc : e.pc = 2553) (addr : l = loc L g Iface.oFinal) (commit : Commit e l)

end MbarRow

@[expose] def MbarRow.Mma (_Q : Params) (L : Launch) (X : Execution) : Prop :=
  Row L X (MmaAt L) (MmaUse L X)

end PTX.Kernels.InklingRelDecode.Proof
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
namespace MbarRow
open PTX PTX.Flow PTX.MbarRow

@[expose] def SoftmaxAt (L : Launch) (g pc : Nat) : Prop :=
  g % L.block / 32 < 4 ∧ ((574 ≤ pc ∧ pc < 2331) ∨ (2560 ≤ pc ∧ pc < 2565))

@[expose] def softmaxSites : List PTX.MbarRow.Site :=
  [⟨1013, some (177, false), .arrive (.imm 0)⟩,
   ⟨1257, none, .wait (.reg 875)⟩,
   ⟨2239, none, .wait (.reg 1532)⟩]

theorem softmax_sites : regionOk kernel.code 574 2331 softmaxSites = true := by
  decide +kernel

theorem softmax_sites_1 : regionOk kernel.code 2560 2565 [] = true := by
  decide +kernel

/-- The producer proves the register values selecting each object and parity
and the number of bytes of any tensor copy. The site check certifies the decoded operands. -/
inductive SoftmaxUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where
  | pArrive (pc : e.pc = 1013) (lead : g % L.block = 0)
      (addr : l = loc L g (Iface.pReady (slot2 (((X.tr g).take k).countP (fun a => a.pc == 1013)))))
      (arr : Arrive e l 0)
  | sWait (pc : e.pc = 1257) (addr : l = loc L g (Iface.sReady (slot2 (roundAt X g k 1257))))
      (wait : Wait e l (roundAt X g k 1257 / 2 % 2))
  | oWait (pc : e.pc = 2239) (addr : l = loc L g Iface.oDone)
      (wait : Wait e l (roundAt X g k 2239 % 2))

end MbarRow

@[expose] def MbarRow.Softmax (_Q : Params) (L : Launch) (X : Execution) : Prop :=
  Row L X (SoftmaxAt L) (SoftmaxUse L X)

end PTX.Kernels.InklingRelDecode.Proof
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
namespace MbarRow
open PTX PTX.Flow PTX.MbarRow

@[expose] def StartupAt (_L : Launch) (_g pc : Nat) : Prop :=
  (pc < 27 ∨ (2331 ≤ pc ∧ pc < 2333))

@[expose] def startupSites : List PTX.MbarRow.Site :=
  []

theorem startup_sites : regionOk kernel.code 0 27 startupSites = true := by
  decide +kernel

theorem startup_sites_1 : regionOk kernel.code 2331 2333 [] = true := by
  decide +kernel

/-- No instruction in these regions can name an mbarrier. -/
inductive StartupUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where


end MbarRow

@[expose] def MbarRow.Startup (_Q : Params) (L : Launch) (X : Execution) : Prop :=
  Row L X (StartupAt L) (StartupUse L X)

end PTX.Kernels.InklingRelDecode.Proof
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX MbarRow

/-- Every launched lane naming a barrier meets the warp and PC conditions of its role. -/
@[expose] def MbarRow.Place (_Q : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k e l}, g < L.threads → X.get (g,k) = some e → Frame.MbarOf e l →
    StartupAt L g e.pc ∨
    PrologueAt L g e.pc ∨
    SoftmaxAt L g e.pc ∨
    EpilogueAt L g e.pc ∨
    DispatchAt L g e.pc ∨
    LoaderAt L g e.pc ∨
    MmaAt L g e.pc

end PTX.Kernels.InklingRelDecode.Proof
end
