-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Contracts
public import Lemmas.V5.Machine
public import Lemmas.V5.NotEvent
public import Kernels.FlashMlaSparseDecodeH64.Spec

section

/-! # The kernel's synchronization objects: vocabulary

Re-exports `MbarFam`, `mbarLoc`, and `NamedBar` from `Proof/Contracts.lean`. -/

end

section

public section

/-! # The startup's mbarrier initializations: vocabulary

The startup's elected lane of warp 0 initializes the 23 mbarriers in program order
(`MbarFam.ofInit j` is the `j`-th), and the thread's events on CTA barrier 0 and its mbarrier
initializations are counted by `isBar0` and `isMbInit` (prefix counts of `(X.tr g).take k`). The
rows that use them are `Startup/Export/Mbar.lean`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- The family the `j`-th initialization of the startup initializes. -/
@[expose]
def MbarFam.ofInit (j : Fin 23) : MbarFam :=
  [.lastStoreDone, .qTma, .qUtccp, .dequantReady 0, .rawReady 0, .rawFree 0, .qkDone 0,
    .soReady 0, .svDone 0, .dequantReady 1, .rawReady 1, .rawFree 1, .qkDone 1, .soReady 1,
    .svDone 1, .coordReady 0, .coordFree 0, .coordReady 1, .coordFree 1, .coordReady 2,
    .coordFree 2, .coordReady 3, .coordFree 3].getD j.val .lastStoreDone

/-- Every family is initialized by exactly one initialization of the order. -/
theorem MbarFam.ofInit_bij (f : MbarFam) : ∃ j, MbarFam.ofInit j = f ∧
    ∀ j', MbarFam.ofInit j' = f → j' = j := by
  have h : ∀ f ∈ MbarFam.all, ∃ j, MbarFam.ofInit j = f ∧
      ∀ j', MbarFam.ofInit j' = f → j' = j := by decide
  exact h f (MbarFam.mem_all f)

/-- An event on CTA barrier 0. -/
@[expose]
def isBar0 (e : Event) : Bool := match e.kind with | .bar 0 _ _ => true | _ => false

/-- An mbarrier initialization. -/
@[expose]
def isMbInit (e : Event) : Bool := match e.kind with | .mbInit _ _ => true | _ => false

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section
public section

/-! # The mbarrier classification rows: vocabulary

The words the rows of `Iface/Sync.lean` are written in.

* **Lanes and objects.** `MbarRow.warp L g` is the thread's warp (`%tid.x / 32`) and
  `MbarRow.loc L g f` the mbarrier of family `f` in the thread's CTA.
* **Prefix counts.** Over a thread's events before its `k`-th (`(X.tr g).take k`): its successful
  polls on the two or four slots of a ring family (`polls2`, `polls4`), its arrivals on them
  (`arrs2`, `arrs4`) and its `tcgen05.commit`s addressing them (`cmts2`). `slot2 c` and `slot4 c`
  are the slot a count selects (`c % 2`, `c % 4`).
* **Uses.** `Wait e l q`: a CTA-scoped acquire poll of `l` with parity `q`; `Arrive e l tx`: one
  release arrival on `l` expecting `tx` bytes; `Commit e l`: a `tcgen05.commit` of CTA group 1
  whose addressed mbarrier is `l`; `Issue e l n`: a tensor load completing on `l` that moves `n`
  bytes.
* **The static check.** `mbarOp` selects the operations whose events can name an mbarrier,
  `Shape.ok` an operation's shape at a site, and `regionOk code lo hi sites` decides that the
  instructions of `[lo, hi)` that `mbarOp` selects are exactly the unguarded `sites`, each of its
  shape. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5

noncomputable section

namespace MbarRow

/-- The thread's warp (`%tid.x / 32`). -/
@[expose]
def warp (L : Launch) (g : Nat) : Nat := (L.tidOf g).x / 32

/-- The mbarrier of family `f` in the CTA of thread `g`. -/
abbrev loc (L : Launch) (g : Nat) (f : MbarFam) : Loc := mbarLoc L (g / L.block) f

/-- Whether `e` is a `tcgen05.commit` addressing `m`. -/
@[expose]
def commitsTo (m : Loc) (e : Event) : Bool :=
  match e.kind with
  | .tc (.commit s) => decide (s.mbar = m)
  | _ => false

/-- The slot of a two-slot ring that count `c` selects. -/
@[expose]
def slot2 (c : Nat) : Fin 2 := ⟨c % 2, Nat.mod_lt _ (by decide)⟩

/-- The slot of a four-slot ring that count `c` selects. -/
@[expose]
def slot4 (c : Nat) : Fin 4 := ⟨c % 4, Nat.mod_lt _ (by decide)⟩

/-- The successful polls of `es` on the two slots of family `F` in thread `g`'s CTA. -/
@[expose]
def polls2 (L : Launch) (g : Nat) (F : Fin 2 → MbarFam) (es : List Event) : Nat :=
  okPolls (loc L g (F 0)) es + okPolls (loc L g (F 1)) es

/-- The successful polls of `es` on the four slots of family `F` in thread `g`'s CTA. -/
@[expose]
def polls4 (L : Launch) (g : Nat) (F : Fin 4 → MbarFam) (es : List Event) : Nat :=
  okPolls (loc L g (F 0)) es + okPolls (loc L g (F 1)) es + okPolls (loc L g (F 2)) es +
    okPolls (loc L g (F 3)) es

/-- The arrivals of `es` on the two slots of family `F` in thread `g`'s CTA. -/
@[expose]
def arrs2 (L : Launch) (g : Nat) (F : Fin 2 → MbarFam) (es : List Event) : Nat :=
  arrivals (loc L g (F 0)) es + arrivals (loc L g (F 1)) es

/-- The arrivals of `es` on the four slots of family `F` in thread `g`'s CTA. -/
@[expose]
def arrs4 (L : Launch) (g : Nat) (F : Fin 4 → MbarFam) (es : List Event) : Nat :=
  arrivals (loc L g (F 0)) es + arrivals (loc L g (F 1)) es + arrivals (loc L g (F 2)) es +
    arrivals (loc L g (F 3)) es

/-- The `tcgen05.commit`s of `es` addressing the two slots of family `F` in thread `g`'s CTA. -/
@[expose]
def cmts2 (L : Launch) (g : Nat) (F : Fin 2 → MbarFam) (es : List Event) : Nat :=
  es.countP (commitsTo (loc L g (F 0))) + es.countP (commitsTo (loc L g (F 1)))

/-- An mbarrier named by a trace event, including asynchronous operations it issues. -/
@[expose]
def Names : Event → Loc → Prop
  | ⟨_, .arrive m _ _ _ _⟩, l | ⟨_, .asyncArrive m _⟩, l | ⟨_, .wait m _ _ _ _⟩, l
  | ⟨_, .mbInval m⟩, l | ⟨_, .mbInit m _⟩, l => l = m
  | ⟨_, .copy s⟩, l => s.completion = .mbarrier l
  | ⟨_, .tc (.commit s)⟩, l => ∃ rank, TcCommit.target s rank = some l
  | ⟨_, .tensorIssue _ s⟩, l => s.mbar = l
  | ⟨_, .clcIssue s targets⟩, l => ∃ c ∈ targets, l = { s.mbar with cta := c }
  | _, _ => False

/-! ### The uses -/

/-- A CTA-scoped acquire poll of `l` with parity `q` (successful or not). -/
@[expose]
def Wait (e : Event) (l : Loc) (q : Nat) : Prop := ∃ ok, e.kind = .wait l q ok true .cta

/-- One CTA-scoped release arrival on `l` expecting `tx` bytes. -/
@[expose]
def Arrive (e : Event) (l : Loc) (tx : Nat) : Prop := e.kind = .arrive l tx 1 true .cta

/-- A `tcgen05.commit` of CTA group 1 whose addressed mbarrier is `l`. -/
@[expose]
def Commit (e : Event) (l : Loc) : Prop :=
  ∃ s : TcCommit.Spec, e.kind = .tc (.commit s) ∧ s.mbar = l ∧ s.group = .one

/-- A tensor load completing on `l` that moves `n` bytes. -/
@[expose]
def Issue (e : Event) (l : Loc) (n : Nat) : Prop :=
  ∃ (a : Nat) (s : TensorCopy.Spec), e.kind = .tensorIssue a s ∧ s.mbar = l ∧
    TensorTransfer.bytes s.descriptor = n

/-! ### The static check -/

/-- The operations whose events can name an mbarrier (`Names`): initializations,
invalidations, arrivals, polls, tensor loads, `tcgen05.commit`, bulk copies, `cp.async`
arrivals, cluster launch control requests and asynchronous stores. -/
@[expose]
def mbarOp : Op → Bool
  | .mbarInit .. | .mbarInval .. | .mbarArrive .. | .mbarWait .. | .cpTensor .. | .tcCommit ..
  | .cpBulk .. | .cpAsyncArrive .. | .clcTryCancel .. | .asyncStore .. => true
  | _ => false

/-- The shape of an mbarrier site's operation. -/
inductive Shape where
  /-- `mbarrier.init` with a register count. -/
  | init
  /-- `mbarrier.arrive{.expect_tx}.shared::cta.b64 _, [r]{, tx}`, count 1, release, CTA scope:
  `some n` for the immediate transaction count `n`, `none` for a register. -/
  | arrive (tx : Option Int)
  /-- `mbarrier.try_wait.parity.shared::cta.b64` with a register parity, acquire, CTA scope. -/
  | wait
  /-- `tcgen05.commit.cta_group::1` without a multicast mask. -/
  | commit
  /-- A tensor load of mode `mode` to a CTA address without multicast. -/
  | issue (mode : TensorMode)
  deriving DecidableEq, Repr

/-- Whether operation `op` has shape `s`. -/
@[expose]
def Shape.ok : Shape → Op → Bool
  | .init, .mbarInit _ _ (.reg _) => true
  | .arrive tx, .mbarArrive _ _ t c cl rel sc st =>
    (match tx, t with
      | some n, .imm m => n == m
      | none, .reg _ => true
      | _, _ => false) && c == .imm 1 && !cl && rel && sc == .cta && st.isNone
  | .wait, .mbarWait _ _ _ (.reg _) acq sc => acq && sc == .cta
  | .commit, .tcCommit g _ _ mk => g == .one && mk.isNone
  | .issue md, .cpTensor _ grp _ _ _ _ _ _ mc md' _ => !grp && mc.isNone && md' == md
  | _, _ => false

/-- **The mbarrier sites of `[lo, hi)` are exactly `sites`**: every instruction there that
`mbarOp` selects is unguarded and listed with its shape, and every listed site lies in the
range and is such an instruction. -/
@[expose]
def regionOk (code : List Instr) (lo hi : Nat) (sites : List (Nat × Shape)) : Bool :=
  code.zipIdx.all (fun x => !(lo ≤ x.2 && x.2 < hi && mbarOp x.1.op) ||
      (x.1.guard.isNone && (sites.lookup x.2).any (fun s => s.ok x.1.op))) &&
    sites.all (fun s => lo ≤ s.1 && s.1 < hi &&
      (code[s.1]?).any (fun i => mbarOp i.op && s.2.ok i.op))

end MbarRow

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- iface: MbarRow.Dequant producer=D status=row-proved domain=consistent ahead=1
public section

/-! # Warpgroup 2's mbarrier row

Warpgroup 2 (warps 8–11, pcs 2606–3610) touches the mbarriers at five sites (`dequantSites`,
checked on the code by `dequant_sites`). Over the lane's events before its `k`-th (`es`):

| pc | use | object | parity |
| - | - | - | - |
| 2644 | wait | `qUtccp` | 0 (first poll) |
| 2677 | wait | `rawReady (slot2 (polls2 … rawReady es))` | `okPolls l es % 2` |
| 2684 | wait | `svDone (slot2 (polls2 … svDone es))` | `(okPolls l es + 1) % 2` |
| 3597 | arrive | `dequantReady (slot2 (arrs2 … dequantReady es))` | tx 0 |
| 3599 | arrive | `rawFree (slot2 (arrs2 … rawFree es))` | tx 0 |

The wait at 2684 is for the PV GEMM that last read the dequantized buffer the block overwrites:
the opposite parity of the block's raw wait, so the first use of each buffer passes at once. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5

noncomputable section

namespace MbarRow

/-- Thread `g` is a warpgroup-2 lane and `pc` is in warpgroup 2's code. -/
@[expose]
def DequantAt (L : Launch) (g pc : Nat) : Prop :=
  8 ≤ warp L g ∧ warp L g < 12 ∧ 2606 ≤ pc ∧ pc < 3611

/-- **The mbarrier uses of warpgroup 2**, event `e` of lane `g` at index `k` on `l`. -/
inductive DequantUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where
  | qWait (hpc : e.pc = 2644) (hl : l = loc L g .qUtccp) (hk : Wait e l 0)
      (h0 : okPolls l ((X.tr g).take k) = 0)
  | rawWait (hpc : e.pc = 2677)
      (hl : l = loc L g (.rawReady (slot2 (polls2 L g .rawReady ((X.tr g).take k)))))
      (hk : Wait e l (okPolls l ((X.tr g).take k) % 2))
  | svWait (hpc : e.pc = 2684)
      (hl : l = loc L g (.svDone (slot2 (polls2 L g .svDone ((X.tr g).take k)))))
      (hk : Wait e l ((okPolls l ((X.tr g).take k) + 1) % 2))
  | readyArrive (hpc : e.pc = 3597)
      (hl : l = loc L g (.dequantReady (slot2 (arrs2 L g .dequantReady ((X.tr g).take k)))))
      (hk : Arrive e l 0)
  | freeArrive (hpc : e.pc = 3599)
      (hl : l = loc L g (.rawFree (slot2 (arrs2 L g .rawFree ((X.tr g).take k)))))
      (hk : Arrive e l 0)

/-- Warpgroup 2's mbarrier sites. -/
@[expose]
def dequantSites : List (Nat × Shape) :=
  [(2644, .wait), (2677, .wait), (2684, .wait), (3597, .arrive (some 0)),
    (3599, .arrive (some 0))]

/-- **Static check**: the mbarrier sites of pcs 2606–3610 are `dequantSites`. -/
theorem dequant_sites : regionOk kernel.code 2606 3611 dequantSites = true := by decide +kernel

end MbarRow

/-- **Row `MbarRow.Dequant`**: every event of a warpgroup-2 lane at a pc of its code that names
an mbarrier is one of `DequantUse`. -/
@[expose]
def MbarRow.Dequant (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event} {l : Loc}, g < L.threads → X.get (g, k) = some e →
    DequantAt L g e.pc → MbarRow.Names e l → DequantUse L X g k e l

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MbarRow.Index producer=A status=row-proved domain=consistent ahead=1
public section

/-! # The index warp's mbarrier row

The index warp (warp 7, pcs 2332–2586) touches the mbarriers at four sites (`indexSites`, checked
on the code by `index_sites`), two in each of its block loops (the main cache's and the extra
cache's, which continue one ring). Over the lane's events before its `k`-th (`es`):

| pc | use | object | parity |
| - | - | - | - |
| 2446, 2534 | wait | `coordFree (slot4 (polls4 … coordFree es))` | `(okPolls l es + 1) % 2` |
| 2476, 2565 | arrive | `coordReady (slot4 (arrs4 … coordReady es))` | tx 0 | -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5

noncomputable section

namespace MbarRow

/-- Thread `g` is in warp 7 and `pc` is in the index code. -/
@[expose]
def IndexAt (L : Launch) (g pc : Nat) : Prop := warp L g = 7 ∧ 2332 ≤ pc ∧ pc < 2587

/-- **The mbarrier uses of an index lane**, event `e` of lane `g` at index `k` on `l`. -/
inductive IndexUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where
  | freeWait (hpc : e.pc = 2446 ∨ e.pc = 2534)
      (hl : l = loc L g (.coordFree (slot4 (polls4 L g .coordFree ((X.tr g).take k)))))
      (hk : Wait e l ((okPolls l ((X.tr g).take k) + 1) % 2))
  | readyArrive (hpc : e.pc = 2476 ∨ e.pc = 2565)
      (hl : l = loc L g (.coordReady (slot4 (arrs4 L g .coordReady ((X.tr g).take k)))))
      (hk : Arrive e l 0)

/-- The index code's mbarrier sites. -/
@[expose]
def indexSites : List (Nat × Shape) :=
  [(2446, .wait), (2476, .arrive (some 0)), (2534, .wait), (2565, .arrive (some 0))]

/-- **Static check**: the mbarrier sites of pcs 2332–2586 are `indexSites`. -/
theorem index_sites : regionOk kernel.code 2332 2587 indexSites = true := by decide +kernel

end MbarRow

/-- **Row `MbarRow.Index`**: every event of a warp-7 lane at a pc of the index code that names
an mbarrier is one of `IndexUse`. -/
@[expose]
def MbarRow.Index (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event} {l : Loc}, g < L.threads → X.get (g, k) = some e →
    IndexAt L g e.pc → MbarRow.Names e l → IndexUse L X g k e l

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MbarRow.Mma producer=B status=row-proved domain=consistent ahead=1
public section

/-! # The MMA warp's mbarrier row

The MMA lane (warp 4, pcs 1850–2161) touches the mbarriers at 16 sites (`mmaSites`, checked on
the code by `mma_sites`). Over the lane's events before its `k`-th (`es`):

| pc | use | object | parity / bytes |
| - | - | - | - |
| 1906–1927 (8) | tensor load | `qTma` | 8192 bytes |
| 1929 | arrive | `qTma` | tx 65536 |
| 1931 | wait | `qTma` | 0 (first poll) |
| 1982 | commit | `qUtccp` | |
| 1983 | wait | `qUtccp` | 0 (first poll) |
| 2012 | wait | `dequantReady (slot2 (polls2 … dequantReady es))` | `okPolls l es % 2` |
| 2105 | commit | `qkDone (slot2 (cmts2 … qkDone es))` | |
| 2107 | wait | `soReady (slot2 (polls2 … soReady es))` | `okPolls l es % 2` |
| 2148 | commit | `svDone (slot2 (cmts2 … svDone es))` | | -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5

noncomputable section

namespace MbarRow

/-- Thread `g` is in warp 4 and `pc` is in the MMA code. -/
@[expose]
def MmaAt (L : Launch) (g pc : Nat) : Prop := warp L g = 4 ∧ 1850 ≤ pc ∧ pc < 2162

/-- The pcs of the query's eight tensor loads. -/
@[expose]
def qLoadPcs : List Nat := [1906, 1909, 1912, 1915, 1918, 1921, 1924, 1927]

/-- **The mbarrier uses of the MMA lane**, event `e` of lane `g` at index `k` on `l`. -/
inductive MmaUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where
  | qLoad (hpc : e.pc ∈ qLoadPcs) (hl : l = loc L g .qTma) (hk : Issue e l 8192)
  | qArrive (hpc : e.pc = 1929) (hl : l = loc L g .qTma) (hk : Arrive e l 65536)
  | qWait (hpc : e.pc = 1931) (hl : l = loc L g .qTma) (hk : Wait e l 0)
      (h0 : okPolls l ((X.tr g).take k) = 0)
  | qCommit (hpc : e.pc = 1982) (hl : l = loc L g .qUtccp) (hk : Commit e l)
  | qCopyWait (hpc : e.pc = 1983) (hl : l = loc L g .qUtccp) (hk : Wait e l 0)
      (h0 : okPolls l ((X.tr g).take k) = 0)
  | kvWait (hpc : e.pc = 2012)
      (hl : l = loc L g (.dequantReady (slot2 (polls2 L g .dequantReady ((X.tr g).take k)))))
      (hk : Wait e l (okPolls l ((X.tr g).take k) % 2))
  | qkCommit (hpc : e.pc = 2105)
      (hl : l = loc L g (.qkDone (slot2 (cmts2 L g .qkDone ((X.tr g).take k)))))
      (hk : Commit e l)
  | soWait (hpc : e.pc = 2107)
      (hl : l = loc L g (.soReady (slot2 (polls2 L g .soReady ((X.tr g).take k)))))
      (hk : Wait e l (okPolls l ((X.tr g).take k) % 2))
  | svCommit (hpc : e.pc = 2148)
      (hl : l = loc L g (.svDone (slot2 (cmts2 L g .svDone ((X.tr g).take k)))))
      (hk : Commit e l)

/-- The MMA code's mbarrier sites. -/
@[expose]
def mmaSites : List (Nat × Shape) :=
  qLoadPcs.map (fun pc => (pc, .issue .tile)) ++
    [(1929, .arrive none), (1931, .wait), (1982, .commit), (1983, .wait), (2012, .wait),
      (2105, .commit), (2107, .wait), (2148, .commit)]

/-- **Static check**: the mbarrier sites of pcs 1850–2161 are `mmaSites`. -/
theorem mma_sites : regionOk kernel.code 1850 2162 mmaSites = true := by decide +kernel

end MbarRow

/-- **Row `MbarRow.Mma`**: every event of a warp-4 lane at a pc of the MMA code that names an
mbarrier is one of `MmaUse`. -/
@[expose]
def MbarRow.Mma (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event} {l : Loc}, g < L.threads → X.get (g, k) = some e →
    MmaAt L g e.pc → MbarRow.Names e l → MmaUse L X g k e l

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MbarRow.Startup producer=A status=row-proved domain=consistent ahead=1
public section

/-! # The startup's mbarrier row

Every thread runs the startup (pcs 0–102); its only mbarrier sites are the 23 initializations of
pcs 39–86 (`startupSites`, checked on the code by `startup_sites`), run by the elected lane of
warp 0. The `j`-th initialization of the lane (`j` its earlier initializations) initializes the
family `MbarFam.ofInit j` of its CTA with the family's count. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5

noncomputable section

namespace MbarRow

/-- `pc` is in the startup's code (every thread runs it). -/
@[expose]
def StartupAt (pc : Nat) : Prop := pc < 103

/-- **The mbarrier uses of the startup**: the lane is in warp 0 and the event is its `j`-th
initialization, of family `MbarFam.ofInit j` with its count. -/
@[expose]
def StartupUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop :=
  warp L g = 0 ∧ ∃ j : Fin 23, j.val = ((X.tr g).take k).countP isMbInit ∧
    l = loc L g (MbarFam.ofInit j) ∧ e.kind = .mbInit l (MbarFam.ofInit j).count

/-- The startup's mbarrier sites: the 23 initializations. -/
@[expose]
def startupSites : List (Nat × Shape) :=
  [39, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 71, 74, 76, 78, 80, 82, 84,
    86].map fun pc => (pc, .init)

/-- **Static check**: the mbarrier sites of pcs 0–102 are `startupSites`. -/
theorem startup_sites : regionOk kernel.code 0 103 startupSites = true := by decide +kernel

end MbarRow

/-- **Row `MbarRow.Startup`**: every startup event that names an mbarrier is an initialization
of `StartupUse`. -/
@[expose]
def MbarRow.Startup (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event} {l : Loc}, g < L.threads → X.get (g, k) = some e →
    StartupAt e.pc → MbarRow.Names e l → StartupUse L X g k e l

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MbarRow.Tma producer=A status=row-proved domain=consistent ahead=1
public section

/-! # The TMA warp's mbarrier row

The TMA lane (warp 5, pcs 2162–2331) touches the mbarriers at 22 sites (`tmaSites`, checked on
the code by `tma_sites`). Over the lane's events before its `k`-th (`es`):

| pc | use | object | parity / bytes |
| - | - | - | - |
| 2205 | wait | `qUtccp` | 0 (first poll) |
| 2209 | wait | `lastStoreDone` | 0 (first poll) |
| 2234 | wait | `coordReady (slot4 (polls4 … coordReady es))` | `okPolls l es % 2` |
| 2245 | wait | `rawFree (slot2 (polls2 … rawFree es))` | `(okPolls l es + 1) % 2` |
| 2259–2303 (16) | gather4 load | `rawReady (slot2 (arrs2 … rawReady es))` | 2304 bytes |
| 2305 | arrive | `rawReady (slot2 (arrs2 … rawReady es))` | tx 36864 |
| 2308 | arrive | `coordFree (slot4 (arrs4 … coordFree es))` | tx 0 |

The block's sixteen loads precede its expecting arrival, so a load's slot is counted by the
lane's earlier arrivals on the family, as the arrival's own.

**Proved** by lane A: `mbarRow_tma` (`Tma/Export/Mbar.lean`); the 2304 bytes from the cache maps
of `Pre` (`tma_gather_bytes`, `Common/TmaLen.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5

noncomputable section

namespace MbarRow

/-- Thread `g` is in warp 5 and `pc` is in the TMA code. -/
@[expose]
def TmaAt (L : Launch) (g pc : Nat) : Prop := warp L g = 5 ∧ 2162 ≤ pc ∧ pc < 2332

/-- The pcs of a block's sixteen gather4 loads. -/
@[expose]
def rawLoadPcs : List Nat :=
  [2259, 2262, 2265, 2268, 2271, 2274, 2277, 2280, 2283, 2286, 2289, 2292, 2295, 2298, 2301,
    2303]

/-- **The mbarrier uses of the TMA lane**, event `e` of lane `g` at index `k` on `l`. -/
inductive TmaUse (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where
  | qWait (hpc : e.pc = 2205) (hl : l = loc L g .qUtccp) (hk : Wait e l 0)
      (h0 : okPolls l ((X.tr g).take k) = 0)
  | lastWait (hpc : e.pc = 2209) (hl : l = loc L g .lastStoreDone) (hk : Wait e l 0)
      (h0 : okPolls l ((X.tr g).take k) = 0)
  | coordWait (hpc : e.pc = 2234)
      (hl : l = loc L g (.coordReady (slot4 (polls4 L g .coordReady ((X.tr g).take k)))))
      (hk : Wait e l (okPolls l ((X.tr g).take k) % 2))
  | freeWait (hpc : e.pc = 2245)
      (hl : l = loc L g (.rawFree (slot2 (polls2 L g .rawFree ((X.tr g).take k)))))
      (hk : Wait e l ((okPolls l ((X.tr g).take k) + 1) % 2))
  | rawLoad (hpc : e.pc ∈ rawLoadPcs)
      (hl : l = loc L g (.rawReady (slot2 (arrs2 L g .rawReady ((X.tr g).take k)))))
      (hk : Issue e l 2304)
  | rawArrive (hpc : e.pc = 2305)
      (hl : l = loc L g (.rawReady (slot2 (arrs2 L g .rawReady ((X.tr g).take k)))))
      (hk : Arrive e l 36864)
  | coordFree (hpc : e.pc = 2308)
      (hl : l = loc L g (.coordFree (slot4 (arrs4 L g .coordFree ((X.tr g).take k)))))
      (hk : Arrive e l 0)

/-- The TMA code's mbarrier sites. -/
@[expose]
def tmaSites : List (Nat × Shape) :=
  [(2205, .wait), (2209, .wait), (2234, .wait), (2245, .wait)] ++
    rawLoadPcs.map (fun pc => (pc, .issue .fourRows)) ++
    [(2305, .arrive none), (2308, .arrive (some 0))]

/-- **Static check**: the mbarrier sites of pcs 2162–2331 are `tmaSites`. -/
theorem tma_sites : regionOk kernel.code 2162 2332 tmaSites = true := by decide +kernel

end MbarRow

/-- **Row `MbarRow.Tma`**: every event of a warp-5 lane at a pc of the TMA code that names an
mbarrier is one of `TmaUse`. -/
@[expose]
def MbarRow.Tma (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event} {l : Loc}, g < L.threads → X.get (g, k) = some e →
    TmaAt L g e.pc → MbarRow.Names e l → TmaUse L X g k e l

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MbarRow.Wg0 producer=W1 status=row-proved domain=consistent ahead=1
public section

/-! # Warpgroup 0's mbarrier row

Warpgroup 0 (warps 0–3, pcs 103–1841) touches the mbarriers at six sites (`wg0Sites`, checked on
the code by `wg0_sites`). Over the lane's events before its `k`-th (`es`), with `b` the number of
blocks whose QK completion it has seen (`polls2 … qkDone es`):

| pc | use | object | parity / bytes |
| - | - | - | - |
| 200 | arrive | `lastStoreDone` | tx 0 |
| 264 | wait | `coordReady (slot4 (polls4 … coordReady es))` | `okPolls l es % 2` |
| 272 | wait | `qkDone (slot2 (polls2 … qkDone es))` | `okPolls l es % 2` |
| 571 | arrive | `coordFree (slot4 (arrs4 … coordFree es))` | tx 0 |
| 1122 | arrive | `soReady (slot2 (arrs2 … soReady es))` | tx 0 |
| 1184 | wait | `svDone (slot2 (b - 1))` | `(b - 1) / 2 % 2` |

The epilogue's wait at 1184 is the PV completion of the last block (`b - 1`; with no block the
code polls slot 0 with parity 0, which `b - 1 = 0` also gives). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5

noncomputable section

namespace MbarRow

/-- Thread `g` is a warpgroup-0 lane and `pc` is in warpgroup 0's code. -/
@[expose]
def Wg0At (L : Launch) (g pc : Nat) : Prop := warp L g < 4 ∧ 103 ≤ pc ∧ pc < 1842

/-- **The mbarrier uses of warpgroup 0**, event `e` of lane `g` at index `k` on `l`. -/
inductive Wg0Use (L : Launch) (X : Execution) (g k : Nat) (e : Event) (l : Loc) : Prop where
  | lastStore (hpc : e.pc = 200) (hl : l = loc L g .lastStoreDone) (hk : Arrive e l 0)
  | coordReady (hpc : e.pc = 264)
      (hl : l = loc L g (.coordReady (slot4 (polls4 L g .coordReady ((X.tr g).take k)))))
      (hk : Wait e l (okPolls l ((X.tr g).take k) % 2))
  | qkDone (hpc : e.pc = 272)
      (hl : l = loc L g (.qkDone (slot2 (polls2 L g .qkDone ((X.tr g).take k)))))
      (hk : Wait e l (okPolls l ((X.tr g).take k) % 2))
  | coordFree (hpc : e.pc = 571)
      (hl : l = loc L g (.coordFree (slot4 (arrs4 L g .coordFree ((X.tr g).take k)))))
      (hk : Arrive e l 0)
  | soReady (hpc : e.pc = 1122)
      (hl : l = loc L g (.soReady (slot2 (arrs2 L g .soReady ((X.tr g).take k)))))
      (hk : Arrive e l 0)
  | svDone (hpc : e.pc = 1184)
      (hl : l = loc L g (.svDone (slot2 (polls2 L g .qkDone ((X.tr g).take k) - 1))))
      (hk : Wait e l ((polls2 L g .qkDone ((X.tr g).take k) - 1) / 2 % 2))

/-- Warpgroup 0's mbarrier sites. -/
@[expose]
def wg0Sites : List (Nat × Shape) :=
  [(200, .arrive (some 0)), (264, .wait), (272, .wait), (571, .arrive (some 0)),
    (1122, .arrive (some 0)), (1184, .wait)]

/-- **Static check**: the mbarrier sites of pcs 103–1841 are `wg0Sites`. -/
theorem wg0_sites : regionOk kernel.code 103 1842 wg0Sites = true := by decide +kernel

end MbarRow

/-- **Row `MbarRow.Wg0`**: every event of a warpgroup-0 lane at a pc of its code that names an
mbarrier is one of `Wg0Use`. -/
@[expose]
def MbarRow.Wg0 (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event} {l : Loc}, g < L.threads → X.get (g, k) = some e →
    Wg0At L g e.pc → MbarRow.Names e l → Wg0Use L X g k e l

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MbarRow.Wg1 producer=A status=row-proved domain=consistent ahead=1
public section

/-! # Warpgroup 1's head and idle code: mbarrier row

Warpgroup 1's head (pcs 1842–1849, the dispatch on the warp index) and its idle code (pcs
2587–2605, warp 6 and the lanes of warps 4 and 5 that lost their election) touch no mbarrier
(`wg1_sites`: neither range holds an mbarrier site). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5

noncomputable section

namespace MbarRow

/-- Thread `g` is a warpgroup-1 lane and `pc` is in the head or the idle code. -/
@[expose]
def Wg1At (L : Launch) (g pc : Nat) : Prop :=
  4 ≤ warp L g ∧ warp L g < 8 ∧ ((1842 ≤ pc ∧ pc < 1850) ∨ (2587 ≤ pc ∧ pc < 2606))

/-- **Static check**: pcs 1842–1849 and 2587–2605 hold no mbarrier site. -/
theorem wg1_sites :
    regionOk kernel.code 1842 1850 [] = true ∧ regionOk kernel.code 2587 2606 [] = true := by
  decide +kernel

end MbarRow

/-- **Row `MbarRow.Wg1`**: no event of the head or the idle code names an mbarrier. -/
@[expose]
def MbarRow.Wg1 (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event} {l : Loc}, g < L.threads → X.get (g, k) = some e →
    Wg1At L g e.pc → MbarRow.Names e l → False

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MbarRow.Place producer=A status=row-proved domain=consistent ahead=1
public section

/-! # The mbarrier classification rows of every role

The rows `MbarRow.<Role>` (`Iface/Sync.lean`) classify the mbarrier events of a lane
of a role at a pc of the role's code. Their pc ranges cover the code but for the final `ret` at
3611, which holds no mbarrier site (`tail_sites`):

| role | lanes (`warp`) | pcs |
| - | - | - |
| `Startup` | all | 0–102 |
| `Wg0` | 0–3 | 103–1841 |
| `Wg1` | 4–7 | 1842–1849, 2587–2605 |
| `Mma` | 4 | 1850–2161 |
| `Tma` | 5 | 2162–2331 |
| `Index` | 7 | 2332–2586 |
| `Dequant` | 8–11 | 2606–3610 |

**`MbarRow.Place`** joins them: an event of a launched lane that names an mbarrier is at a pc of
one of these ranges whose lane condition the lane meets. It is the dispatch's fact (the startup
enters warpgroup 0, 1 or 2 on the warpgroup index, warpgroup 1 its sub-roles on the warp index and
the election, and every region is closed up to its exits, `Common/Sites.lean`), not a role's. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5

noncomputable section

namespace MbarRow

/-- **Static check**: the final `ret` holds no mbarrier site, and the code ends there. -/
theorem tail_sites : regionOk kernel.code 3611 3612 [] = true ∧ kernel.code.length = 3612 := by
  decide +kernel

end MbarRow

/-- **Row `MbarRow.Place`**: an event of a launched lane that names an mbarrier is at a pc of a
role's code, and the lane is of that role. -/
@[expose]
def MbarRow.Place (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event} {l : Loc}, g < L.threads → X.get (g, k) = some e →
    MbarRow.Names e l →
    StartupAt e.pc ∨ Wg0At L g e.pc ∨ Wg1At L g e.pc ∨ MmaAt L g e.pc ∨ TmaAt L g e.pc ∨
      IndexAt L g e.pc ∨ DequantAt L g e.pc

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end

end

section

section
public section

/-! # The named-barrier classification rows: vocabulary

The words the rows of `Iface/Sync.lean` are written in; lanes and pc regions are the
mbarrier rows' (`MbarRow.warp`, `MbarRow.<Role>At`).

* **Uses.** `Cta e`: the startup's `bar.sync 0` (no thread count); `Sync e id n`: a `bar.sync` or
  `barrier.sync` of barrier `id` with `n` threads; `Everyone e pc`: `everyone_sync` (barrier 12,
  all 384 threads of the CTA, recorded without a count) at `pc`. The ids and counts of every site
  but pc 97 are registers: the row states their values, and its producer proves them (the moves
  are in `Data/Barriers.lean`).
* **The recorded count.** A row states the count the EVENT carries, not the code's operand:
  Core's `barTmpl` records an operand count `n` as `recCnt L.block n`, i.e. `none` when `n = 0`
  or `n = L.block` (384 here) and `some n` otherwise (`barTmpl_cnt`). So `everyone_sync`'s 384 is
  `none`, `wg0_sync`'s 128 is `some 128`, the warp-pair barriers' 64 are `some 64`
  (`recCnt_everyone`, `recCnt_nine`, `recCnt_pair`).
* **The static check.** `regionOk code lo hi sites` decides that the instructions of `[lo, hi)`
  with class `.barSync` or `.barArrive` are exactly the unguarded
  `sites`, each of its shape (`Shape.ok`: the immediate `bar.sync 0`, or a register id and count
  with the site's aligned flag). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.V5

noncomputable section

namespace BarRow

/-- The startup's `bar.sync 0` of the whole CTA, without a thread count. -/
@[expose]
def Cta (e : Event) : Prop := e.kind = .bar 0 none .sync

/-- A `bar.sync` or `barrier.sync` of barrier `id` with `n` threads. -/
@[expose]
def Sync (e : Event) (id n : Nat) : Prop := e.kind = .bar id (some n) .sync

/-- `everyone_sync` (barrier 12, all 384 threads of the CTA: recorded without a count,
`recCnt_everyone`) at `pc`. -/
@[expose]
def Everyone (e : Event) (pc : Nat) : Prop := e.pc = pc ∧ e.kind = .bar 12 none .sync

/-- The count a barrier event records for the operand count `n` in a CTA of `block` threads. -/
@[expose]
def recCnt (block n : Nat) : Option Nat := if n = 0 ∨ n = block then none else some n

/-- **The template records `recCnt`**: a valid `bar.sync` with a count operand reading `n`. -/
theorem barTmpl_cnt {L : Launch} {g : Nat} {t : TState} {a b : Opnd} {id n : BitVec 64}
    (ha : readBits L g t 32 a = .ok id) (hb : readBits L g t 32 b = .ok n)
    (hid : id.toNat < 16) (hn : n.toNat % 32 = 0) :
    barTmpl L g t a (some b) .sync = .bar id.toNat (next t) (recCnt L.block n.toNat) .sync := by
  simp only [barTmpl, ha, hb, recCnt, show ¬ 16 ≤ id.toNat by omega, ↓reduceIte, hn,
    reduceCtorEq, false_imp_iff, and_self]

/-- The shape of a barrier site's operation. -/
inductive Shape where
  /-- `bar.sync 0`, aligned, without a count. -/
  | cta
  /-- `bar.sync` (`aligned`) or `barrier.sync` (not `aligned`) with a register id and count. -/
  | sync (aligned : Bool)
  deriving DecidableEq, Repr

/-- Whether operation `op` has shape `s`. -/
@[expose]
def Shape.ok : Shape → Op → Bool
  | .cta, .barSync (.imm 0) a => a
  | .sync a, .barSyncN (.reg _) (.reg _) a' => a == a'
  | _, _ => false

/-- **The barrier sites of `[lo, hi)` are exactly `sites`**, each unguarded and of its shape. -/
@[expose]
def regionOk (code : List Instr) (lo hi : Nat) (sites : List (Nat × Shape)) : Bool :=
  let isBar := fun op => opEventClass op == .barSync || opEventClass op == .barArrive
  code.zipIdx.all (fun x => !(lo ≤ x.2 && x.2 < hi && isBar x.1.op) ||
      (x.1.guard.isNone && (sites.lookup x.2).any (fun s => s.ok x.1.op))) &&
    sites.all (fun s => lo ≤ s.1 && s.1 < hi &&
      (code[s.1]?).any (fun i => isBar i.op && s.2.ok i.op))

/-- **The row of a role whose one barrier site is `everyone_sync` at `pc`**: a barrier event of a
lane of the role (`At`) is that site's. -/
@[expose]
def EveryoneRow (L : Launch) (X : Execution) (At : Nat → Nat → Prop) (pc : Nat) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → At g e.pc →
    Execution.isBar e = true → Everyone e pc

end BarRow

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- iface: BarRow.Dequant producer=D status=row-proved domain=consistent ahead=1
public section

/-! # The dequant lanes: named-barrier row

The code of the dequant lanes (pcs 2606–3610) has one barrier site, `everyone_sync` at pc 3610
(`barrier.sync`, unaligned; checked on the code by `dequant_sites`), which every lane of the
role reaches at its end. The row: a barrier event of a lane of the role is that site's, of
barrier 12 of the whole CTA (384 threads, recorded without a count). Id and count are registers
(moved constants); the producer proves their values (`barRow_dequant`,
`Dequant/Export/Bar.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace BarRow

/-- **Static check**: the barrier sites of pcs 2606–3610 are `everyone_sync` at 3610. -/
theorem dequant_sites : regionOk kernel.code 2606 3611 [(3610, .sync false)] = true := by
  decide +kernel

end BarRow

/-- **Row `BarRow.Dequant`**: a barrier event of a lane of the role is `everyone_sync` at 3610. -/
@[expose]
def BarRow.Dequant (_P : Params) (L : Launch) (X : Execution) : Prop :=
  BarRow.EveryoneRow L X (DequantAt L) 3610

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: BarRow.Index producer=A status=row-proved domain=consistent ahead=1
public section

/-! # The index lanes: named-barrier row

The code of the index lanes (pcs 2332–2586) has one barrier site, `everyone_sync` at pc 2585
(`barrier.sync`, unaligned; checked on the code by `index_sites`), which every lane of the
role reaches at its end. The row: a barrier event of a lane of the role is that site's, of
barrier 12 with 384 threads. Id and count are registers (moved constants); the producer proves
their values. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace BarRow

/-- **Static check**: the barrier sites of pcs 2332–2586 are `everyone_sync` at 2585. -/
theorem index_sites : regionOk kernel.code 2332 2587 [(2585, .sync false)] = true := by
  decide +kernel

end BarRow

/-- **Row `BarRow.Index`**: a barrier event of a lane of the role is `everyone_sync` at 2585. -/
@[expose]
def BarRow.Index (_P : Params) (L : Launch) (X : Execution) : Prop :=
  BarRow.EveryoneRow L X (IndexAt L) 2585

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: BarRow.Mma producer=B status=row-proved domain=consistent ahead=1
public section

/-! # The MMA lane: named-barrier row

The code of the MMA lane (pcs 1850–2161) has one barrier site, `everyone_sync` at pc 2160
(`barrier.sync`, unaligned; checked on the code by `mma_sites`), which every lane of the
role reaches at its end. The row: a barrier event of a lane of the role is that site's, of
barrier 12 with 384 threads. Id and count are registers (moved constants); the producer proves
their values. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace BarRow

/-- **Static check**: the barrier sites of pcs 1850–2161 are `everyone_sync` at 2160. -/
theorem mma_sites : regionOk kernel.code 1850 2162 [(2160, .sync false)] = true := by
  decide +kernel

end BarRow

/-- **Row `BarRow.Mma`**: a barrier event of a lane of the role is `everyone_sync` at 2160. -/
@[expose]
def BarRow.Mma (_P : Params) (L : Launch) (X : Execution) : Prop :=
  BarRow.EveryoneRow L X (MmaAt L) 2160

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: BarRow.Startup producer=A status=row-proved domain=consistent ahead=1
public section

/-! # The startup: named-barrier row

Every thread runs the startup (pcs 0–102); its one barrier site is the `bar.sync 0` at pc 97
(`__syncthreads`, aligned, immediate id, no count; checked on the code by `startup_sites`). The
row: a barrier event of the startup is that site's, of barrier 0 without a thread count. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace BarRow

/-- **Static check**: the barrier sites of pcs 0–102 are the `bar.sync 0` at 97. -/
theorem startup_sites : regionOk kernel.code 0 103 [(97, .cta)] = true := by
  decide +kernel

end BarRow

/-- **Row `BarRow.Startup`**: a barrier event of the startup is the `bar.sync 0` at 97. -/
@[expose]
def BarRow.Startup (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → StartupAt e.pc →
    Execution.isBar e = true → e.pc = 97 ∧ BarRow.Cta e

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: BarRow.Tma producer=A status=row-proved domain=consistent ahead=1
public section

/-! # The TMA lane: named-barrier row

The code of the TMA lane (pcs 2162–2331) has one barrier site, `everyone_sync` at pc 2330
(`barrier.sync`, unaligned; checked on the code by `tma_sites`), which every lane of the
role reaches at its end. The row: a barrier event of a lane of the role is that site's, of
barrier 12 with 384 threads. Id and count are registers (moved constants); the producer proves
their values.

**Proved** by lane A: `barRow_tma` (`Tma/Export/Bar.lean`, from `tma_bar`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace BarRow

/-- **Static check**: the barrier sites of pcs 2162–2331 are `everyone_sync` at 2330. -/
theorem tma_sites : regionOk kernel.code 2162 2332 [(2330, .sync false)] = true := by
  decide +kernel

end BarRow

/-- **Row `BarRow.Tma`**: a barrier event of a lane of the role is `everyone_sync` at 2330. -/
@[expose]
def BarRow.Tma (_P : Params) (L : Launch) (X : Execution) : Prop :=
  BarRow.EveryoneRow L X (TmaAt L) 2330

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: BarRow.Wg0 producer=W1 status=row-proved domain=consistent ahead=1
public section

/-! # Warpgroup 0: named-barrier row

Warpgroup 0's code (pcs 103–1841, warps 0–3) has ten barrier sites (`wg0Sites`, checked on the
code by `wg0_sites`), all with register ids and counts:

* `wg0_sync` (barrier 9, 128 threads; `bar.sync`, aligned) at the eight pcs of `wg0NineSites`;
* the warp-pair barrier at pc 475 (`bar.sync`, aligned): barrier `10 + warp % 2` (10 for warps 0
  and 2, 11 for warps 1 and 3), 64 threads; the id is computed (`or.b32` of `10` and the warp
  index's parity, pcs 241–242), the only one that is not a moved constant;
* `everyone_sync` (barrier 12, 384 threads; `barrier.sync`, unaligned) at pc 1835: its count
  register holds the CTA's size, so its event carries no count (`barTmpl`).

The values are the producer's to prove (the moves and the computed id are in
`Data/Barriers.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace BarRow

/-- The `wg0_sync` sites. -/
@[expose]
def wg0NineSites : List Nat := [256, 569, 1154, 1156, 1342, 1502, 1659, 1817]

/-- Warpgroup 0's barrier sites. -/
@[expose]
def wg0Sites : List (Nat × Shape) :=
  (475, .sync true) :: (1835, .sync false) :: wg0NineSites.map fun pc => (pc, .sync true)

/-- **Static check**: the barrier sites of pcs 103–1841 are `wg0Sites`. -/
theorem wg0_sites : regionOk kernel.code 103 1842 wg0Sites = true := by
  decide +kernel

/-- **The barrier uses of warpgroup 0**, event `e` of lane `g`. -/
@[expose]
def Wg0Use (L : Launch) (g : Nat) (e : Event) : Prop :=
  (e.pc ∈ wg0NineSites ∧ Sync e 9 128) ∨ (e.pc = 475 ∧ Sync e (10 + warp L g % 2) 64) ∨
    Everyone e 1835

end BarRow

/-- **Row `BarRow.Wg0`**: a barrier event of a lane of warpgroup 0 is one of `Wg0Use`. -/
@[expose]
def BarRow.Wg0 (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → Wg0At L g e.pc →
    Execution.isBar e = true → BarRow.Wg0Use L g e

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: BarRow.Wg1 producer=A status=row-proved domain=consistent ahead=1
public section

/-! # Warpgroup 1's idle code: named-barrier row

Warpgroup 1's idle code (pcs 2587–2605: warp 6 and the lanes of warps 4, 5 that lost their
election) has one barrier site, `everyone_sync` at pc 2604 (`barrier.sync`, unaligned; checked on
the code by `wg1_sites`); its head (pcs 1842–1849) has none (`wg1Head_sites`). The row: a barrier
event of a lane of the role is that site's, of barrier 12 with 384 threads. Id and count are
registers (moved constants); the producer proves their values. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace BarRow

/-- **Static check**: the barrier sites of pcs 2587–2605 are `everyone_sync` at 2604. -/
theorem wg1_sites : regionOk kernel.code 2587 2606 [(2604, .sync false)] = true := by
  decide +kernel

end BarRow

/-- **Row `BarRow.Wg1`**: a barrier event of a lane of the role is `everyone_sync` at 2604. -/
@[expose]
def BarRow.Wg1 (_P : Params) (L : Launch) (X : Execution) : Prop :=
  BarRow.EveryoneRow L X (Wg1At L) 2604

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: BarRow.Place producer=A status=row-proved domain=consistent ahead=1
public section

/-! # The named-barrier classification rows of every role

The rows `BarRow.<Role>` (`Iface/Sync.lean`) classify the barrier events of a lane of
a role at a pc of the role's code, over the regions of the mbarrier rows (`Iface/Sync.lean`).
The sixteen sites, by role:

| role | pcs | sites |
| - | - | - |
| `Startup` | 0–102 | 97 (`bar.sync 0`) |
| `Wg0` | 103–1841 | 9 at the eight `wg0NineSites`; `10 + warp % 2` at 475; 12 at 1835 |
| `Wg1` | 1842–1849, 2587–2605 | 12 at 2604 |
| `Mma` | 1850–2161 | 12 at 2160 |
| `Tma` | 2162–2331 | 12 at 2330 |
| `Index` | 2332–2586 | 12 at 2585 |
| `Dequant` | 2606–3610 | 12 at 3610 |

The final `ret` at 3611 holds none (`bar_tail_sites`). **`BarRow.Place`** joins them: a barrier
event of a launched lane is at a pc of one role's range whose lane condition the lane meets (the
dispatch's fact, as `MbarRow.Place`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace BarRow

end BarRow

/-- **Row `BarRow.Place`**: a barrier event of a launched lane is at a pc of a role's code, and
the lane is of that role. -/
@[expose]
def BarRow.Place (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e →
    Execution.isBar e = true →
    StartupAt e.pc ∨ Wg0At L g e.pc ∨ Wg1At L g e.pc ∨ MmaAt L g e.pc ∨ TmaAt L g e.pc ∨
      IndexAt L g e.pc ∨ DequantAt L g e.pc

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end

end

section

public section

/-! # One elected lane per CTA: the common form

An election fact of a single-lane role (MMA or TMA) identifies a unique lane per CTA with events
at pcs where `On` holds after the role's election (`OneLane`). Each event is of the CTA's lane
`laneOn` (`laneOn_eq`). The events are not undefined behaviour: a lane that lost the election
may fault on its way to the idle code at a pc of the role (the crossing's local instructions),
and its machine does not see that pc. These are election facts, not classification rows: they
are not checked against the code, and each file states which exports of its producer imply it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {L : Launch} {X : Execution}

/-- Two lanes of one CTA with events where `On` holds, not undefined behaviour, are one lane. -/
@[expose]
def OneLane (L : Launch) (X : Execution) (On : Nat → Nat → Prop) : Prop :=
  ∀ {g g' k k' : Nat} {e e' : Event}, X.get (g, k) = some e → X.get (g', k') = some e' →
    (∀ f, e.kind ≠ .ub f) → (∀ f, e'.kind ≠ .ub f) →
    On g e.pc → On g' e'.pc → g / L.block = g' / L.block → g = g'

open Classical in
/-- The lane of CTA `c` with an event where `On` holds, not undefined behaviour (`0` when none
has). -/
@[expose]
def laneOn (L : Launch) (X : Execution) (On : Nat → Nat → Prop) (c : Nat) : Nat :=
  if h : ∃ y k e, X.get (y, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ On y e.pc ∧ y / L.block = c
  then Classical.choose h
  else 0

/-- **A lane with an event where `On` holds is its CTA's `laneOn`.** -/
theorem laneOn_eq {On : Nat → Nat → Prop} (hO : OneLane L X On) {y k : Nat} {e : Event}
    (he : X.get (y, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (hat : On y e.pc) :
    y = laneOn L X On (y / L.block) := by
  have hex : ∃ y' k e, X.get (y', k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ On y' e.pc ∧
      y' / L.block = y / L.block :=
    ⟨y, k, e, he, hu, hat, rfl⟩
  unfold laneOn
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨k', e', he', hu', hat', hc⟩ := Classical.choose_spec hex
  exact hO he he' hu hu' hat hat' hc.symm

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MmaOne producer=B status=row-proved domain=consistent
public section

/-! # One MMA lane per CTA (election fact, producer B)

Warp 4 elects at pc 1853 (`code_elect_6`, full mask); the losers walk to the idle code (pcs
2587 on), so only the winner has events at the MMA pcs after the election (`MmaOn`: `MmaAt` and
`1853 < pc`). `MmaOne` says two lanes of one CTA with such events are one lane.

**Proved** by lane B: `mmaOne` (`Mma/Export/Elect.lean`). An event (not undefined behaviour) of
lane `g` at an `MmaOn` pc follows `g`'s election at pc 1853 with the full mask whose leader is
`g`'s own lane (`mma_won`, `Common/MmaWon.lean`: a loser is handed back to the idle code and the
thread machine never leaves it); two such lanes of warp 4 of one CTA are one lane by
`elect_winner` (`Lemmas/Kernel/ElectSource.lean`). Not a classification row (not `ahead`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- Lane `g` at `pc` is in the MMA code after the election. -/
@[expose]
def MmaOn (L : Launch) (g pc : Nat) : Prop := MbarRow.MmaAt L g pc ∧ 1853 < pc

/-- **One MMA lane per CTA**: two lanes of one CTA with events (not undefined behaviour) at MMA
pcs after the election are one lane. -/
@[expose]
def MmaOne (L : Launch) (X : Execution) : Prop := OneLane L X (MmaOn L)

/-- The MMA lane of CTA `c`. -/
abbrev mmaLane (L : Launch) (X : Execution) (c : Nat) : Nat := laneOn L X (MmaOn L) c

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: TmaOne producer=A status=row-proved domain=consistent
public section

/-! # One TMA lane per CTA (election fact, producer A)

Warp 5 elects at pc 2165 (`code_elect_7`, full mask); the losers walk to the idle code (pcs
2587 on), so only the winner has events at the TMA pcs after the election (`TmaOn`: `TmaAt` and
`2165 < pc`). `TmaOne` says two lanes of one CTA with such events are one lane.

**Proved** by lane A: `tmaOne` (`Tma/Export/Elect.lean`). An event (not undefined behaviour) of
lane `g` at a `TmaOn` pc follows `g`'s election at pc 2165 with the full mask whose leader is
`g`'s own lane (`tma_won`, `Common/TmaWon.lean`: a loser is handed back to the idle code and the
thread machine never leaves it); two such lanes of warp 5 of one CTA are one lane by
`elect_winner` (`Lemmas/Kernel/ElectSource.lean`). Not a classification row (not `ahead`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

/-- Lane `g` at `pc` is in the TMA code after the election. -/
@[expose]
def TmaOn (L : Launch) (g pc : Nat) : Prop := MbarRow.TmaAt L g pc ∧ 2165 < pc

/-- **One TMA lane per CTA**: two lanes of one CTA with events at TMA pcs after the election
are one lane. -/
@[expose]
def TmaOne (L : Launch) (X : Execution) : Prop := OneLane L X (TmaOn L)

/-- The TMA lane of CTA `c`. -/
abbrev tmaLane (L : Launch) (X : Execution) (c : Nat) : Nat := laneOn L X (TmaOn L) c

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end
