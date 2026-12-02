-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.TensorParamNames
public import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
public import Kernels.FlashKdaFwd.Proof.Ref.TensorLoad
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
public import Kernels.FlashKdaFwd.Proof.Ref.Startup_Inv
public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib
import Kernels.FlashKdaFwd.Proof.Ref.PointerRunProofsV5
public import Kernels.FlashKdaFwd.Proof.Ref.Store_Inv
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
import Lemmas.V5.Core.Tmpl
public import Kernels.FlashKdaFwd.Proof.Ref.Swizzle
public import Kernels.FlashKdaFwd.Proof.Ref.StoreTransitions
public import Kernels.FlashKdaFwd.Proof.Ref.EpilogueTransitions

/-! # Epilogue invariant and local transitions -/

section

public section

/-! # Epilogue phase: the entry condition

The epilogue is what every thread of a thread block does after the tile loops, instructions
3113 to 3835: a `bar.sync 0`; in a compute thread the 128 stores of its carry registers into the
FP32 state buffer; a proxy fence and a second `bar.sync 0`; in the store leader the 16 tensor
stores of the final state with a group commit and a group wait; a third `bar.sync 0` and `ret`.

Its entry is the state at the site `bar_7` (instruction 3113, the first of the three
`bar.sync 0`), **before** that barrier's event. Every thread reaches it, from one of the three
tile-loop phases, by role (`Ref/Common.lean`: the index of a thread in its block is `tid g`):

* a **compute thread** (`tid g < 128`) from the Compute phase (instructions 2106 to 2944);
* a thread of the **load warp** (`128 ≤ tid g < 160`) from the Producer phase (1403 to 2105);
* a thread of the **store warp** (`160 ≤ tid g`) from the Store phase (2945 to 3112).

All three arrive through the two instructions 3111 and 3112, which read the thread index again
(`mov.u32 %r1736, %tid.x`) and compare it with 127 (`setp.gt.u32 %p77, %r1736, 127`).

This file states what the epilogue needs there (`W n` is the 64-bit word of the number `n`;
a register is named by its id in the generated thread machine, `%rN` is `306 + N`):

* `Entry P g d`: the registers. `%r1736` (id 2042) holds the thread index and `%p77` says
  whether the thread is outside the compute warps, for every role. The flag `%r180` (id 486) of
  the election at instruction 312 (1 in lane 0 of a warp, else 0) is asked **of the store warp
  only**: it is live at `bar_7` for every role, but the code reads it only to decide whether a
  thread of the store warp is the store leader (instructions 3768 to 3777: `%p82 = (role ≠ 2) ∨
  (%r180 = 0)` skips the tensor stores), so a compute thread and a thread of the load warp
  need no fact about it. The 128 carry registers of a compute thread are data: the epilogue
  stores whatever they hold and asks nothing of them here. The tensor-map pointer `%rd14` of
  the store warp has a static kind in the machine and needs no fact.
* `In P X g k0 d`: the entry condition before the thread's event `k0`: `Entry`, and the one
  count the epilogue's own ledger starts from: the thread has made six `bar.sync 0` (at the
  instructions 85, 110, 379, 620, 621 and 1402).

Every other count of earlier events that a contract asks of a thread in the epilogue (named
barriers, matrix events, polls and arrivals per mbarrier, …) is not part of the entry
condition: no event of the epilogue belongs to these classes, `Exports.lean` proves that such a
count is the same at every position of the epilogue as at the entry (`count_in`, `count_exit`),
and each export that needs one takes it as a hypothesis about the first `k0` events.

`entry_of_compute`, `entry_of_load`, `entry_of_store` build the entry condition from the facts
the three tile-loop phases have at their exits. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref

noncomputable section

/-- **The state at the entry of the epilogue**: the site `bar_7` (instruction 3113), before its
event. `%r1736` is the thread index, `%p77` says that it is above 127, and in the store warp
`%r180` is the election flag of the thread's lane. -/
structure Entry (P : Params) (g : Nat) (d : D) : Prop where
  site : d.site = .bar 7
  index : d.w 2042 = W (tid g)
  role : d.p 77 = decide (127 < tid g)
  elected : 160 ≤ tid g → d.w 486 = W (if lane g = 0 then 1 else 0)

/-- **The entry condition of the epilogue** before the thread's event `k0`: the registers of
`Entry`, and six earlier `bar.sync 0`. -/
@[expose]
def In (P : Params) (X : Execution) (g k0 : Nat) (d : D) : Prop :=
  Entry P g d ∧ ((X.tr g).take k0).countP (Execution.isBarId 0) = 6

variable {P : Params} {g : Nat} {d : D}

/-- The entry condition of a compute thread, from the exit of the Compute phase: `%p77` is
false. -/
theorem entry_of_compute (hr : tid g < 128) (hs : d.site = .bar 7) (ht : d.w 2042 = W (tid g))
    (hp : d.p 77 = false) : Entry P g d :=
  ⟨hs, ht, by rw [hp]; exact (decide_eq_false (by omega)).symm, fun h => by omega⟩

/-- The entry condition of a thread of the load warp, from the exit of the Producer phase
(`Producer.Exit`: its fields `site`, `tid`, `p77`). -/
theorem entry_of_load (hr : warp g = 4) (hs : d.site = .bar 7) (ht : d.w 2042 = W (tid g))
    (hp : d.p 77 = true) : Entry P g d := by
  have h := (warp_eq4_iff g).mp hr
  exact ⟨hs, ht, by rw [hp]; exact (decide_eq_true (by omega)).symm, fun h' => by omega⟩

/-- The entry condition of a thread of the store warp, from the exit of the Store phase
(`Store.Exit`: its fields `site`, `tid'`, `role` and `keep.elected`). -/
theorem entry_of_store (hr : warp g = 5) (hs : d.site = .bar 7) (ht : d.w 2042 = W (tid g))
    (hp : d.p 77 = true) (he : d.w 486 = W (if lane g = 0 then 1 else 0)) : Entry P g d := by
  have h := (warp_eq5_iff g).mp hr
  exact ⟨hs, ht, by rw [hp]; exact (decide_eq_true (by omega)).symm, fun _ => he⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

end

public section

/-! # Tables of the Epilogue phase

The 128 stores of a compute thread's carry registers into the FP32 state buffer (instructions
3132 to 3767, one every five instructions) and the 16 tensor stores of the final state
(instructions 3786 to 3831, one every three) differ only in constants. For store `j < 128`:

* `stPtr j`: the register that holds the store's address (a generic shared pointer);
* `stSrc j`: the carry register it stores;
* `stOff j`: the offset from the thread's base pointer, before the swizzle: `32768` (the start
  of the buffer in the block's shared window) plus `spread (stClass j)`;
* `stClass j`: the number of the store's *class*, whose seven bits are the bits 5, 8, 9 and
  12 to 15 of the offset (`spread`); the other bits of an entry's offset come from the thread;
* `stOfClass c`: the store of class `c` (the inverse table).

For tensor store `i < 16`: `tsSrc i` is the register with the shared source address and
`tsCoord i` the register with the first coordinate. Register ids are those of the generated
thread machine (`%rN` is `306 + N`, `%rdN` is `2246 + N`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

/-- The offset of class `c`: its bits at the positions 5, 8, 9 and 12 to 15. -/
@[expose]
def spread (c : Nat) : Nat := 32 * (c % 2) + 256 * (c / 2 % 4) + 4096 * (c / 8)

/-- The address register of store `j`. -/
@[expose]
def stPtr (j : Nat) : Nat :=
    [2901, 2905, 2909, 2913, 2917, 2921, 2925, 2929, 2933, 2937, 2941, 2945, 2949, 2953, 2957,
     2961, 2965, 2969, 2973, 2977, 2981, 2985, 2989, 2993, 2997, 3001, 3005, 3009, 3013, 3017,
     3021, 3025, 3029, 3033, 3037, 3041, 3045, 3049, 3053, 3057, 3061, 3065, 3069, 3073, 3077,
     3081, 3085, 3089, 3093, 3097, 3101, 3105, 3109, 3113, 3117, 3121, 3125, 3129, 3133, 3137,
     3141, 3145, 3149, 3153, 3157, 3161, 3165, 3169, 3173, 3177, 3181, 3185, 3189, 3193, 3197,
     3201, 3205, 3209, 3213, 3217, 3221, 3225, 3229, 3233, 3237, 3241, 3245, 3249, 3253, 3257,
     3261, 3265, 3269, 3273, 3277, 3281, 3285, 3289, 3293, 3297, 3301, 3305, 3309, 3313, 3317,
     3321, 3325, 3329, 3333, 3337, 3341, 3345, 3349, 3353, 3357, 3361, 3365, 3369, 3373, 3377,
     3381, 3385, 3389, 3393, 3397, 3401, 3405, 3409].getD j 0

/-- The source register of store `j`. -/
@[expose]
def stSrc (j : Nat) : Nat :=
    [2213, 2212, 2211, 2210, 2209, 2208, 2207, 2206, 2205, 2204, 2203, 2202, 2201, 2200, 2199,
     2198, 2197, 2196, 2195, 2194, 2193, 2192, 2191, 2190, 2189, 2188, 2187, 2186, 2185, 2184,
     2183, 2182, 2181, 2180, 2179, 2178, 2177, 2176, 2175, 2174, 2173, 2172, 2171, 2170, 2169,
     2168, 2167, 2166, 2165, 2164, 2163, 2162, 2161, 2160, 2159, 2158, 2157, 2156, 2155, 2154,
     2153, 2152, 2151, 2150, 2149, 2148, 2147, 2146, 2145, 2144, 2143, 2142, 2141, 2140, 2139,
     2138, 2137, 2136, 2135, 2134, 2133, 2132, 2131, 2130, 2129, 2128, 2127, 2126, 2125, 2124,
     2123, 2122, 2121, 2120, 2119, 2118, 2214, 2215, 2216, 2217, 2218, 2219, 2220, 2221, 2222,
     2223, 2224, 2225, 2226, 2227, 2228, 2229, 2230, 2231, 2232, 2233, 2234, 2235, 2236, 2237,
     2238, 2239, 2240, 2241, 2242, 2243, 2244, 2245].getD j 0

/-- The offset of store `j` from the thread's base pointer. -/
@[expose]
def stOff (j : Nat) : Nat :=
    [32768, 32800, 36864, 36896, 33024, 33056, 37120, 37152, 33280, 33312, 37376, 37408, 33536,
     33568, 37632, 37664, 40960, 40992, 45056, 45088, 41216, 41248, 45312, 45344, 41472, 41504,
     45568, 45600, 41728, 41760, 45824, 45856, 49152, 49184, 53248, 53280, 49408, 49440, 53504,
     53536, 49664, 49696, 53760, 53792, 49920, 49952, 54016, 54048, 57344, 57376, 61440, 61472,
     57600, 57632, 61696, 61728, 57856, 57888, 61952, 61984, 58112, 58144, 62208, 62240, 65536,
     65568, 69632, 69664, 65792, 65824, 69888, 69920, 66048, 66080, 70144, 70176, 66304, 66336,
     70400, 70432, 73728, 73760, 77824, 77856, 73984, 74016, 78080, 78112, 74240, 74272, 78336,
     78368, 74496, 74528, 78592, 78624, 81920, 81952, 86016, 86048, 82176, 82208, 86272, 86304,
     82432, 82464, 86528, 86560, 82688, 82720, 86784, 86816, 90112, 90144, 94208, 94240, 90368,
     90400, 94464, 94496, 90624, 90656, 94720, 94752, 90880, 90912, 94976, 95008].getD j 0

/-- The class of store `j`. -/
@[expose]
def stClass (j : Nat) : Nat :=
    [0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15, 16, 17, 24, 25, 18, 19, 26, 27, 20,
     21, 28, 29, 22, 23, 30, 31, 32, 33, 40, 41, 34, 35, 42, 43, 36, 37, 44, 45, 38, 39, 46, 47,
     48, 49, 56, 57, 50, 51, 58, 59, 52, 53, 60, 61, 54, 55, 62, 63, 64, 65, 72, 73, 66, 67, 74,
     75, 68, 69, 76, 77, 70, 71, 78, 79, 80, 81, 88, 89, 82, 83, 90, 91, 84, 85, 92, 93, 86, 87,
     94, 95, 96, 97, 104, 105, 98, 99, 106, 107, 100, 101, 108, 109, 102, 103, 110, 111, 112,
     113, 120, 121, 114, 115, 122, 123, 116, 117, 124, 125, 118, 119, 126, 127].getD j 0

/-- The store of class `c`. -/
@[expose]
def stOfClass (c : Nat) : Nat :=
    [0, 1, 4, 5, 8, 9, 12, 13, 2, 3, 6, 7, 10, 11, 14, 15, 16, 17, 20, 21, 24, 25, 28, 29, 18,
     19, 22, 23, 26, 27, 30, 31, 32, 33, 36, 37, 40, 41, 44, 45, 34, 35, 38, 39, 42, 43, 46, 47,
     48, 49, 52, 53, 56, 57, 60, 61, 50, 51, 54, 55, 58, 59, 62, 63, 64, 65, 68, 69, 72, 73, 76,
     77, 66, 67, 70, 71, 74, 75, 78, 79, 80, 81, 84, 85, 88, 89, 92, 93, 82, 83, 86, 87, 90, 91,
     94, 95, 96, 97, 100, 101, 104, 105, 108, 109, 98, 99, 102, 103, 106, 107, 110, 111, 112,
     113, 116, 117, 120, 121, 124, 125, 114, 115, 118, 119, 122, 123, 126, 127].getD c 0

/-- The shared source register of tensor store `i`. -/
@[expose]
def tsSrc (i : Nat) : Nat :=
    [2054, 2057, 2059, 2061, 2063, 2065, 2067, 2069, 2071, 2073, 2075, 2077, 2079, 2081, 2083,
     2085].getD i 0

/-- The first coordinate register of tensor store `i`. -/
@[expose]
def tsCoord (i : Nat) : Nat :=
    [2055, 2058, 2060, 2062, 2064, 2066, 2068, 2070, 2072, 2074, 2076, 2078, 2080, 2082, 2084,
     2086].getD i 0

/-- The offset of a store is the start of the buffer plus the offset of its class. -/
theorem stOff_eq : ∀ j : Fin 128, stOff j.val = 32768 + spread (stClass j.val) := by
  decide +kernel

theorem stClass_lt : ∀ j : Fin 128, stClass j.val < 128 := by decide +kernel

/-- Every class has its store. -/
theorem stOfClass_spec :
    ∀ c : Fin 128, stOfClass c.val < 128 ∧ stClass (stOfClass c.val) = c.val := by
  decide +kernel

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

end

public section

/-! # Epilogue phase: positions, closed-form events and the invariant (statements)

The epilogue (instructions 3113 to 3835) has no loop and one branch per role, so a thread
passes a fixed sequence of sites, by its role:

* a **compute thread** (`tid g < 128`): `bar7`, the 128 stores `st 0` … `st 127`, `fence`,
  `bar8`, `bar9`, `exit` (133 events);
* the **store leader** (`tid g = 160`, lane 0 of the store warp): `bar7`, `fence`, `bar8`, the
  16 tensor stores `ts 0` … `ts 15`, `commit`, `bwait`, `bar9`, `exit` (23 events);
* every **other thread** (the load warp and the lanes 1 to 31 of the store warp): `bar7`,
  `fence`, `bar8`, `bar9`, `exit` (5 events).

Definitions (`W n` is the 64-bit word of the number `n`; `S` the address `P.sharedBase` of the
kernel's shared memory in the block's window; registers by their id in the generated machine):

* `Pos`, `Pos.site`: the positions and their sites. `OnPath g pos`: the position is one of the
  thread's role. `ord g pos`: the ordinal of the position in the role's sequence, so that the
  thread is at `pos` before its event `k0 + ord g pos` when it entered the epilogue before its
  event `k0`.
* `swzN a`: the *swizzle* of a shared address: bit 4 is flipped when bit 7 is set (the code's
  `a xor ((a >> 3) and 16)`); the tensor maps of the state use the same permutation.
* `carryBase t`: the offset of the base pointer of compute thread `t` (four times the index
  that instructions 3115 to 3123 compute from the thread index: the warp in bits 10 and 11,
  the lane's two low bits in bits 6 and 7, its three high bits in bits 2 to 4).
* `stAddr P g j`: the shared address that store `j` of compute thread `g` writes: the swizzle
  of `S + carryBase (tid g) + stOff j` (`stOff` is the table of `Tables.lean`: `32768` plus the
  bits 5, 8, 9, 12 to 15 of the store's class).
* `finalOwner P l`: the compute thread whose stores write the byte `l` of the buffer.
* `finalSpec P L g i`: the `i`-th tensor store of the final state: through the map of parameter
  object 9, 8 key columns from column `8 i` of the 128 rows of plane `H * seq + head`, from the
  4096 bytes at offset `32768 + 4096 i` of the block's window.
* `Ev P L g pos e`: **the event of a position, in closed form.** No alternative is an
  undefined-behaviour event.
* `AtPos P g pos d`: the registers of the state at a position: the role facts, the thread's
  base pointer and the address register at a store (opaque slots `d.x r` that hold a generic
  shared pointer into the block's own window), the operand registers at a tensor store, the two
  flags that decide the branch after `bar8`.
* `bars pos`: the number of `bar.sync 0` the thread has made before the position: 6, 7, 8, 9.
* `Trail P L X g k0 pos`: **the history**: every earlier position `q` of the thread's role was
  passed at event `k0 + ord g q`, the event there was `Ev … q`, and `bars q` barriers preceded
  it.
* `Quiet P L g c`: the class `c` of events contains no event of the epilogue.
* `Inv P L X g k0 k d`: **the invariant** before the thread's event `k`, for a thread that
  entered the epilogue before its event `k0`: the state is at a position `pos` with its
  registers, `k = k0 + ord g pos`, the thread has made `bars pos` `bar.sync 0`, the history,
  and every quiet class has as many events among the first `k` as among the first `k0`. There
  is no exit condition: the phase ends with the thread's `ret`.
* `InvW P X g k0 k d`: the part of the invariant without the history and the counts of the
  other classes; it is what holds at the state after the thread's last event. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

/-! ### Positions -/

/-- The positions of the epilogue: its sites. -/
inductive Pos where
  /-- The first `bar.sync 0` (3113): the entry. -/
  | bar7
  /-- Store `j` of a compute thread (instruction `3132 + 5 j`). -/
  | st (j : Fin 128)
  /-- The proxy fence (3774). -/
  | fence
  /-- The second `bar.sync 0` (3775). -/
  | bar8
  /-- Tensor store `i` of the store leader (instruction `3786 + 3 i`). -/
  | ts (i : Fin 16)
  /-- The group commit (3832). -/
  | commit
  /-- The group wait (3833). -/
  | bwait
  /-- The third `bar.sync 0` (3834). -/
  | bar9
  /-- `ret` (3835). -/
  | exit
@[expose] section
deriving instance DecidableEq for Pos
end

/-- The site of a position. -/
@[expose]
def Pos.site : Pos → Site
  | .bar7 => .bar 7
  | .st j => .store ⟨18 + j.val, by omega⟩
  | .fence => .fenceProxy 3
  | .bar8 => .bar 8
  | .ts i => .tensorCopy ⟨242 + i.val, by omega⟩
  | .commit => .bulkCommit 1
  | .bwait => .bulkWait 1
  | .bar9 => .bar 9
  | .exit => .exit 0

/-- The position is one of the role of thread `g`: only a compute thread stores its carries,
only the store leader issues the tensor stores. -/
@[expose]
def OnPath (g : Nat) : Pos → Prop
  | .st _ => tid g < 128
  | .ts _ | .commit | .bwait => tid g = 160
  | _ => True

/-- The ordinal of a position in the sequence of the role of thread `g`. -/
@[expose]
def ord (g : Nat) : Pos → Nat
  | .bar7 => 0
  | .st j => 1 + j.val
  | .fence => if tid g < 128 then 129 else 1
  | .bar8 => if tid g < 128 then 130 else 2
  | .ts i => 3 + i.val
  | .commit => 19
  | .bwait => 20
  | .bar9 => if tid g < 128 then 131 else if tid g = 160 then 21 else 3
  | .exit => if tid g < 128 then 132 else if tid g = 160 then 22 else 4

/-- The `bar.sync 0` a thread has made before a position. -/
@[expose]
def bars : Pos → Nat
  | .bar7 => 6
  | .st _ | .fence | .bar8 => 7
  | .ts _ | .commit | .bwait | .bar9 => 8
  | .exit => 9

/-! ### Addresses -/

/-- The swizzle of a shared address: bit 4 is flipped when bit 7 is set. -/
@[expose]
def swzN (a : Nat) : Nat :=
  if a / 128 % 2 = 1 then (if a / 16 % 2 = 0 then a + 16 else a - 16) else a

/-- The offset of the base pointer of compute thread `t` from `shared_mem`. -/
@[expose]
def carryBase (t : Nat) : Nat := 1024 * (t / 32) + 64 * (t % 4) + 4 * (t % 32 / 4)

/-- **The shared address that store `j` of compute thread `g` writes** (four bytes). -/
@[expose]
def stAddr (P : Params) (g j : Nat) : Nat :=
  swzN (P.sharedBase + carryBase (tid g) + stOff j)

/-- **The compute thread that writes the byte `l` of the FP32 state buffer** in the epilogue
(its index in the block): undo the swizzle and read the thread's bits off the offset. -/
@[expose]
def finalOwner (P : Params) (l : Loc) : Nat :=
  32 * ((swzN l.addr - P.sharedBase - 32768) / 1024 % 4) +
    4 * ((swzN l.addr - P.sharedBase - 32768) / 4 % 8) +
    (swzN l.addr - P.sharedBase - 32768) / 64 % 4

/-- **The `i`-th tensor store of the final state** by the store leader `g`: through the map of
parameter object 9 at the coordinates `(8 i, 0, H * seq + head)` (key column, row, plane), from
byte `32768 + 4096 i` of the shared window of the thread's block; a tile store without
reduction. It is `Ref/TensorStore.lean: storeSpec P (g / L.block) 9 [8 * i, 0, H * seq + head]
(S + (32768 + 4096 * i))` (`Shapes.lean: finalSpec_eq`); it is written out here so that this
file does not depend on that one. -/
@[expose]
def finalSpec (P : Params) (L : Launch) (g i : Nat) : TensorStore.Spec :=
  ⟨⟨(preMap P 9).1, (preMap P 9).2,
    fun axis => (([8 * i, 0, P.heads * seqOf P g + headOf P g].getD axis.val 0 : Nat) : Int),
    ⟨.shared, g / L.block, P.sharedBase + (32768 + 4096 * i)⟩, none⟩, none⟩

/-! ### Events -/

/-- **The event of a position**, in closed form. -/
@[expose]
def Ev (P : Params) (L : Launch) (g : Nat) : Pos → Event → Prop
  | .bar7, e => e = ⟨3113, .bar 0 none .sync⟩
  | .st j, e => ∃ bs, e = ⟨(Pos.st j).site.pc,
      .wr { loc := ⟨.shared, g / L.block, stAddr P g j.val⟩, size := 4 } bs⟩
  | .fence, e => e = ⟨3774, .fenceProxy (.async (some (.shared .cta))) none⟩
  | .bar8, e => e = ⟨3775, .bar 0 none .sync⟩
  | .ts i, e => e = ⟨(Pos.ts i).site.pc,
      .tensorStore (P.objectBase 9) (finalSpec P L g i.val)⟩
  | .commit, e => e = ⟨3832, .bulkCommit⟩
  | .bwait, e => e = ⟨3833, .bulkWait .read 0⟩
  | .bar9, e => e = ⟨3834, .bar 0 none .sync⟩
  | .exit, e => e = ⟨3835, .exit⟩

/-! ### Register facts -/

/-- The generic pointer to byte `a` of the shared window of the block of thread `g`, as the
machine holds it in an opaque slot. -/
abbrev ownPtr (g a : Nat) : Value := .ptr 64 true (.shared (cta g) (cta g)) (W a)

/-- **The flags that decide the branch after the second barrier**: `%p81` says that the thread
is outside the store warp, and in the store warp `%p78` says that the lane was not elected
(`%r180 = 0`), so `%p82 = %p81 ∨ %p78` is false exactly for the store leader. -/
@[expose]
def Flags (g : Nat) (d : D) : Prop :=
  d.p 81 = decide (tid g < 160) ∧ (160 ≤ tid g → d.p 78 = decide (lane g ≠ 0))

/-- **The registers at a position.** -/
@[expose]
def AtPos (P : Params) (g : Nat) : Pos → D → Prop
  -- 3113: `%r1736` is the thread index, `%p77` the role; `%r180` in the store warp
  | .bar7, d => d.w 2042 = W (tid g) ∧ d.p 77 = decide (127 < tid g) ∧
      (160 ≤ tid g → d.w 486 = W (if lane g = 0 then 1 else 0))
  -- a store: the base pointer `%rd651` and the address register of the store
  | .st j, d => tid g < 128 ∧ d.w 2042 = W (tid g) ∧
      d.x 2897 = ownPtr g (P.sharedBase + carryBase (tid g)) ∧
      d.x (stPtr j.val) = ownPtr g (stAddr P g j.val)
  | .fence, d => Flags g d
  | .bar8, d => Flags g d
  -- a tensor store: `%r1783` = `S`, the zero coordinate `%r1749`, the plane `%r1750`, the
  -- source address and the first coordinate of this store
  | .ts i, d => tid g = 160 ∧ d.w 2089 = W P.sharedBase ∧ d.w 2055 = W 0 ∧
      d.w 2056 = W (P.heads * seqOf P g + headOf P g) ∧
      d.w (tsSrc i.val) = W (P.sharedBase + (32768 + 4096 * i.val)) ∧
      d.w (tsCoord i.val) = W (8 * i.val)
  | .commit, _ => tid g = 160
  | .bwait, _ => tid g = 160
  | .bar9, _ => True
  | .exit, _ => True

/-- **The reference invariant of a state at a position.** -/
structure RefAt (P : Params) (g : Nat) (pos : Pos) (d : D) : Prop where
  site : d.site = pos.site
  pos : AtPos P g pos d

/-! ### The invariant -/

variable (P : Params) (L : Launch) (X : Execution) (g : Nat)

/-- **The history of a thread in the epilogue**, at a position `pos`, for a thread that entered
before its event `k0`: every earlier position `q` of its role was passed at event
`k0 + ord g q`, with the closed-form event of `q` and `bars q` earlier `bar.sync 0`. -/
@[expose]
def Trail (k0 : Nat) (pos : Pos) : Prop :=
  ∀ q, OnPath g q → ord g q < ord g pos →
    ∃ e, X.get (g, k0 + ord g q) = some e ∧ Ev P L g q e ∧
      ((X.tr g).take (k0 + ord g q)).countP (Execution.isBarId 0) = bars q

/-- **A class of events that no event of the epilogue belongs to** (a named barrier, a matrix
event, a poll or an arrival on an mbarrier, a tensor load, a shuffle, …). -/
@[expose]
def Quiet (c : Event → Bool) : Prop := ∀ pos e, Ev P L g pos e → c e = false

/-- **The invariant of the epilogue** before the thread's event `k`, for a thread that entered
the epilogue before its event `k0`. -/
@[expose]
def Inv (k0 k : Nat) (d : D) : Prop :=
  ∃ pos, RefAt P g pos d ∧ OnPath g pos ∧ k = k0 + ord g pos ∧
    ((X.tr g).take k).countP (Execution.isBarId 0) = bars pos ∧ Trail P L X g k0 pos ∧
    ∀ c, Quiet P L g c → ((X.tr g).take k).countP c = ((X.tr g).take k0).countP c

/-- **The weak invariant**: the position, its registers, its ordinal and the number of
`bar.sync 0`. It also holds at the state after a thread's last event (where the history of
`Inv` may fail: the last event may be an undefined-behaviour event). -/
@[expose]
def InvW (k0 k : Nat) (d : D) : Prop :=
  ∃ pos, RefAt P g pos d ∧ OnPath g pos ∧ k = k0 + ord g pos ∧
    ((X.tr g).take k).countP (Execution.isBarId 0) = bars pos

variable {P L X g}

/-- The entry condition is the invariant at the first barrier. -/
theorem In.inv {k0 : Nat} {d : D} (h : In P X g k0 d) : Inv P L X g k0 k0 d :=
  ⟨.bar7, ⟨h.1.site, h.1.index, h.1.role, h.1.elected⟩, trivial, rfl, h.2,
    fun _ _ hq => absurd hq (Nat.not_lt_zero _), fun _ _ => rfl⟩

/-- The invariant gives the weak invariant. -/
theorem Inv.weak {k0 k : Nat} {d : D} (h : Inv P L X g k0 k d) : InvW P X g k0 k d := by
  obtain ⟨pos, h1, h2, h3, h4, -⟩ := h
  exact ⟨pos, h1, h2, h3, h4⟩

@[expose]
def phase (P : Params) (L : Launch) (X : Execution) (g : Nat) : Ref.Phase (code L) g where
  In := In P X g
  Inv := Inv P L X g
  Out := fun _ _ _ => False

@[expose]
def nxt (g : Nat) : Pos → Pos
  | .bar7 => if tid g < 128 then .st 0 else .fence
  | .st j => if h : j.val + 1 < 128 then .st ⟨j.val + 1, h⟩ else .fence
  | .fence => .bar8
  | .bar8 => if tid g = 160 then .ts 0 else .bar9
  | .ts i => if h : i.val + 1 < 16 then .ts ⟨i.val + 1, h⟩ else .commit
  | .commit => .bwait
  | .bwait => .bar9
  | .bar9 => .exit
  | .exit => .exit

@[expose]
def Pos.isBar : Pos → Bool
  | .bar7 | .bar8 | .bar9 => true
  | _ => false

@[expose]
def posAt (g n : Nat) : Pos :=
  if tid g < 128 then
    if n = 0 then .bar7 else if h : n - 1 < 128 then .st ⟨n - 1, h⟩ else if n = 129 then .fence
    else if n = 130 then .bar8 else if n = 131 then .bar9 else .exit
  else if tid g = 160 then
    if n = 0 then .bar7 else if n = 1 then .fence else if n = 2 then .bar8
    else if h : n - 3 < 16 then .ts ⟨n - 3, h⟩ else if n = 19 then .commit
    else if n = 20 then .bwait else if n = 21 then .bar9 else .exit
  else
    if n = 0 then .bar7 else if n = 1 then .fence else if n = 2 then .bar8
    else if n = 3 then .bar9 else .exit

theorem posAt_ord {g : Nat} {pos : Pos} (h : OnPath g pos) : posAt g (ord g pos) = pos := by
  by_cases h1 : tid g < 128
  · have h2 : tid g ≠ 160 := by omega
    cases pos with
    | st j =>
      have hlt := j.isLt
      simp only [posAt, ord, ite_eq_left h1, show ¬ 1 + j.val = 0 by omega,
        show 1 + j.val - 1 = j.val by omega, hlt, ↓reduceIte, ↓reduceDIte, Fin.eta]
    | ts i => exact absurd (show tid g = 160 from h) h2
    | commit => exact absurd (show tid g = 160 from h) h2
    | bwait => exact absurd (show tid g = 160 from h) h2
    | _ => simp [posAt, ord, h1]
  · by_cases h2 : tid g = 160
    · cases pos with
      | st j => exact absurd (show tid g < 128 from h) h1
      | ts i =>
        have hlt := i.isLt
        simp only [posAt, ord, ite_eq_right h1, ite_eq_left h2, show ¬ 3 + i.val = 0 by omega,
          show ¬ 3 + i.val = 1 by omega, show ¬ 3 + i.val = 2 by omega,
          show 3 + i.val - 3 = i.val by omega, hlt, ↓reduceIte, ↓reduceDIte, Fin.eta]
      | _ => simp [posAt, ord, h2]
    · cases pos with
      | st j => exact absurd (show tid g < 128 from h) h1
      | ts i => exact absurd (show tid g = 160 from h) h2
      | commit => exact absurd (show tid g = 160 from h) h2
      | bwait => exact absurd (show tid g = 160 from h) h2
      | _ => simp [posAt, ord, h1, h2]

/-- The ordinal names a position of the role. -/
theorem ord_inj {g : Nat} {q pos : Pos} (hq : OnPath g q) (hp : OnPath g pos)
    (h : ord g q = ord g pos) : q = pos := by
  rw [← posAt_ord hq, ← posAt_ord hp, h]

theorem onPath_nxt {g : Nat} {pos : Pos} (h : OnPath g pos) : OnPath g (nxt g pos) := by
  cases pos with
  | bar7 =>
    by_cases hc : tid g < 128
    · rw [nxt, ite_eq_left hc]; exact hc
    · rw [nxt, ite_eq_right hc]; trivial
  | st j =>
    by_cases hj : j.val + 1 < 128
    · rw [nxt, dite_eq_left hj]; exact h
    · rw [nxt, dite_eq_right hj]; trivial
  | fence => trivial
  | bar8 =>
    by_cases hc : tid g = 160
    · rw [nxt, ite_eq_left hc]; exact hc
    · rw [nxt, ite_eq_right hc]; trivial
  | ts i =>
    by_cases hi : i.val + 1 < 16
    · rw [nxt, dite_eq_left hi]; exact h
    · rw [nxt, dite_eq_right hi]; exact h
  | commit => exact h
  | bwait => trivial
  | bar9 => trivial
  | exit => trivial

theorem ord_nxt {g : Nat} {pos : Pos} (h : OnPath g pos) (he : pos ≠ .exit) :
    ord g (nxt g pos) = ord g pos + 1 := by
  cases pos with
  | bar7 =>
    by_cases hc : tid g < 128
    · rw [nxt, ite_eq_left hc]; rfl
    · rw [nxt, ite_eq_right hc]; simp only [ord, ite_eq_right hc]
  | st j =>
    have hc : tid g < 128 := h
    have hlt := j.isLt
    by_cases hj : j.val + 1 < 128
    · rw [nxt, dite_eq_left hj]
      show 1 + (j.val + 1) = 1 + j.val + 1
      omega
    · rw [nxt, dite_eq_right hj]
      simp only [ord, ite_eq_left hc]
      omega
  | fence =>
    by_cases hc : tid g < 128
    · simp only [nxt, ord, ite_eq_left hc]
    · simp only [nxt, ord, ite_eq_right hc]
  | bar8 =>
    by_cases hc : tid g = 160
    · rw [nxt, ite_eq_left hc]
      simp only [ord, ite_eq_right (show ¬ tid g < 128 by omega), Fin.val_zero]
    · rw [nxt, ite_eq_right hc]
      by_cases h1 : tid g < 128
      · simp only [ord, ite_eq_left h1]
      · simp only [ord, ite_eq_right h1, ite_eq_right hc]
  | ts i =>
    have hc : tid g = 160 := h
    have hlt := i.isLt
    by_cases hi : i.val + 1 < 16
    · rw [nxt, dite_eq_left hi]
      show 3 + (i.val + 1) = 3 + i.val + 1
      omega
    · rw [nxt, dite_eq_right hi]
      simp only [ord]
      omega
  | commit => rfl
  | bwait =>
    have hc : tid g = 160 := h
    simp only [nxt, ord, ite_eq_right (show ¬ tid g < 128 by omega), ite_eq_left hc]
  | bar9 =>
    by_cases h1 : tid g < 128
    · simp only [nxt, ord, ite_eq_left h1]
    · by_cases hc : tid g = 160
      · simp only [nxt, ord, ite_eq_right h1, ite_eq_left hc]
      · simp only [nxt, ord, ite_eq_right h1, ite_eq_right hc]
  | exit => exact absurd rfl he

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

end

end

section

public section

/-! # Epilogue phase: the arithmetic, each closed form proved once

* **The swizzle.** `swz_W`: the machine's swizzle of a pointer offset (`Rules.swz`, the code's
  `off xor ((off >> 3) and 16)`) is `swzN` of the number; `xor16`, `and16` are the two bit
  facts behind it. `swzN_block`, `swzN_add`: the swizzle moves an address inside its 32-byte
  block only and commutes with adding a byte index below 4 to a multiple of 4.
* **Pointer moves.** `moved_W`, `movedBy_W`: a move of the pointer with offset `W B` by a
  natural number stays in the window and gives `W (B + k)` (from `Rules.movedOff_nat`);
  `ptr_step`: the condition and the result of the run `add.s64`, swizzle of one store.
* **The base pointer.** `carry_word`: the nine instructions 3115 to 3123 compute
  `carryBase tid` from the thread index (evaluated for the 192 indices); `carryBase_lt`.
* **Registers of the stores.** `stPtr_opaque`, `stSrc_opaque`, `stPtr_ne`: evaluated facts
  about the tables.
* **Addresses of the stores.** `stAddr_bounds`: the address of a store is a multiple of 4
  inside the FP32 buffer (bytes 32768 to 98303 of the block's window).
* **Owners.** `finalOwner_lt`, `finalOwner_store` (a byte that store `j` of compute thread `g`
  writes is owned by `g`) and `store_of_owner` (a byte of the buffer owned by `g` is written by
  one of its 128 stores): the 128 stores of the 128 compute threads tile the buffer. The proof
  reads the bit fields of an offset: bits 0 and 1 the byte, 2 to 4 and 6 to 7 the lane, 10 and
  11 the warp, and 5, 8, 9, 12 to 15 the class of the store (`Tables.lean: spread`).
* **The branch conditions**: `role_ne2` (`%p81`: the thread is outside the store warp),
  `elected_eq0` (`%p78` in the store warp), and the plane `planeWord` of the tensor stores.

`S` abbreviates `P.sharedBase`; `Pre.sharedAlignment` (`S` is a multiple of 128) and
`Pre.sharedRange` are the two launch facts used. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

/-! ### The swizzle -/

theorem xor16_small : ∀ m : Fin 32,
    m.val ^^^ 16 = if m.val / 16 % 2 = 0 then m.val + 16 else m.val - 16 := by
  decide

/-- Flipping bit 4 of a number. -/
theorem xor16 (n : Nat) : n ^^^ 16 = if n / 16 % 2 = 0 then n + 16 else n - 16 := by
  have h1 := Nat.xor_mod_two_pow (a := n) (b := 16) (n := 5)
  have h2 := Nat.xor_div_two_pow (a := n) (b := 16) (n := 5)
  have h3 := xor16_small ⟨n % 32, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.xor_zero] at h1 h2 h3
  have h4 := Nat.div_add_mod (n ^^^ 16) 32
  split_ifs at h3 ⊢ <;> omega

theorem and16_small : ∀ m : Fin 32, m.val &&& 16 = if m.val / 16 % 2 = 1 then 16 else 0 := by
  decide

/-- Bit 4 of a number, as a mask. -/
theorem and16 (n : Nat) : n &&& 16 = if n / 16 % 2 = 1 then 16 else 0 := by
  have h1 := Nat.and_mod_two_pow (a := n) (b := 16) (n := 5)
  have h2 := Nat.and_div_two_pow (a := n) (b := 16) (n := 5)
  have h3 := and16_small ⟨n % 32, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.and_zero] at h1 h2 h3
  have h4 := Nat.div_add_mod (n &&& 16) 32
  split_ifs at h3 ⊢ <;> omega

/-- The code's swizzle of a number is `swzN`. -/
theorem swzN_eq (n : Nat) : n ^^^ ((n >>> 3) &&& 16) = swzN n := by
  rw [Nat.shiftRight_eq_div_pow, and16, swzN]
  have e : n / 2 ^ 3 / 16 = n / 128 := by omega
  rw [e]
  by_cases h : n / 128 % 2 = 1
  · rw [ite_eq_left h, ite_eq_left h, xor16]
  · rw [ite_eq_right h, ite_eq_right h, Nat.xor_zero]

/-- The swizzle keeps an address in its block of 32 bytes. -/
theorem swzN_block (a : Nat) : a - a % 32 ≤ swzN a ∧ swzN a < a - a % 32 + 32 ∧
    swzN a % 16 = a % 16 ∧ swzN a / 128 = a / 128 := by
  unfold swzN
  split_ifs <;> omega

/-- The swizzle of a multiple of 4 plus a byte index. -/
theorem swzN_add {a b : Nat} (ha : a % 4 = 0) (hb : b < 4) : swzN (a + b) = swzN a + b := by
  unfold swzN
  split_ifs <;> omega

/-- The swizzle is an involution. -/
theorem swzN_swzN (a : Nat) : swzN (swzN a) = a := by
  unfold swzN
  split_ifs <;> omega

/-- **The machine's swizzle of a pointer offset.** -/
theorem swz_W {n : Nat} (h : n < 2 ^ 32) : Rules.swz (W n) = W (swzN n) := by
  have hs := swzN_block n
  apply BitVec.eq_of_toNat_eq
  rw [toNat_W (show swzN n < 2 ^ 64 by omega), Rules.swz, BitVec.toNat_xor, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, toNat_W (show n < 2 ^ 64 by omega)]
  exact swzN_eq n

/-! ### Pointer moves -/

/-- **A move by a natural number** of the pointer with offset `W B`: it stays in the window and
the new offset is `W (B + k)`. `K` is the constant as the generated run writes it. -/
theorem moved_W {B k : Nat} {K : Int} (hK : K = (k : Int)) (h : B + k < 2 ^ 32) :
    Rules.MoveOk (W B) K ∧ Rules.movedOff (W B) K = W (B + k) := by
  subst hK
  have hB : (W B).toNat = B := toNat_W (by omega)
  have h1 := Rules.movedOff_nat (off := W B) (k := k) (by omega) (by rw [hB]; exact h)
  rw [hB] at h1
  exact ⟨h1.2, h1.1⟩

/-- **A move by the word `W c`** (the `add.s64` of two registers at instruction 3127). -/
theorem movedBy_W {B c : Nat} (h : B + c < 2 ^ 32) :
    Rules.MoveOkW (W B) (W c) ∧ Rules.movedBy (W B) (W c) = W (B + c) := by
  have h1 := moved_W (B := B) (k := c) rfl h
  rw [show W c = BitVec.ofInt 64 (c : Int) from (Rules.ofInt_natCast c).symm]
  exact h1

/-- **The pointer run of one store**: from the base pointer with offset `W B`, the move by the
store's constant `K = k` is in the window, and the swizzled result is the pointer with offset
`W (swzN (B + k))`. -/
theorem ptr_step {B k : Nat} {K : Int} (hK : K = (k : Int)) (h : B + k < 2 ^ 32) :
    Rules.MoveOk (W B) K ∧ Rules.swz (Rules.movedOff (W B) K) = W (swzN (B + k)) := by
  obtain ⟨h1, h2⟩ := moved_W hK h
  exact ⟨h1, by rw [h2, swz_W h]⟩

/-! ### The base pointer -/

/-- **The entry index of a thread, times four** (instructions 3115 to 3123): `shl 4`, `and 48`,
`and 31`, `shr 2`, `or`, `shl 3`, `and 7936`, `or`, `mul.wide 4` of the thread index. -/
theorem carry_word : ∀ t : Fin 192,
    mulWide .u (or32 (or32 (andi (shl (W t.val) 4) 48) (shru (andi (W t.val) 31) 2))
      (andi (shl (W t.val) 3) 7936)) 4 = W (carryBase t.val) := by
  decide +kernel

theorem carryBase_lt {t : Nat} (h : t < 128) : carryBase t ≤ 3292 ∧ carryBase t % 4 = 0 := by
  unfold carryBase
  omega

/-- `cvt.u64.u32` of the word of `shared_mem`. -/
theorem zext_W {n : Nat} (h : n < 2 ^ 32) : zext (W n) = W n := by
  apply BitVec.eq_of_toNat_eq
  simp only [zext, r32, truncBits, W, BitVec.toNat_ofNat]
  omega

/-! ### The addresses of the stores -/

/-- The address registers and the carry registers of the 128 stores are opaque slots, and no
address register is the base pointer. -/
theorem stPtr_opaque : ∀ j : Fin 128, isOpaque (stPtr j.val) = true := by decide +kernel
theorem stSrc_opaque : ∀ j : Fin 128, isOpaque (stSrc j.val) = true := by decide +kernel
theorem stPtr_ne : ∀ j : Fin 128, stPtr j.val ≠ 2897 := by decide +kernel

theorem spread_le {c : Nat} (h : c < 128) : spread c ≤ 62240 ∧ spread c % 32 = 0 := by
  unfold spread
  omega

theorem stOff_le (j : Fin 128) : 32768 ≤ stOff j.val ∧ stOff j.val ≤ 95008 ∧
    stOff j.val % 32 = 0 := by
  have h := spread_le (stClass_lt j)
  rw [stOff_eq j]
  omega

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- **The address of a store**: a multiple of 4 in the FP32 buffer of the block's window. -/
theorem stAddr_bounds (hpre : Pre P L mem0) (ht : tid g < 128) (j : Fin 128) :
    stAddr P g j.val % 4 = 0 ∧ P.sharedBase + 32768 ≤ stAddr P g j.val ∧
      stAddr P g j.val + 4 ≤ P.sharedBase + 98304 := by
  have ha := hpre.sharedAlignment
  have hc := carryBase_lt ht
  have ho := stOff_le j
  have hs := spread_le (stClass_lt j)
  have hb := swzN_block (P.sharedBase + carryBase (tid g) + stOff j.val)
  have he := stOff_eq j
  unfold stAddr
  omega

/-- The unswizzled address of a store is in the 32-bit window. -/
theorem stBase_lt (hpre : Pre P L mem0) (ht : tid g < 128) (j : Fin 128) :
    P.sharedBase + carryBase (tid g) + stOff j.val < 2 ^ 32 := by
  have hs := shared_lt hpre
  have hc := carryBase_lt ht
  have ho := stOff_le j
  omega

/-! ### Owners -/

theorem finalOwner_lt (P : Params) (l : Loc) : finalOwner P l < 128 := by
  unfold finalOwner
  omega

/-- The offset of the base pointer of the thread with the bit fields `w` (warp), `l8` (the
lane's three high bits) and `l4` (its two low bits). -/
theorem carryBase_fields {w l8 l4 : Nat} (hl8 : l8 < 8) (hl4 : l4 < 4) :
    carryBase (32 * w + 4 * l8 + l4) = 1024 * w + 64 * l4 + 4 * l8 := by
  unfold carryBase
  omega

/-- The offset of the class with the bit fields `c2`, `c1`, `c0`. -/
theorem spread_fields {c2 c1 c0 : Nat} (hc1 : c1 < 4) (hc0 : c0 < 2) :
    spread (8 * c2 + 2 * c1 + c0) = 32 * c0 + 256 * c1 + 4096 * c2 := by
  unfold spread
  omega

/-- The bit fields of an offset `r` of the buffer give back the thread: with the warp in bits
10 and 11, the lane's low bits in bits 6 and 7 and its high bits in bits 2 to 4. -/
theorem owner_fields {t c b : Nat} (ht : t < 128) (hc : c < 128) (hb : b < 4) :
    32 * ((carryBase t + spread c + b) / 1024 % 4) + 4 * ((carryBase t + spread c + b) / 4 % 8) +
      (carryBase t + spread c + b) / 64 % 4 = t := by
  obtain ⟨w, l8, l4, hw, hl8, hl4, rfl⟩ : ∃ w l8 l4, w < 4 ∧ l8 < 8 ∧ l4 < 4 ∧
      t = 32 * w + 4 * l8 + l4 :=
    ⟨t / 32, t % 32 / 4, t % 4, by omega, by omega, by omega, by omega⟩
  obtain ⟨c2, c1, c0, hc2, hc1, hc0, rfl⟩ : ∃ c2 c1 c0, c2 < 16 ∧ c1 < 4 ∧ c0 < 2 ∧
      c = 8 * c2 + 2 * c1 + c0 := ⟨c / 8, c / 2 % 4, c % 2, by omega, by omega, by omega, by omega⟩
  rw [carryBase_fields hl8 hl4, spread_fields hc1 hc0]
  have d1 : (1024 * w + 64 * l4 + 4 * l8 + (32 * c0 + 256 * c1 + 4096 * c2) + b) / 1024 =
      4 * c2 + w := by omega
  have d2 : (1024 * w + 64 * l4 + 4 * l8 + (32 * c0 + 256 * c1 + 4096 * c2) + b) / 4 =
      8 * (128 * c2 + 32 * w + 8 * c1 + 2 * l4 + c0) + l8 := by omega
  have d3 : (1024 * w + 64 * l4 + 4 * l8 + (32 * c0 + 256 * c1 + 4096 * c2) + b) / 64 =
      4 * (16 * c2 + 4 * w + c1) + l4 := by omega
  have t1 : (4 * c2 + w) % 4 = w := by omega
  have t2 : (8 * (128 * c2 + 32 * w + 8 * c1 + 2 * l4 + c0) + l8) % 8 = l8 := by omega
  have t3 : (4 * (16 * c2 + 4 * w + c1) + l4) % 4 = l4 := by omega
  rw [d1, d2, d3, t1, t2, t3]

/-- **A byte that store `j` of compute thread `g` writes is owned by `g`.** -/
theorem finalOwner_store (hpre : Pre P L mem0) (ht : tid g < 128) (j : Fin 128) {l : Loc}
    (h1 : stAddr P g j.val ≤ l.addr) (h2 : l.addr < stAddr P g j.val + 4) :
    finalOwner P l = tid g := by
  have ha := hpre.sharedAlignment
  have hc := carryBase_lt ht
  have ho := stOff_le j
  have he := stOff_eq j
  obtain ⟨b, hb, hlb⟩ : ∃ b, b < 4 ∧ l.addr = stAddr P g j.val + b :=
    ⟨l.addr - stAddr P g j.val, by omega, by omega⟩
  have hsw : swzN (stAddr P g j.val + b) =
      P.sharedBase + carryBase (tid g) + stOff j.val + b := by
    rw [swzN_add (stAddr_bounds hpre ht j).1 hb, stAddr, swzN_swzN]
  have hr : swzN (stAddr P g j.val + b) - P.sharedBase - 32768 =
      carryBase (tid g) + spread (stClass j.val) + b := by
    rw [hsw, he]
    omega
  unfold finalOwner
  rw [hlb, hr]
  exact owner_fields ht (stClass_lt j) hb

/-- The class of an offset `r` of the buffer: its bits 5, 8, 9 and 12 to 15. -/
@[expose]
def classOf (r : Nat) : Nat := r / 32 % 2 + 2 * (r / 256 % 4) + 8 * (r / 4096)

/-- An offset of the buffer is the sum of its thread part, its class part and its byte. -/
theorem offset_fields {r : Nat} (hr : r < 65536) :
    classOf r < 128 ∧ r = carryBase (32 * (r / 1024 % 4) + 4 * (r / 4 % 8) + r / 64 % 4) +
      spread (classOf r) + r % 4 := by
  -- the seven bit fields of `r`, from the low end
  obtain ⟨a1, b, hb, h1⟩ : ∃ a1 b, b < 4 ∧ r = 4 * a1 + b := ⟨r / 4, r % 4, by omega, by omega⟩
  obtain ⟨a2, l8, hl8, h2⟩ : ∃ a2 l8, l8 < 8 ∧ a1 = 8 * a2 + l8 :=
    ⟨a1 / 8, a1 % 8, by omega, by omega⟩
  obtain ⟨a3, c0, hc0, h3⟩ : ∃ a3 c0, c0 < 2 ∧ a2 = 2 * a3 + c0 :=
    ⟨a2 / 2, a2 % 2, by omega, by omega⟩
  obtain ⟨a4, l4, hl4, h4⟩ : ∃ a4 l4, l4 < 4 ∧ a3 = 4 * a4 + l4 :=
    ⟨a3 / 4, a3 % 4, by omega, by omega⟩
  obtain ⟨a5, c1, hc1, h5⟩ : ∃ a5 c1, c1 < 4 ∧ a4 = 4 * a5 + c1 :=
    ⟨a4 / 4, a4 % 4, by omega, by omega⟩
  obtain ⟨c2, w, hw, h6⟩ : ∃ c2 w, w < 4 ∧ a5 = 4 * c2 + w :=
    ⟨a5 / 4, a5 % 4, by omega, by omega⟩
  have d7 : r % 4 = b := by omega
  have d2 : r / 4 = a1 := by omega
  have d4 : r / 32 = a2 := by omega
  have d3 : r / 64 = a3 := by omega
  have d5 : r / 256 = a4 := by omega
  have d1 : r / 1024 = a5 := by omega
  have d6 : r / 4096 = c2 := by omega
  have t1 : a5 % 4 = w := by omega
  have t2 : a1 % 8 = l8 := by omega
  have t3 : a3 % 4 = l4 := by omega
  have t4 : a2 % 2 = c0 := by omega
  have t5 : a4 % 4 = c1 := by omega
  have hc2 : c2 < 16 := by omega
  have e0 : classOf r = 8 * c2 + 2 * c1 + c0 := by
    unfold classOf
    rw [d4, d5, d6, t4, t5]
    omega
  rw [e0, d1, d2, d3, d7, t1, t2, t3, carryBase_fields hl8 hl4, spread_fields hc1 hc0]
  omega

/-- **A byte of the buffer owned by compute thread `g` is written by one of its stores.** -/
theorem store_of_owner (hpre : Pre P L mem0) (ht : tid g < 128) {l : Loc}
    (h1 : P.sharedBase + 32768 ≤ l.addr) (h2 : l.addr < P.sharedBase + 98304)
    (ho : finalOwner P l = tid g) :
    ∃ j : Fin 128, stAddr P g j.val ≤ l.addr ∧ l.addr < stAddr P g j.val + 4 := by
  have ha := hpre.sharedAlignment
  have hb := swzN_block l.addr
  -- `r`: the offset of the byte in the buffer, before the swizzle
  obtain ⟨r, hr, hsw⟩ : ∃ r, r < 65536 ∧ swzN l.addr = P.sharedBase + 32768 + r :=
    ⟨swzN l.addr - P.sharedBase - 32768, by omega, by omega⟩
  have hf := offset_fields hr
  unfold finalOwner at ho
  rw [show swzN l.addr - P.sharedBase - 32768 = r by omega] at ho
  rw [ho] at hf
  obtain ⟨hlt, hj⟩ := stOfClass_spec ⟨classOf r, hf.1⟩
  refine ⟨⟨stOfClass (classOf r), hlt⟩, ?_⟩
  have he := stOff_eq ⟨stOfClass (classOf r), hlt⟩
  simp only at he hj
  rw [hj] at he
  have hc := carryBase_lt ht
  have hsp := spread_le hf.1
  -- the store's address before the swizzle is the entry of the byte
  have hbase : P.sharedBase + carryBase (tid g) + stOff (stOfClass (classOf r)) =
      swzN l.addr - r % 4 := by omega
  have hl : l.addr = swzN (swzN l.addr - r % 4) + r % 4 := by
    have h4 : (swzN l.addr - r % 4) % 4 = 0 := by omega
    rw [← swzN_add h4 (Nat.mod_lt _ (by decide)), show swzN l.addr - r % 4 + r % 4 = swzN l.addr
      by omega, swzN_swzN]
  simp only [stAddr, hbase]
  omega

/-! ### The branch after the second barrier, and the plane -/

/-- `%p81` (instructions 3769 to 3773): the role number is not 2, i.e. the thread is outside
the store warp. -/
theorem role_ne2 (g : Nat) :
    scmpi .ne .b (sel (scmpi .lt .u (W (tid g)) 128) (i32 0)
      (sel (scmpi .lt .u (W (tid g)) 160) (i32 1) (i32 2))) 2 = decide (tid g < 160) := by
  rw [tid_lt128, tid_lt160]
  by_cases h1 : tid g < 128
  · have h2 : tid g < 160 := by omega
    simp only [h1, h2, decide_true, Arith32.sel, ↓reduceIte]
    decide
  · by_cases h2 : tid g < 160
    · simp only [h1, h2, decide_true, decide_false, Arith32.sel, ↓reduceIte, Bool.false_eq_true]
      decide
    · simp only [h1, h2, decide_false, Arith32.sel, ↓reduceIte, Bool.false_eq_true]
      decide

/-- `%p78` (instruction 3768) in the store warp: the lane was not elected. -/
theorem elected_eq0 (g : Nat) :
    scmpi .eq .b (W (if lane g = 0 then 1 else 0)) 0 = decide (lane g ≠ 0) := by
  by_cases h : lane g = 0
  · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, decide_false]
    decide
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
    decide

/-- The store leader is lane 0 of the store warp. -/
theorem leader_iff (g : Nat) : tid g = 160 ↔ 160 ≤ tid g ∧ lane g = 0 := by
  have := tid_lt g
  unfold tid lane at *
  omega

/-- **The plane of the final-state stores** (`mad.lo.s32` at instruction 3781): `H * seq +
head`. -/
theorem planeWord (hpre : Pre P L mem0) (hg : g < L.threads) :
    mad32 (r32 (paramBits L 13)) (sreg ((L.ctaidOf (g / L.block)).get .x))
      (sreg ((L.ctaidOf (g / L.block)).get .y)) = W (P.heads * seqOf P g + headOf P g) := by
  have h1 := plane_lt hpre hg
  have h2 := hpre.planesRange
  have h3 := seqOf_lt hpre g
  have h4 := hpre.sequencesLt
  have h5 := hpre.headsLt
  rw [Startup.headsWord hpre, ctaidX hpre hg, ctaidY hpre hg]
  exact mad32_W (by omega) (by omega) (by omega)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

end
end

section

public section

/-! # Epilogue phase: the events, in closed form

What a thread fires at each position of the epilogue, from the reference invariant at the
position (`RefAt`), the concrete state (`Code.AtD`: the registers hold the values of the
machine's file) and the firing fact of the site's instruction.

* `EvX P L g pos x e`: **the exact event of a position** for a state with the opaque slots `x`.
  For every position but a store it is `Ev` (`Inv.lean`), which has no undefined-behaviour
  alternative: the barriers, the fence, the commit, the wait and `ret` have no operand, and a
  tensor store is the issue of `finalSpec` by `Ref/TensorStore.lean: tensorStore_event` (the map
  is the launch's map of the final state, the source address a multiple of 128, the box
  aligned). For store `j` it says what is written: with `v = x (stSrc j)` the value of the
  carry register, the event is the write of the four bytes of `storeValue 32 v` at `stAddr`, or
  the undefined-behaviour event with the fault of `storeValue 32 v` when the value cannot be
  stored in 32 bits (a value of fewer than four bytes, or a wider one without a bit pattern).
  This is the only data condition of the phase; the value layer discharges it (the carry
  registers hold FP32 payloads).
* `EvX.ev`: an exact event that is not undefined behaviour is the closed-form event `Ev`;
  `EvX.noUb`: an exact event is not undefined behaviour when the stored value is storable.
* The generic lemmas of the two families, which the generated file `Sites.lean` instantiates per
  site: `ev_st` (a store, with the address register and the source register of the site) and
  `ev_ts` (a tensor store, with its source and first-coordinate registers); and `ev_plain` for
  the seven other positions.

How a store is evaluated (`ev_store`): the instruction is a weak `st.b32` with generic
addressing; its address register holds a generic pointer into the thread's own window (the
invariant), which Core resolves to the byte of that window (`accessLoc`, a launched thread of a
block of the grid); the address is a multiple of 4 (`stAddr_bounds`), so the footprint is the
four bytes there (`st_acc`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {site : Site}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ### The exact event -/

/-- The footprint of store `j` of compute thread `g`: four bytes at `stAddr`. -/
abbrev stAcc (P : Params) (L : Launch) (g j : Nat) : Acc :=
  { loc := ⟨.shared, g / L.block, stAddr P g j⟩, size := 4 }

/-- **The exact event of a position**, given the opaque slots of the state. -/
@[expose]
def EvX (P : Params) (L : Launch) (g : Nat) (pos : Pos) (x : Nat → Value) (e : Event) : Prop :=
  match pos with
  | .st j =>
    (∃ v, storeValue 32 (x (stSrc j.val)) = .ok v ∧
      e = ⟨(Pos.st j).site.pc, .wr (stAcc P L g j.val) v.toBytes⟩) ∨
    ∃ f, storeValue 32 (x (stSrc j.val)) = .error f ∧ e = ⟨(Pos.st j).site.pc, .ub f⟩
  | pos => Ev P L g pos e

/-- An exact event that is not undefined behaviour is the closed-form event. -/
theorem EvX.ev {pos : Pos} (h : EvX P L g pos x e) (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    Ev P L g pos e := by
  cases pos with
  | st j =>
    rcases h with ⟨v, -, rfl⟩ | ⟨f, -, rfl⟩
    · exact ⟨_, rfl⟩
    · exact absurd rfl (hub _ f)
  | _ => exact h

/-- **No closed-form event of the phase is undefined behaviour.** -/
theorem Ev.noUb {pos : Pos} (h : Ev P L g pos e) : ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  rintro pc f rfl
  cases pos <;>
    simp only [Ev, Event.mk.injEq, reduceCtorEq, and_false, exists_false, exists_const,
      false_and] at h

/-- **The event of a position is not undefined behaviour** when, at a store, the carry
register holds a value that a 32-bit store can write. -/
theorem EvX.noUb {pos : Pos} (h : EvX P L g pos x e)
    (hv : ∀ j, pos = .st j → ∃ v, storeValue 32 (x (stSrc j.val)) = .ok v) :
    ∀ pc f, e ≠ ⟨pc, .ub f⟩ := by
  cases pos with
  | st j =>
    obtain ⟨v, hv⟩ := hv j rfl
    rcases h with ⟨v', -, rfl⟩ | ⟨f, hf, -⟩
    · intro pc f h'
      cases h'
    · rw [hv] at hf
      cases hf
  | _ =>
    simp only [EvX] at h
    exact Ev.noUb h

/-! ### A store through a generic pointer into the thread's own window -/

/-- The memory access of a store of the epilogue: `st.b32 [r], src` with generic addressing. -/
@[expose]
def stAccess (r src : Nat) : MemAccess :=
  { kind := .store, space := none, sem := .weak, scope := none, elem := .int .b 32, vec := 1,
    ext := .same, nc := false, noftz := false,
    hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
    addr := { base := .reg r 64, off := 0 }, dsts := [], srcs := [.reg src], mmio := false }

/-- An opaque register that is live at a state's site holds its slot. -/
theorem reg_x {d : D} (hat : (code L g).AtD d t) {r : Nat}
    (hr : r ∈ Ref.live d.site.pc) (hk : isOpaque r = true) : t.regs r = some (d.x r) := by
  have h := liveReg hat hr
  rw [h, valueOf_opaque hk]

/-- **The footprint of a store** whose address register holds the generic pointer to byte `a`
of the thread's own window, `a` a multiple of 4: the four bytes at `a`. -/
theorem st_acc (hpre : Pre P L mem0) (hg : g < L.threads) {r src a : Nat}
    (hr : t.regs r = some (.ptr 64 true (.shared (g / L.block) (g / L.block)) (W a)))
    (ha : a < 2 ^ 32) (ha4 : a % 4 = 0) (hsub : t.sub = 0) :
    accessAcc L g t (stAccess r src) = .ok { loc := ⟨.shared, g / L.block, a⟩, size := 4 } := by
  have hc : g / L.block < L.grid := by
    rw [block_div hpre, hpre.grid]
    exact cta_lt hpre hg
  have hn : (W a).toNat = a := toNat_W (by omega)
  have ha' : a < 4294967296 := ha
  simp [accessAcc, accessLoc, stAccess, readReg, hr, readSharedAddress, readValue, bind,
    Except.bind, pure, Except.pure, hg, hc, hn, ha', elemAcc, ha4, hsub, MemAccess.strongLocOk,
    MemAccess.semAcc, DType.width, Loc.at, Functor.map, Except.map]

/-- **The exact event of a store** through the generic pointer to byte `a` of the block's own
window, from the value `v` of the source register: the write of the four bytes of the value as
a 32-bit store writes it, or undefined behaviour when the value cannot be stored in 32 bits. -/
theorem ev_store (hpre : Pre P L mem0) (hg : g < L.threads) {pc r src a : Nat} {v : Value}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem (stAccess r src))) e o)
    (hr : t.regs r = some (.ptr 64 true (.shared (g / L.block) (g / L.block)) (W a)))
    (hv : t.regs src = some v) (ha : a < 2 ^ 32) (ha4 : a % 4 = 0) (hsub : t.sub = 0) :
    (∃ v', storeValue 32 v = .ok v' ∧
      e = ⟨pc, .wr { loc := ⟨.shared, g / L.block, a⟩, size := 4 } v'.toBytes⟩) ∨
    ∃ f, storeValue 32 v = .error f ∧ e = ⟨pc, .ub f⟩ := by
  have hacc := st_acc hpre hg (src := src) hr ha ha4 hsub
  have hE : eventTmpl Assumptions.all L g t (.mem (stAccess r src)) =
      accessTmpl Assumptions.all L g t (stAccess r src) := rfl
  rw [hE] at hf
  have hrv : readValue L g t 32 (.reg src) = .ok v := by
    simp [readValue, readReg, hv, pure, Except.pure]
  have hsrc : (stAccess r src).srcs[t.sub]? = some (.reg src) := by rw [hsub]; rfl
  simp only [accessTmpl, show (stAccess r src).kind = .store from rfl, hacc, hsrc,
    show (stAccess r src).elem.width = 32 from rfl, hrv, bind, Except.bind] at hf
  cases hsv : storeValue 32 v with
  | error f =>
    rw [hsv] at hf
    exact .inr ⟨f, rfl, hf.1⟩
  | ok v' =>
    rw [hsv] at hf
    exact .inl ⟨v', rfl, hf.1⟩

/-- **The event of store `j`**, at its site: `r` and `src` are the address register and the
source register of the site's instruction (`stPtr j`, `stSrc j`). -/
theorem ev_st (hpre : Pre P L mem0) (hg : g < L.threads) {j : Fin 128} {r src : Nat}
    (hf : Fires (Pos.st j).site.pc (eventTmpl Assumptions.all L g t (.mem (stAccess r src))) e o)
    (hat : (code L g).AtD ⟨site, w, p, x⟩ t) (hr : r ∈ Ref.live site.pc)
    (hs : src ∈ Ref.live site.pc) (er : stPtr j.val = r) (es : stSrc j.val = src)
    (h : RefAt P g (.st j) ⟨site, w, p, x⟩) : EvX P L g (.st j) x e := by
  subst er es
  obtain ⟨hsite, ht, -, -, hp⟩ := h
  dsimp only at hsite
  subst hsite
  have hb := stAddr_bounds hpre ht j
  have hs' := shared_lt hpre
  have r1 := reg_x hat hr (stPtr_opaque j)
  have r2 := reg_x hat hs (stSrc_opaque j)
  dsimp only at r1 r2 hp
  rw [hp, ownPtr, ← block_div hpre] at r1
  exact ev_store hpre hg hf r1 r2 (by omega) hb.1 hat.2.1

/-! ### A tensor store of the final state -/

/-- The specification of the `i`-th tensor store is `storeSpec` of `Ref/TensorStore.lean`. -/
theorem finalSpec_eq (P : Params) (L : Launch) (g i : Nat) :
    finalSpec P L g i = storeSpec P (g / L.block) 9
      [8 * i, 0, P.heads * seqOf P g + headOf P g] (P.sharedBase + (32768 + 4096 * i)) := rfl

/-- **The event of tensor store `i`**, at its site: `src` and `rc` are the registers of the
shared source address and of the first coordinate of the site's instruction. It is the issue of
`finalSpec`, never undefined behaviour. -/
theorem ev_ts (hpre : Pre P L mem0) (hg : g < L.threads) {i : Fin 16} {pc src rc : Nat}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensorStore (.reg 3410) [.reg rc, .reg 2055, .reg 2056] src 0 none .tile none)) e o)
    (hat : (code L g).AtD ⟨site, w, p, x⟩ t) (h3410 : 3410 ∈ Ref.live site.pc)
    (hsrc : src ∈ Ref.live site.pc) (hrc : rc ∈ Ref.live site.pc)
    (h2055 : 2055 ∈ Ref.live site.pc) (h2056 : 2056 ∈ Ref.live site.pc)
    (ks : kind src = .word 32) (kc : kind rc = .word 32)
    (es : tsSrc i.val = src) (ec : tsCoord i.val = rc)
    (h : RefAt P g (.ts i) ⟨site, w, p, x⟩) :
    e = ⟨pc, .tensorStore (P.objectBase 9) (finalSpec P L g i.val)⟩ := by
  subst es ec
  obtain ⟨-, -, -, h0, hpl, hs, hc⟩ := h
  have hsh := shared_lt hpre
  have ha := hpre.sharedAlignment
  have hp := plane_lt hpre hg
  have hr := hpre.planesRange
  have hi := i.isLt
  have rm := reg_g hat (r := 3410) h3410 (i := 9) rfl
  have r1 := reg_w hat hsrc (n := 32) ks
  have r2 := reg_w hat hrc (n := 32) kc
  have r3 := reg_w hat (r := 2055) h2055 (n := 32) rfl
  have r4 := reg_w hat (r := 2056) h2056 (n := 32) rfl
  dsimp only at r1 r2 r3 r4 h0 hpl hs hc
  rw [hs] at r1
  rw [hc] at r2
  rw [h0] at r3
  rw [hpl] at r4
  rw [finalSpec_eq]
  exact (tensorStore_event hpre (i := 9) paramName_9 (rs := [tsCoord i.val, 2055, 2056])
    (vs := [8 * i.val, 0, P.heads * seqOf P g + headOf P g]) hf rm r1 (by omega) (by omega)
    (.cons ⟨r2, by omega⟩ (.cons ⟨r3, by omega⟩ (.cons ⟨r4, by omega⟩ .nil))) rfl
    (show 8 * i.val * 4 % 16 = 0 by omega)).1

/-! ### The positions without a table -/

/-- No assumption of the kernel changes a proxy fence. -/
theorem ev_fence (hf : Fires 3774 (eventTmpl Assumptions.all L g t
      (.fence (.proxy (.async (some (.shared .cta))) none none))) e o) :
    e = ⟨3774, .fenceProxy (.async (some (.shared .cta))) none⟩ := by
  simp only [eventTmpl, fenceTmpl, Fires] at hf
  exact hf.1

/-- **The event at a position that is neither a store nor a tensor store.** -/
theorem ev_plain (pos : Pos) (hc : kernel.code[pos.site.pc]? = some ins)
    (hf : Fires pos.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hs : ∀ j, pos ≠ .st j) (hts : ∀ i, pos ≠ .ts i) : Ev P L g pos e := by
  cases pos with
  | st j => exact absurd rfl (hs j)
  | ts i => exact absurd rfl (hts i)
  | bar7 =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_7)
    exact hf.1
  | bar8 =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard7.code_bar_8)
    exact hf.1
  | bar9 =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard7.code_bar_9)
    exact hf.1
  | fence =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard7.code_fence_6)
    exact ev_fence hf
  | commit =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard7.code_bulkCopy_260)
    exact hf.1
  | bwait =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard7.code_bulkCopy_261)
    exact hf.1
  | exit =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard7.code_exit_0)
    exact hf.1

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

end

public section

/-! # Epilogue phase: the bytes of the sixteen tensor stores of the final state

The `i`-th tensor store of the store leader of a block (`finalSpec P L g i`, `Inv.lean`) copies
a box of 8 key columns by the 128 value rows of the block's plane of the final-state array
(tensor map 9, FP32 elements, 4096 bytes) out of the shared state buffer. A *slot* `(x, y, k)`
of the store is byte `k < 4` of the element in column `x < 8` of row `y < 128` of the box.

* `final_slot_lt`: a slot that the store reads or writes is in these ranges.
* `final_writeLoc`: **the global byte a slot writes**: byte `k` of the entry `(row y, column
  8 i + x)` of the final state of the block's sequence and head, `Params.stateLoc` (this is the
  write-location closed form for map 9, the counterpart of `Ref/TensorStore.lean:
  storeOut_writeLoc`).
* `final_readLoc`: **the shared byte a slot reads**: the swizzle of the byte's logical address
  `S + 32768 + 4096 i + 32 y + 4 x + k` in the block's window (`Ref/Swizzle.lean: swzAbs_base`:
  the model's 32-byte tile swizzle of map 9 is the kernel's address swizzle `swzN`, for both
  parities of `S / 128`).
* `final_read_owner`: the compute thread that wrote that shared byte in the epilogue
  (`finalOwner`) is thread `32 (y / 32) + 4 x + y / 2 % 4` of the block.
* `final_read_in`: every byte the store reads is in the FP32 buffer of the block's window.
* `final_noOob`: the store selects no out-of-bounds element.
* `final_cover`: every byte of every entry of the block's plane is the write location of a slot
  of one of the sixteen stores.

`S` is `P.sharedBase`; `swzN_eq_swzAbs` identifies this phase's `swzN` with the shared
`Ref.swzAbs`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence TensorDescriptor

noncomputable section
set_option linter.unusedSimpArgs false

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- This phase's swizzle is the reference layer's `swzAbs`. -/
theorem swzN_eq_swzAbs (a : Nat) : swzN a = swzAbs a := (swzAbs_eq_ite a).symm

/-! ### A store through the map of the final state -/

section Map9
variable {c x0 x2 src x y k : Nat}

theorem storeFinal_count :
    TensorTile.count (storeSpec P c 9 [x0, 0, x2] src).descriptor.box 0 = 8 := by
  simp [storeSpec, preMap, mapFinalState, stateMap, TensorTile.count, TensorTile.step]

theorem storeFinal_rows :
    TensorTile.rows (storeSpec P c 9 [x0, 0, x2] src).descriptor.box = 128 := by
  simp [storeSpec, preMap, mapFinalState, stateMap, TensorTile.count, TensorTile.step,
    TensorTile.rows, TensorTile.rowsOf]

theorem storeFinal_bytes : (storeSpec P c 9 [x0, 0, x2] src).descriptor.format.bytes = 4 := by
  simp [storeSpec, preMap, mapFinalState, stateMap, Format.bytes]

/-- The slot `(x, y, k)` of a store through map 9 exists exactly for `x < 8`, `y < 128`,
`k < 4`. -/
theorem storeFinal_slot (hx : x < 8) (hy : y < 128) (hk : k < 4) :
    TensorTransfer.slotAt (storeSpec P c 9 [x0, 0, x2] src).descriptor x y k =
      some ⟨⟨x, storeFinal_count ▸ hx⟩, ⟨y, storeFinal_rows ▸ hy⟩, ⟨k, storeFinal_bytes ▸ hk⟩⟩ := by
  simp only [TensorTransfer.slotAt]
  rw [dite_eq_left (storeFinal_count (P := P) ▸ hx), dite_eq_left (storeFinal_rows (P := P) ▸ hy),
    dite_eq_left (storeFinal_bytes (P := P) ▸ hk)]

theorem storeFinal_slot_lt
    (h : (TensorTransfer.slotAt (storeSpec P c 9 [x0, 0, x2] src).descriptor x y k).isSome) :
    x < 8 ∧ y < 128 ∧ k < 4 := by
  simp only [TensorTransfer.slotAt] at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      split at h
      · rename_i h3
        exact ⟨storeFinal_count (P := P) ▸ h1, storeFinal_rows (P := P) ▸ h2,
          storeFinal_bytes (P := P) ▸ h3⟩
      · cases h
    · cases h
  · cases h

/-- **The global byte a store through map 9 writes** for column `x`, row `y` and byte `k` of
its box: byte `k` of the entry `(row y, column x0 + x)` of plane `x2`. -/
theorem storeFinal_writeLoc (hx : x < 8) (hy : y < 128) (hk : k < 4) (h0 : x0 + 8 ≤ 128)
    (h2 : x2 < P.sequences * P.heads) :
    TensorStore.writeLoc (storeSpec P c 9 [x0, 0, x2] src) x y k =
      some ⟨.global, 0, P.finalBase + 65536 * x2 + 512 * y + 4 * (x0 + x) + k⟩ := by
  simp only [TensorStore.writeLoc, storeFinal_slot hx hy hk, Option.bind_some,
    TensorStore.destination, TensorBox.globalAddress, TensorTransfer.globalAddress]
  simp [storeSpec, preMap, mapFinalState, stateMap, TensorAddress.lookup,
    TensorAddress.byteAddress, geometry, TensorTransfer.coord, TensorTile.coord,
    TensorTransfer.index, TensorTile.indexOf, TensorTile.unflatten, TensorTile.count,
    TensorTile.step, Format.bytes]
  have hy1 : y % 128 = y := Nat.mod_eq_of_lt hy
  have hy2 : y / 128 = 0 := Nat.div_eq_of_lt hy
  have e : ∀ a b : Nat, ((a : Int) + (b : Int)).toNat = a + b := fun a b => by omega
  simp [Fin.forall_fin_succ, hy1, hy2, e]
  refine ⟨⟨⟨by omega, by omega, by exact_mod_cast h2⟩, by omega⟩, ?_⟩
  erw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ]
  simp
  ring

/-- **The shared byte a store through map 9 reads** for column `x`, row `y` and byte `k` of its
box, from a source address that is a multiple of 128: the swizzle of the logical address
`src + 32 y + 4 x + k`. -/
theorem storeFinal_readLoc (hx : x < 8) (hy : y < 128) (hk : k < 4) (hs : src % 128 = 0) :
    TensorStore.readLoc (storeSpec P c 9 [x0, 0, x2] src) x y k =
      some ⟨.shared, c, swzN (src + (32 * y + 4 * x + k))⟩ := by
  rw [swzN_eq_swzAbs, swzAbs_base _ _ hs]
  simp only [TensorStore.readLoc, storeFinal_slot hx hy hk, Option.map_some]
  simp [storeSpec, preMap, mapFinalState, stateMap, TensorBox.sharedLoc,
    TensorTile.sharedByte, TensorTile.linearByte, TensorTile.rowBytes, TensorTile.swizzleWidth,
    TensorTile.count, TensorTile.step, Format.bytes]
  congr 1
  omega

end Map9

/-! ### The sixteen stores of the final state -/

variable {x y k : Nat}

/-- A slot that a final-state store reads is in range. -/
theorem final_read_lt {i : Nat} {l : Loc}
    (h : TensorStore.readLoc (finalSpec P L g i) x y k = some l) : x < 8 ∧ y < 128 ∧ k < 4 := by
  rw [finalSpec_eq] at h
  simp only [TensorStore.readLoc, Option.map_eq_some_iff] at h
  obtain ⟨slot, hs, -⟩ := h
  exact storeFinal_slot_lt (by rw [hs]; rfl)

/-- A slot that a final-state store writes is in range. -/
theorem final_write_lt {i : Nat} {l : Loc}
    (h : TensorStore.writeLoc (finalSpec P L g i) x y k = some l) : x < 8 ∧ y < 128 ∧ k < 4 := by
  rw [finalSpec_eq] at h
  simp only [TensorStore.writeLoc, Option.bind_eq_some_iff] at h
  obtain ⟨slot, hs, -⟩ := h
  exact storeFinal_slot_lt (by rw [hs]; rfl)

/-- **The global byte that slot `(x, y, k)` of the `i`-th final-state store writes**: byte `k`
of the entry of value row `y` and key column `8 i + x` of the final state of the block's
sequence and head. -/
theorem final_writeLoc (hpre : Pre P L mem0) (hg : g < L.threads) (i : Fin 16) (hx : x < 8)
    (hy : y < 128) (hk : k < 4) :
    TensorStore.writeLoc (finalSpec P L g i.val) x y k =
      some ((P.stateLoc (seqOf P g) (headOf P g) ⟨y, hy⟩
        ⟨8 * i.val + x, by have := i.isLt; omega⟩).at k) := by
  have hi := i.isLt
  rw [finalSpec_eq, storeFinal_writeLoc hx hy hk (by omega) (plane_lt hpre hg)]
  simp only [Params.stateLoc, Loc.at, Nat.mul_comm P.heads]

/-- **The shared byte that slot `(x, y, k)` of the `i`-th final-state store reads**: the
swizzle of the logical address of the byte in the FP32 buffer of the block's window. -/
theorem final_readLoc (hpre : Pre P L mem0) (i : Fin 16) (hx : x < 8) (hy : y < 128)
    (hk : k < 4) :
    TensorStore.readLoc (finalSpec P L g i.val) x y k =
      some ⟨.shared, g / L.block,
        swzN (P.sharedBase + 32768 + 4096 * i.val + 32 * y + 4 * x + k)⟩ := by
  have ha := hpre.sharedAlignment
  rw [finalSpec_eq, storeFinal_readLoc hx hy hk (by omega)]
  congr 3
  omega

/-- **The compute thread that wrote the shared byte of a slot** of a final-state store. -/
theorem final_read_owner (i : Fin 16) (hx : x < 8) (hy : y < 128) (hk : k < 4) (c : Nat) :
    finalOwner P ⟨.shared, c, swzN (P.sharedBase + 32768 + 4096 * i.val + 32 * y + 4 * x + k)⟩ =
      32 * (y / 32) + 4 * x + y / 2 % 4 := by
  have hi := i.isLt
  unfold finalOwner
  rw [swzN_swzN]
  have e : P.sharedBase + 32768 + 4096 * i.val + 32 * y + 4 * x + k - P.sharedBase - 32768 =
      4096 * i.val + 32 * y + 4 * x + k := by omega
  rw [e]
  have d1 : (4096 * i.val + 32 * y + 4 * x + k) / 1024 = 4 * i.val + y / 32 := by omega
  have d2 : (4096 * i.val + 32 * y + 4 * x + k) / 4 = 8 * (128 * i.val + y) + x := by omega
  have d3 : (4096 * i.val + 32 * y + 4 * x + k) / 64 = 64 * i.val + y / 2 := by omega
  rw [d1, d2, d3]
  omega

/-- **Every byte a final-state store reads is in the FP32 buffer** of the issuer's block. -/
theorem final_read_in (i : Fin 16) {l : Loc}
    (h : TensorStore.readLoc (finalSpec P L g i.val) x y k = some l) :
    l.space = .shared ∧ l.cta = g / L.block ∧ P.sharedBase + 32768 ≤ l.addr ∧
      l.addr < P.sharedBase + 98304 := by
  have hi := i.isLt
  rw [finalSpec_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := readLoc_range h
  simp only [mapBytes] at h4
  exact ⟨h1, h2, by omega, by omega⟩

/-- **A final-state store selects no out-of-bounds element.** -/
theorem final_noOob (hpre : Pre P L mem0) (hg : g < L.threads) (i : Fin 16) :
    ¬ TensorHasOob (finalSpec P L g i.val).descriptor (finalSpec P L g i.val).origin
      (finalSpec P L g i.val).rows := by
  have hi := i.isLt
  rw [finalSpec_eq]
  exact storeFinal_noOob (by omega) rfl (plane_lt hpre hg)

/-- **The sixteen stores cover the plane**: every byte of every entry of the final state of the
block's sequence and head is the write location of a slot of one of them. -/
theorem final_cover (hpre : Pre P L mem0) (hg : g < L.threads) (v kk : Fin 128) {b : Nat}
    (hb : b < 4) : ∃ i : Fin 16, ∃ x,
      TensorStore.writeLoc (finalSpec P L g i.val) x v.val b =
        some ((P.stateLoc (seqOf P g) (headOf P g) v kk).at b) := by
  have hk := kk.isLt
  refine ⟨⟨kk.val / 8, by omega⟩, kk.val % 8, ?_⟩
  rw [final_writeLoc hpre hg ⟨kk.val / 8, by omega⟩ (Nat.mod_lt _ (by decide)) v.isLt hb]
  congr 3
  exact Fin.ext (by simp only; omega)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

end

end

section

public section

/-! # Epilogue phase: the invariant is kept, one lemma per shape of transition

`nxt g pos` is the position after `pos` in the sequence of the role of thread `g`. Every lemma
here says: from the reference invariant at a position (`RefAt`), the state that the generated
transition function gives is a state (the thread is not dead: the pointer runs of the stores
continue), and it satisfies the reference invariant at `nxt g pos`.

* `st_bar7`: the first barrier. A compute thread computes its base pointer (instructions 3115
  to 3127: the entry index `carryBase`, `cvta.shared.u64` of `shared_mem`, the sum) and the
  address of store 0; every other thread computes the two flags of the later branch.
* `st_next`: store `j` to store `j'= j + 1`, generic in the pointer run of the site: the
  generated lemma `r<pc>_ptr` of the thread layer (`Thread/RunPtr.lean`) gives the run's
  condition and the new address register from the base pointer; `Sites.lean` instantiates it
  for the 127 sites.
* `st_last`: the last store, to the proxy fence (the flags).
* `st_fence`, `st_bar8` (the branch: only the store leader goes on to the tensor stores, and
  computes the plane `H * seq + head` there), `ts_next` (tensor store `i` to `i + 1`, generic in
  the two registers the code between them writes), `ts_last`, `st_commit`, `st_bwait`,
  `st_bar9`.

`ord_nxt`, `onPath_nxt`, `bars_nxt`, `ord_inj`: the successor position is the next of the
role's sequence, and the ordinal names a position of the role. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### The successor position -/

theorem nxt_st {g : Nat} {j j' : Fin 128} (h : j'.val = j.val + 1) : nxt g (.st j) = .st j' := by
  have hlt : j.val + 1 < 128 := by have := j'.isLt; omega
  rw [nxt, dite_eq_left hlt]
  congr 1
  exact Fin.ext h.symm

theorem nxt_st_last {g : Nat} : nxt g (.st 127) = .fence := rfl

theorem nxt_ts {g : Nat} {i i' : Fin 16} (h : i'.val = i.val + 1) : nxt g (.ts i) = .ts i' := by
  have hlt : i.val + 1 < 16 := by have := i'.isLt; omega
  rw [nxt, dite_eq_left hlt]
  congr 1
  exact Fin.ext h.symm

theorem nxt_ts_last {g : Nat} : nxt g (.ts 15) = .commit := rfl

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {site : Site}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

theorem bars_nxt (pos : Pos) (he : pos ≠ .exit) :
    bars (nxt g pos) = bars pos + if pos.isBar then 1 else 0 := by
  cases pos with
  | bar7 =>
    by_cases hc : tid g < 128
    · rw [nxt, ite_eq_left hc]; rfl
    · rw [nxt, ite_eq_right hc]; rfl
  | st j =>
    by_cases hj : j.val + 1 < 128
    · rw [nxt, dite_eq_left hj]; rfl
    · rw [nxt, dite_eq_right hj]; rfl
  | fence => rfl
  | bar8 =>
    by_cases hc : tid g = 160
    · rw [nxt, ite_eq_left hc]; rfl
    · rw [nxt, ite_eq_right hc]; rfl
  | ts i =>
    by_cases hi : i.val + 1 < 16
    · rw [nxt, dite_eq_left hi]; rfl
    · rw [nxt, dite_eq_right hi]; rfl
  | commit => rfl
  | bwait => rfl
  | bar9 => rfl
  | exit => exact absurd rfl he

/-! ### Reads of rewritten files -/

theorem valueEx_one_self (x : Nat → Value) (r : Nat) (v : Value) :
    valueEx x [(r, v)] r = v := by
  simp [valueEx]

theorem valueEx_one_other (x : Nat → Value) {r r' : Nat} (v : Value) (h : r' ≠ r) :
    valueEx x [(r, v)] r' = x r' := by
  simp [valueEx, List.lookup, beq_eq_false_iff_ne.mpr h]

theorem setW_two_fst (w : Nat → BitVec 64) (a b : Nat) (va vb : BitVec 64) :
    setW [(a, va), (b, vb)] w a = va := by
  simp [setW]

theorem setW_two_snd (w : Nat → BitVec 64) {a b : Nat} (va vb : BitVec 64) (h : b ≠ a) :
    setW [(a, va), (b, vb)] w b = vb := by
  simp [setW, List.lookup, beq_eq_false_iff_ne.mpr h]

theorem setW_two_other (w : Nat → BitVec 64) {a b r : Nat} (va vb : BitVec 64) (ha : r ≠ a)
    (hb : r ≠ b) : setW [(a, va), (b, vb)] w r = w r := by
  simp [setW, List.lookup, beq_eq_false_iff_ne.mpr ha, beq_eq_false_iff_ne.mpr hb]

/-! ### The flags after the stores (instructions 3768 to 3773) -/

/-- The two flags that instructions 3768 to 3773 compute from `%r180` and `%r1736`. -/
theorem flags_of (h2042 : w 2042 = W (tid g))
    (h486 : 160 ≤ tid g → w 486 = W (if lane g = 0 then 1 else 0)) :
    Flags g ⟨site, w, setP [(78, scmpi .eq .b (w 486) 0),
      (81, scmpi .ne .b (sel (scmpi .lt .u (w 2042) 128) (i32 0)
        (sel (scmpi .lt .u (w 2042) 160) (i32 1) (i32 2))) 2)] p, x⟩ := by
  refine ⟨?_, fun h => ?_⟩
  · simp only [setP_apply, lookupLit, Option.getD_some, h2042]
    exact role_ne2 g
  · simp only [setP_apply, lookupLit, Option.getD_some, h486 h]
    exact elected_eq0 g

/-! ### The first barrier -/

/-- **After the first barrier**: a compute thread is at store 0 with its base pointer and the
address of the store; every other thread is at the proxy fence with the flags. -/
theorem st_bar7 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g .bar7 ⟨.bar 7, w, p, x⟩) :
    ∃ d', after_bar_7 L g ⟨.bar 7, w, p, x⟩ = some (some d') ∧ RefAt P g (nxt g .bar7) d' := by
  obtain ⟨-, h2042, h77, h486⟩ := h
  dsimp only at h2042 h77 h486
  have ht := tid_lt g
  have hs := shared_lt hpre
  by_cases hc : tid g < 128
  · -- a compute thread: the base pointer and the address of store 0
    have h77' : p 77 = false := by rw [h77]; exact decide_eq_false (by omega)
    have hblk : g / L.block < L.grid := by
      rw [block_div hpre, hpre.grid]
      exact cta_lt hpre hg
    have hcb := carryBase_lt hc
    have hcw := carry_word ⟨tid g, ht⟩
    simp only at hcw
    -- the file after the control code 3115 to 3125
    generalize hw' : setW [(2894, mulWide .u (or32 (or32 (andi (shl (w 2042) 4) 48)
      (shru (andi (w 2042) 31) 2)) (andi (shl (w 2042) 3) 7936)) 4),
      (2895, zext (sreg L.sharedBase))] w = w'
    have e2894 : w' 2894 = W (carryBase (tid g)) := by
      rw [← hw', setW_two_fst, h2042, hcw]
    have e2895 : w' 2895 = W P.sharedBase := by
      rw [← hw', setW_two_snd _ _ _ (by decide), sharedWord hpre, zext_W (by omega)]
    have e2042 : w' 2042 = W (tid g) := by
      rw [← hw', setW_two_other _ _ _ (by decide) (by decide), h2042]
    -- the conversion at 3126
    have hcv := Rules.cvta_eval (L := L) (g := g) (V := valueOf ⟨.bar 7, w', p, x⟩) (a := 2895)
      (w := 64) (x := W P.sharedBase) (by
        show Value.bits 64 (w' 2895) = _
        rw [e2895]) hg hblk (by
        rw [Rules.truncBits_64, toNat_W (by omega)]
        omega)
    rw [Rules.truncBits_64, toNat_W (show P.sharedBase < 2 ^ 64 by omega)] at hcv
    generalize hx' : valueEx x [(2896, Rules.cvtaVal L g (valueOf ⟨.bar 7, w', p, x⟩) 2895)] = x'
    have e2896 : x' 2896 = .ptr 64 true (.shared (g / L.block) (g / L.block))
        (W P.sharedBase) := by
      rw [← hx', valueEx_one_self, hcv.2]
    -- the run 3127 to 3131
    have hmv := movedBy_W (B := P.sharedBase) (c := carryBase (tid g)) (by omega)
    have hst := ptr_step (B := P.sharedBase + carryBase (tid g)) (k := 32768) (K := 32768) rfl
      (by omega)
    have hrun := r3127_ptr (V := valueOf ⟨.bar 7, w', p, x'⟩) (o := g / L.block)
      (c := g / L.block) (off := W P.sharedBase) (delta := W (carryBase (tid g))) (n := 64) (by
        rw [valueOf_opaque (by decide)]
        exact e2896) (by
        show Value.bits 64 (w' 2894) = _
        rw [e2894]) hmv.1 (by rw [hmv.2]; exact hst.1)
    rw [hmv.2, hst.2] at hrun
    refine ⟨⟨.store 18, w', p, valueEx x' (Run.r3127_facts1 (valueOf ⟨.bar 7, w', p, x'⟩))⟩,
      ?_, ?_⟩
    · simp only [after_bar_7, h77', Bool.false_eq_true, ↓reduceIte, tail_3126, tail_3127]
      rw [hw', under_pos hcv.1, hx', across_pos hrun.1]
    · rw [nxt, ite_eq_left hc]
      refine ⟨rfl, hc, e2042, ?_, ?_⟩
      · dsimp only
        rw [hrun.2, block_div hpre]
        simp only [valueEx, lookupLit, Option.getD_some]
      · dsimp only
        rw [hrun.2, block_div hpre]
        simp only [valueEx, stPtr, Fin.val_zero, getLit, lookupLit, Option.getD_some]
        rfl
  · -- the load warp and the store warp: the flags
    have h77' : p 77 = true := by rw [h77]; exact decide_eq_true (by omega)
    refine ⟨⟨.fenceProxy 3, w, setP [(78, scmpi .eq .b (w 486) 0),
      (81, scmpi .ne .b (sel (scmpi .lt .u (w 2042) 128) (i32 0)
        (sel (scmpi .lt .u (w 2042) 160) (i32 1) (i32 2))) 2)] p, x⟩, ?_, ?_⟩
    · simp only [after_bar_7, h77', ↓reduceIte]
    · rw [nxt, ite_eq_right hc]
      exact ⟨rfl, flags_of h2042 h486⟩

/-! ### The stores -/

/-- **From store `j` to store `j' = j + 1`**, generic in the pointer run between them: `hptr`
is the thread layer's lemma `r<pc>_ptr` of the run (its condition `cond` holds and its end
facts are the new address register `r` with the swizzled pointer, when the base pointer
`%rd651` holds a generic shared pointer and the move by the constant `K` stays in the
window). -/
theorem st_next (hpre : Pre P L mem0) {j j' : Fin 128} {site' : Site} {cond : Prop}
    {facts : List (Nat × Value)} {r k : Nat} {K : Int}
    (hs' : site' = (Pos.st j').site) (er : stPtr j'.val = r) (ek : stOff j'.val = k)
    (hK : K = (k : Int))
    (hptr : ∀ off, valueOf ⟨site, w, p, x⟩ 2897 = .ptr 64 true (.shared (cta g) (cta g)) off →
      Rules.MoveOk off K → cond ∧ facts = [(r, .ptr 64 true (.shared (cta g) (cta g))
        (Rules.swz (Rules.movedOff off K)))])
    (h : RefAt P g (.st j) ⟨site, w, p, x⟩) :
    ∃ d', across cond ⟨site', w, p, valueEx x facts⟩ = some (some d') ∧
      RefAt P g (.st j') d' := by
  obtain ⟨-, ht, h2042, hbase, -⟩ := h
  dsimp only at h2042 hbase
  subst er ek
  have hlt := stBase_lt hpre ht j'
  have hst := ptr_step (B := P.sharedBase + carryBase (tid g)) (k := stOff j'.val) hK hlt
  obtain ⟨hcond, hfacts⟩ := hptr _ (by rw [valueOf_opaque (by decide)]; exact hbase) hst.1
  refine ⟨_, across_pos hcond, hs', ht, h2042, ?_, ?_⟩
  · show valueEx x facts 2897 = _
    rw [hfacts, valueEx_one_other _ _ (stPtr_ne j').symm, hbase]
  · show valueEx x facts (stPtr j'.val) = _
    rw [hfacts, valueEx_one_self, hst.2]
    rfl

/-- **After the last store**: the proxy fence, with the flags. -/
theorem st_last (h : RefAt P g (.st 127) ⟨.store 145, w, p, x⟩) :
    RefAt P g .fence (after_store_145 L g ⟨.store 145, w, p, x⟩) := by
  obtain ⟨-, ht, h2042, -, -⟩ := h
  dsimp only at h2042
  exact ⟨rfl, flags_of h2042 (fun h => by omega)⟩

/-! ### The fence and the second barrier -/

theorem st_fence (h : RefAt P g .fence ⟨.fenceProxy 3, w, p, x⟩) :
    RefAt P g .bar8 (after_fenceProxy_3 L g ⟨.fenceProxy 3, w, p, x⟩) :=
  ⟨rfl, h.pos⟩

/-- **After the second barrier**: the store leader is at the first tensor store, with the
plane `H * seq + head` and the first source address; every other thread is at the third
barrier. -/
theorem st_bar8 (hpre : Pre P L mem0) (hg : g < L.threads)
    (h : RefAt P g .bar8 ⟨.bar 8, w, p, x⟩) :
    RefAt P g (nxt g .bar8) (after_bar_8 L g ⟨.bar 8, w, p, x⟩) := by
  obtain ⟨-, h81, h78⟩ := h
  dsimp only at h81 h78
  have hs := shared_lt hpre
  by_cases hl : tid g = 160
  · have h81' : p 81 = false := by rw [h81]; exact decide_eq_false (by omega)
    have h78' : p 78 = false := by
      rw [h78 (by omega)]
      exact decide_eq_false (by simp [((leader_iff g).mp hl).2])
    rw [nxt, ite_eq_left hl]
    refine ⟨?_, hl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [after_bar_8, h81', h78', Bool.or_self, Bool.false_eq_true, ↓reduceIte, tail_3778]
      rfl
    all_goals
      simp only [after_bar_8, h81', h78', Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        tail_3778, setW_apply, lookupLit, Option.getD_some, Option.getD_none, tsSrc, tsCoord,
        Fin.val_zero, getLit, planeWord hpre hg, sharedWord hpre]
    · rfl
    · exact addi_W (n := 32768) (by omega) (by omega)
    · rfl
  · have hor : (p 81 || p 78) = true := by
      by_cases h160 : tid g < 160
      · rw [h81, decide_eq_true h160, Bool.true_or]
      · have hne : lane g ≠ 0 := fun h0 => hl ((leader_iff g).mpr ⟨by omega, h0⟩)
        rw [h78 (by omega), decide_eq_true hne, Bool.or_true]
    rw [nxt, ite_eq_right hl]
    refine ⟨?_, trivial⟩
    simp only [after_bar_8, hor, ↓reduceIte]
    rfl

/-! ### The tensor stores -/

/-- The registers that the code between two tensor stores writes are neither `%r1783` nor the
two shared coordinate registers, and differ. -/
theorem ts_regs : ∀ i : Fin 16, 0 < i.val → tsSrc i.val ≠ 2089 ∧ tsSrc i.val ≠ 2055 ∧
    tsSrc i.val ≠ 2056 ∧ tsCoord i.val ≠ 2089 ∧ tsCoord i.val ≠ 2055 ∧ tsCoord i.val ≠ 2056 ∧
    tsCoord i.val ≠ tsSrc i.val := by
  decide

/-- **From tensor store `i` to tensor store `i' = i + 1`**, generic in the two registers that
the code between them writes: the source address `shared_mem + off` and the coordinate `c`. -/
theorem ts_next (hpre : Pre P L mem0) {i i' : Fin 16} {site' : Site} {rs rc : Nat}
    {off c : Int} (hi : 0 < i'.val) (hs' : site' = (Pos.ts i').site)
    (ers : tsSrc i'.val = rs) (erc : tsCoord i'.val = rc)
    (hoff : off = ((32768 + 4096 * i'.val : Nat) : Int)) (hc : c = ((8 * i'.val : Nat) : Int))
    (h : RefAt P g (.ts i) ⟨site, w, p, x⟩) :
    RefAt P g (.ts i') ⟨site', setW [(rs, addi (w 2089) off), (rc, i32 c)] w, p, x⟩ := by
  obtain ⟨-, hl, h2089, h2055, h2056, -, -⟩ := h
  dsimp only at h2089 h2055 h2056
  subst ers erc hoff hc
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := ts_regs i' hi
  have hs := shared_lt hpre
  have hi' := i'.isLt
  refine ⟨hs', hl, ?_, ?_, ?_, ?_, ?_⟩
  · show setW _ w 2089 = _
    rw [setW_two_other _ _ _ n1.symm n4.symm, h2089]
  · show setW _ w 2055 = _
    rw [setW_two_other _ _ _ n2.symm n5.symm, h2055]
  · show setW _ w 2056 = _
    rw [setW_two_other _ _ _ n3.symm n6.symm, h2056]
  · show setW _ w (tsSrc i'.val) = _
    rw [setW_two_fst, h2089]
    exact addi_W (by omega) (by omega)
  · show setW _ w (tsCoord i'.val) = _
    rw [setW_two_snd _ _ _ n7]
    exact i32_W (by omega)

/-- **After the last tensor store**: the group commit. -/
theorem ts_last (h : RefAt P g (.ts 15) ⟨.tensorCopy 257, w, p, x⟩) :
    RefAt P g .commit (after_tensorCopy_257 L g ⟨.tensorCopy 257, w, p, x⟩) :=
  ⟨rfl, h.pos.1⟩

theorem st_commit (h : RefAt P g .commit ⟨.bulkCommit 1, w, p, x⟩) :
    RefAt P g .bwait (after_bulkCommit_1 L g ⟨.bulkCommit 1, w, p, x⟩) :=
  ⟨rfl, h.pos⟩

theorem st_bwait (h : RefAt P g .bwait ⟨.bulkWait 1, w, p, x⟩) :
    RefAt P g .bar9 (after_bulkWait_1 L g ⟨.bulkWait 1, w, p, x⟩) :=
  ⟨rfl, trivial⟩

theorem st_bar9 (h : RefAt P g .bar9 ⟨.bar 9, w, p, x⟩) :
    RefAt P g .exit (after_bar_9 L g ⟨.bar 9, w, p, x⟩) :=
  ⟨rfl, trivial⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Epilogue

end
end
