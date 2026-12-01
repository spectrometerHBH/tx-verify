-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.StartupTransitions

/-! # Epilogue register transitions -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `store_27` (3177: `st.b32 [%rd691], %r1898`). -/
@[expose]
def after_store_27 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3178 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_28` (3182: `st.b32 [%rd695], %r1897`). -/
@[expose]
def after_store_28 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3183 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_29` (3187: `st.b32 [%rd699], %r1896`). -/
@[expose]
def after_store_29 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3188 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_30` (3192: `st.b32 [%rd703], %r1895`). -/
@[expose]
def after_store_30 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3193 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_31` (3197: `st.b32 [%rd707], %r1894`). -/
@[expose]
def after_store_31 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3198 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_32` (3202: `st.b32 [%rd711], %r1893`). -/
@[expose]
def after_store_32 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3203 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_33` (3207: `st.b32 [%rd715], %r1892`). -/
@[expose]
def after_store_33 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3208 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_34` (3212: `st.b32 [%rd719], %r1891`). -/
@[expose]
def after_store_34 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3213 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_35` (3217: `st.b32 [%rd723], %r1890`). -/
@[expose]
def after_store_35 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3218 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_36` (3222: `st.b32 [%rd727], %r1889`). -/
@[expose]
def after_store_36 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3223 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_37` (3227: `st.b32 [%rd731], %r1888`). -/
@[expose]
def after_store_37 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3228 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_38` (3232: `st.b32 [%rd735], %r1887`). -/
@[expose]
def after_store_38 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3233 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_39` (3237: `st.b32 [%rd739], %r1886`). -/
@[expose]
def after_store_39 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3238 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_40` (3242: `st.b32 [%rd743], %r1885`). -/
@[expose]
def after_store_40 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3243 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_41` (3247: `st.b32 [%rd747], %r1884`). -/
@[expose]
def after_store_41 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3248 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_42` (3252: `st.b32 [%rd751], %r1883`). -/
@[expose]
def after_store_42 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3253 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_43` (3257: `st.b32 [%rd755], %r1882`). -/
@[expose]
def after_store_43 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3258 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_44` (3262: `st.b32 [%rd759], %r1881`). -/
@[expose]
def after_store_44 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3263 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_45` (3267: `st.b32 [%rd763], %r1880`). -/
@[expose]
def after_store_45 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3268 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_46` (3272: `st.b32 [%rd767], %r1879`). -/
@[expose]
def after_store_46 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3273 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_47` (3277: `st.b32 [%rd771], %r1878`). -/
@[expose]
def after_store_47 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3278 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_48` (3282: `st.b32 [%rd775], %r1877`). -/
@[expose]
def after_store_48 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3283 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_49` (3287: `st.b32 [%rd779], %r1876`). -/
@[expose]
def after_store_49 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3288 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_50` (3292: `st.b32 [%rd783], %r1875`). -/
@[expose]
def after_store_50 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3293 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_51` (3297: `st.b32 [%rd787], %r1874`). -/
@[expose]
def after_store_51 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3298 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_52` (3302: `st.b32 [%rd791], %r1873`). -/
@[expose]
def after_store_52 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3303 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_53` (3307: `st.b32 [%rd795], %r1872`). -/
@[expose]
def after_store_53 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3308 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_54` (3312: `st.b32 [%rd799], %r1871`). -/
@[expose]
def after_store_54 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3313 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_55` (3317: `st.b32 [%rd803], %r1870`). -/
@[expose]
def after_store_55 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3318 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_56` (3322: `st.b32 [%rd807], %r1869`). -/
@[expose]
def after_store_56 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3323 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_57` (3327: `st.b32 [%rd811], %r1868`). -/
@[expose]
def after_store_57 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3328 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_58` (3332: `st.b32 [%rd815], %r1867`). -/
@[expose]
def after_store_58 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3333 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_59` (3337: `st.b32 [%rd819], %r1866`). -/
@[expose]
def after_store_59 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3338 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_60` (3342: `st.b32 [%rd823], %r1865`). -/
@[expose]
def after_store_60 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3343 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_61` (3347: `st.b32 [%rd827], %r1864`). -/
@[expose]
def after_store_61 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3348 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_62` (3352: `st.b32 [%rd831], %r1863`). -/
@[expose]
def after_store_62 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3353 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_63` (3357: `st.b32 [%rd835], %r1862`). -/
@[expose]
def after_store_63 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3358 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_64` (3362: `st.b32 [%rd839], %r1861`). -/
@[expose]
def after_store_64 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3363 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_65` (3367: `st.b32 [%rd843], %r1860`). -/
@[expose]
def after_store_65 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3368 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_66` (3372: `st.b32 [%rd847], %r1859`). -/
@[expose]
def after_store_66 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3373 L g ⟨d.site, d.w, d.p, d.x⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `store_67` (3377: `st.b32 [%rd851], %r1858`). -/
@[expose]
def after_store_67 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3378 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_68` (3382: `st.b32 [%rd855], %r1857`). -/
@[expose]
def after_store_68 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3383 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_69` (3387: `st.b32 [%rd859], %r1856`). -/
@[expose]
def after_store_69 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3388 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_70` (3392: `st.b32 [%rd863], %r1855`). -/
@[expose]
def after_store_70 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3393 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_71` (3397: `st.b32 [%rd867], %r1854`). -/
@[expose]
def after_store_71 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3398 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_72` (3402: `st.b32 [%rd871], %r1853`). -/
@[expose]
def after_store_72 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3403 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_73` (3407: `st.b32 [%rd875], %r1852`). -/
@[expose]
def after_store_73 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3408 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_74` (3412: `st.b32 [%rd879], %r1851`). -/
@[expose]
def after_store_74 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3413 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_75` (3417: `st.b32 [%rd883], %r1850`). -/
@[expose]
def after_store_75 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3418 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_76` (3422: `st.b32 [%rd887], %r1849`). -/
@[expose]
def after_store_76 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3423 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_77` (3427: `st.b32 [%rd891], %r1848`). -/
@[expose]
def after_store_77 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3428 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_78` (3432: `st.b32 [%rd895], %r1847`). -/
@[expose]
def after_store_78 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3433 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_79` (3437: `st.b32 [%rd899], %r1846`). -/
@[expose]
def after_store_79 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3438 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_80` (3442: `st.b32 [%rd903], %r1845`). -/
@[expose]
def after_store_80 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3443 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_81` (3447: `st.b32 [%rd907], %r1844`). -/
@[expose]
def after_store_81 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3448 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_82` (3452: `st.b32 [%rd911], %r1843`). -/
@[expose]
def after_store_82 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3453 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_83` (3457: `st.b32 [%rd915], %r1842`). -/
@[expose]
def after_store_83 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3458 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_84` (3462: `st.b32 [%rd919], %r1841`). -/
@[expose]
def after_store_84 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3463 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_85` (3467: `st.b32 [%rd923], %r1840`). -/
@[expose]
def after_store_85 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3468 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_86` (3472: `st.b32 [%rd927], %r1839`). -/
@[expose]
def after_store_86 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3473 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_87` (3477: `st.b32 [%rd931], %r1838`). -/
@[expose]
def after_store_87 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3478 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_88` (3482: `st.b32 [%rd935], %r1837`). -/
@[expose]
def after_store_88 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3483 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_89` (3487: `st.b32 [%rd939], %r1836`). -/
@[expose]
def after_store_89 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3488 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_90` (3492: `st.b32 [%rd943], %r1835`). -/
@[expose]
def after_store_90 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3493 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_91` (3497: `st.b32 [%rd947], %r1834`). -/
@[expose]
def after_store_91 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3498 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_92` (3502: `st.b32 [%rd951], %r1833`). -/
@[expose]
def after_store_92 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3503 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_93` (3507: `st.b32 [%rd955], %r1832`). -/
@[expose]
def after_store_93 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3508 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_94` (3512: `st.b32 [%rd959], %r1831`). -/
@[expose]
def after_store_94 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3513 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_95` (3517: `st.b32 [%rd963], %r1830`). -/
@[expose]
def after_store_95 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3518 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_96` (3522: `st.b32 [%rd967], %r1829`). -/
@[expose]
def after_store_96 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3523 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_97` (3527: `st.b32 [%rd971], %r1828`). -/
@[expose]
def after_store_97 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3528 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_98` (3532: `st.b32 [%rd975], %r1827`). -/
@[expose]
def after_store_98 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3533 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_99` (3537: `st.b32 [%rd979], %r1826`). -/
@[expose]
def after_store_99 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3538 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_100` (3542: `st.b32 [%rd983], %r1825`). -/
@[expose]
def after_store_100 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3543 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_101` (3547: `st.b32 [%rd987], %r1824`). -/
@[expose]
def after_store_101 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3548 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_102` (3552: `st.b32 [%rd991], %r1823`). -/
@[expose]
def after_store_102 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3553 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_103` (3557: `st.b32 [%rd995], %r1822`). -/
@[expose]
def after_store_103 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3558 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_104` (3562: `st.b32 [%rd999], %r1821`). -/
@[expose]
def after_store_104 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3563 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_105` (3567: `st.b32 [%rd1003], %r1820`). -/
@[expose]
def after_store_105 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3568 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_106` (3572: `st.b32 [%rd1007], %r1819`). -/
@[expose]
def after_store_106 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3573 L g ⟨d.site, d.w, d.p, d.x⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `store_107` (3577: `st.b32 [%rd1011], %r1818`). -/
@[expose]
def after_store_107 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3578 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_108` (3582: `st.b32 [%rd1015], %r1817`). -/
@[expose]
def after_store_108 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3583 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_109` (3587: `st.b32 [%rd1019], %r1816`). -/
@[expose]
def after_store_109 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3588 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_110` (3592: `st.b32 [%rd1023], %r1815`). -/
@[expose]
def after_store_110 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3593 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_111` (3597: `st.b32 [%rd1027], %r1814`). -/
@[expose]
def after_store_111 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3598 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_112` (3602: `st.b32 [%rd1031], %r1813`). -/
@[expose]
def after_store_112 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3603 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_113` (3607: `st.b32 [%rd1035], %r1812`). -/
@[expose]
def after_store_113 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3608 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_114` (3612: `st.b32 [%rd1039], %r1908`). -/
@[expose]
def after_store_114 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3613 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_115` (3617: `st.b32 [%rd1043], %r1909`). -/
@[expose]
def after_store_115 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3618 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_116` (3622: `st.b32 [%rd1047], %r1910`). -/
@[expose]
def after_store_116 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3623 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_117` (3627: `st.b32 [%rd1051], %r1911`). -/
@[expose]
def after_store_117 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3628 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_118` (3632: `st.b32 [%rd1055], %r1912`). -/
@[expose]
def after_store_118 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3633 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_119` (3637: `st.b32 [%rd1059], %r1913`). -/
@[expose]
def after_store_119 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3638 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_120` (3642: `st.b32 [%rd1063], %r1914`). -/
@[expose]
def after_store_120 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3643 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_121` (3647: `st.b32 [%rd1067], %r1915`). -/
@[expose]
def after_store_121 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3648 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_122` (3652: `st.b32 [%rd1071], %r1916`). -/
@[expose]
def after_store_122 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3653 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_123` (3657: `st.b32 [%rd1075], %r1917`). -/
@[expose]
def after_store_123 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3658 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_124` (3662: `st.b32 [%rd1079], %r1918`). -/
@[expose]
def after_store_124 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3663 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_125` (3667: `st.b32 [%rd1083], %r1919`). -/
@[expose]
def after_store_125 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3668 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_126` (3672: `st.b32 [%rd1087], %r1920`). -/
@[expose]
def after_store_126 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3673 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_127` (3677: `st.b32 [%rd1091], %r1921`). -/
@[expose]
def after_store_127 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3678 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_128` (3682: `st.b32 [%rd1095], %r1922`). -/
@[expose]
def after_store_128 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3683 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_129` (3687: `st.b32 [%rd1099], %r1923`). -/
@[expose]
def after_store_129 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3688 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_130` (3692: `st.b32 [%rd1103], %r1924`). -/
@[expose]
def after_store_130 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3693 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_131` (3697: `st.b32 [%rd1107], %r1925`). -/
@[expose]
def after_store_131 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3698 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_132` (3702: `st.b32 [%rd1111], %r1926`). -/
@[expose]
def after_store_132 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3703 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_133` (3707: `st.b32 [%rd1115], %r1927`). -/
@[expose]
def after_store_133 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3708 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_134` (3712: `st.b32 [%rd1119], %r1928`). -/
@[expose]
def after_store_134 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3713 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_135` (3717: `st.b32 [%rd1123], %r1929`). -/
@[expose]
def after_store_135 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3718 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_136` (3722: `st.b32 [%rd1127], %r1930`). -/
@[expose]
def after_store_136 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3723 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_137` (3727: `st.b32 [%rd1131], %r1931`). -/
@[expose]
def after_store_137 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3728 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_138` (3732: `st.b32 [%rd1135], %r1932`). -/
@[expose]
def after_store_138 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3733 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_139` (3737: `st.b32 [%rd1139], %r1933`). -/
@[expose]
def after_store_139 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3738 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_140` (3742: `st.b32 [%rd1143], %r1934`). -/
@[expose]
def after_store_140 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3743 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_141` (3747: `st.b32 [%rd1147], %r1935`). -/
@[expose]
def after_store_141 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3748 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_142` (3752: `st.b32 [%rd1151], %r1936`). -/
@[expose]
def after_store_142 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3753 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_143` (3757: `st.b32 [%rd1155], %r1937`). -/
@[expose]
def after_store_143 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3758 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_144` (3762: `st.b32 [%rd1159], %r1938`). -/
@[expose]
def after_store_144 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3763 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_145` (3767: `st.b32 [%rd1163], %r1939`). -/
@[expose]
def after_store_145 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3768: setp.eq.b32 %p78, %r180, 0
  let p78 : Bool := (scmpi .eq .b (d.w 486) 0)
  -- 3769: setp.lt.u32 %p79, %r1736, 128
  let p79 : Bool := (scmpi .lt .u (d.w 2042) 128)
  -- 3770: setp.lt.u32 %p80, %r1736, 160
  let p80 : Bool := (scmpi .lt .u (d.w 2042) 160)
  -- 3771: selp.b32 %r1746, 1, 2, %p80
  let r2052 : BitVec 64 := (sel p80 (i32 1) (i32 2))
  -- 3772: selp.b32 %r1747, 0, %r1746, %p79
  let r2053 : BitVec 64 := (sel p79 (i32 0) r2052)
  -- 3773: setp.ne.b32 %p81, %r1747, 2
  let p81 : Bool := (scmpi .ne .b r2053 2)
  ⟨.fenceProxy 3, d.w, setP [(78, p78), (81, p81)] d.p, d.x⟩

/-- After `fenceProxy_3` (3774: `fence.proxy.async.shared::cta `). -/
@[expose]
def after_fenceProxy_3 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.bar 8, d.w, d.p, d.x⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `bar_8` (3775: `bar.sync 0`). -/
@[expose]
def after_bar_8 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3776: or.pred %p82, %p81, %p78
  let p82 : Bool := ((d.p 81) || (d.p 78))
  if p82 then
    ⟨.bar 9, d.w, d.p, d.x⟩
  else
    tail_3778 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `tensorCopy_242` (3786: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_242 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3787: add.s32 %r1751, %r1783, 36864
  let r2057 : BitVec 64 := (addi (d.w 2089) 36864)
  -- 3788: mov.b32 %r1752, 8
  let r2058 : BitVec 64 := (i32 8)
  ⟨.tensorCopy 243, setW [(2057, r2057), (2058, r2058)] d.w, d.p, d.x⟩

/-- After `tensorCopy_243` (3789: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_243 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3790: add.s32 %r1753, %r1783, 40960
  let r2059 : BitVec 64 := (addi (d.w 2089) 40960)
  -- 3791: mov.b32 %r1754, 16
  let r2060 : BitVec 64 := (i32 16)
  ⟨.tensorCopy 244, setW [(2059, r2059), (2060, r2060)] d.w, d.p, d.x⟩

/-- After `tensorCopy_244` (3792: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_244 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3793: add.s32 %r1755, %r1783, 45056
  let r2061 : BitVec 64 := (addi (d.w 2089) 45056)
  -- 3794: mov.b32 %r1756, 24
  let r2062 : BitVec 64 := (i32 24)
  ⟨.tensorCopy 245, setW [(2061, r2061), (2062, r2062)] d.w, d.p, d.x⟩

/-- After `tensorCopy_245` (3795: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_245 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3796: add.s32 %r1757, %r1783, 49152
  let r2063 : BitVec 64 := (addi (d.w 2089) 49152)
  -- 3797: mov.b32 %r1758, 32
  let r2064 : BitVec 64 := (i32 32)
  ⟨.tensorCopy 246, setW [(2063, r2063), (2064, r2064)] d.w, d.p, d.x⟩

/-- After `tensorCopy_246` (3798: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_246 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3799: add.s32 %r1759, %r1783, 53248
  let r2065 : BitVec 64 := (addi (d.w 2089) 53248)
  -- 3800: mov.b32 %r1760, 40
  let r2066 : BitVec 64 := (i32 40)
  ⟨.tensorCopy 247, setW [(2065, r2065), (2066, r2066)] d.w, d.p, d.x⟩

/-- After `tensorCopy_247` (3801: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_247 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3802: add.s32 %r1761, %r1783, 57344
  let r2067 : BitVec 64 := (addi (d.w 2089) 57344)
  -- 3803: mov.b32 %r1762, 48
  let r2068 : BitVec 64 := (i32 48)
  ⟨.tensorCopy 248, setW [(2067, r2067), (2068, r2068)] d.w, d.p, d.x⟩

/-- After `tensorCopy_248` (3804: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_248 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3805: add.s32 %r1763, %r1783, 61440
  let r2069 : BitVec 64 := (addi (d.w 2089) 61440)
  -- 3806: mov.b32 %r1764, 56
  let r2070 : BitVec 64 := (i32 56)
  ⟨.tensorCopy 249, setW [(2069, r2069), (2070, r2070)] d.w, d.p, d.x⟩

/-- After `tensorCopy_249` (3807: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_249 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3808: add.s32 %r1765, %r1783, 65536
  let r2071 : BitVec 64 := (addi (d.w 2089) 65536)
  -- 3809: mov.b32 %r1766, 64
  let r2072 : BitVec 64 := (i32 64)
  ⟨.tensorCopy 250, setW [(2071, r2071), (2072, r2072)] d.w, d.p, d.x⟩

/-- After `tensorCopy_250` (3810: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_250 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3811: add.s32 %r1767, %r1783, 69632
  let r2073 : BitVec 64 := (addi (d.w 2089) 69632)
  -- 3812: mov.b32 %r1768, 72
  let r2074 : BitVec 64 := (i32 72)
  ⟨.tensorCopy 251, setW [(2073, r2073), (2074, r2074)] d.w, d.p, d.x⟩

/-- After `tensorCopy_251` (3813: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_251 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3814: add.s32 %r1769, %r1783, 73728
  let r2075 : BitVec 64 := (addi (d.w 2089) 73728)
  -- 3815: mov.b32 %r1770, 80
  let r2076 : BitVec 64 := (i32 80)
  ⟨.tensorCopy 252, setW [(2075, r2075), (2076, r2076)] d.w, d.p, d.x⟩

/-- After `tensorCopy_252` (3816: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_252 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3817: add.s32 %r1771, %r1783, 77824
  let r2077 : BitVec 64 := (addi (d.w 2089) 77824)
  -- 3818: mov.b32 %r1772, 88
  let r2078 : BitVec 64 := (i32 88)
  ⟨.tensorCopy 253, setW [(2077, r2077), (2078, r2078)] d.w, d.p, d.x⟩

/-- After `tensorCopy_253` (3819: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_253 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3820: add.s32 %r1773, %r1783, 81920
  let r2079 : BitVec 64 := (addi (d.w 2089) 81920)
  -- 3821: mov.b32 %r1774, 96
  let r2080 : BitVec 64 := (i32 96)
  ⟨.tensorCopy 254, setW [(2079, r2079), (2080, r2080)] d.w, d.p, d.x⟩

/-- After `tensorCopy_254` (3822: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_254 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3823: add.s32 %r1775, %r1783, 86016
  let r2081 : BitVec 64 := (addi (d.w 2089) 86016)
  -- 3824: mov.b32 %r1776, 104
  let r2082 : BitVec 64 := (i32 104)
  ⟨.tensorCopy 255, setW [(2081, r2081), (2082, r2082)] d.w, d.p, d.x⟩

/-- After `tensorCopy_255` (3825: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_255 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3826: add.s32 %r1777, %r1783, 90112
  let r2083 : BitVec 64 := (addi (d.w 2089) 90112)
  -- 3827: mov.b32 %r1778, 112
  let r2084 : BitVec 64 := (i32 112)
  ⟨.tensorCopy 256, setW [(2083, r2083), (2084, r2084)] d.w, d.p, d.x⟩

/-- After `tensorCopy_256` (3828: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_256 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3829: add.s32 %r1779, %r1783, 94208
  let r2085 : BitVec 64 := (addi (d.w 2089) 94208)
  -- 3830: mov.b32 %r1780, 120
  let r2086 : BitVec 64 := (i32 120)
  ⟨.tensorCopy 257, setW [(2085, r2085), (2086, r2086)] d.w, d.p, d.x⟩

/-- After `tensorCopy_257` (3831: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_257 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.bulkCommit 1, d.w, d.p, d.x⟩

/-- After `bulkCommit_1` (3832: `cp.async.bulk.commit_group `). -/
@[expose]
def after_bulkCommit_1 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.bulkWait 1, d.w, d.p, d.x⟩

/-- After `bulkWait_1` (3833: `cp.async.bulk.wait_group.read 0`). -/
@[expose]
def after_bulkWait_1 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.bar 9, d.w, d.p, d.x⟩

/-- After `bar_9` (3834: `bar.sync 0`). -/
@[expose]
def after_bar_9 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.exit 0, d.w, d.p, d.x⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end
