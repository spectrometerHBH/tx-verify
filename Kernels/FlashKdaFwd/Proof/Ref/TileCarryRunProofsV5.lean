-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.TileCarryRuns
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Ref.FirstCarryRunProofsV5
import Kernels.FlashKdaFwd.Proof.Cert.Paths6
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard6

/-! # TileCarry scalar run correctness -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread.Run

open PTX PTX.Flow

noncomputable section

public section

theorem r1246_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1246 (r1246_facts0 V) 1250
      (r1246_facts1 V) (r1246_cond V) :=
  carrySwizzle (base := 2250) (p := 2747) (s := 2748) (m := 2749) (d := 2750) (k := 81952)
    (by decide) (cert_code% 1246) (cert_code% 1247) (cert_code% 1248) (cert_code% 1249)

theorem r1251_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1251 (r1251_facts0 V) 1255
      (r1251_facts1 V) (r1251_cond V) :=
  carrySwizzle (base := 2250) (p := 2751) (s := 2752) (m := 2753) (d := 2754) (k := 86016)
    (by decide) (cert_code% 1251) (cert_code% 1252) (cert_code% 1253) (cert_code% 1254)

theorem r1256_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1256 (r1256_facts0 V) 1260
      (r1256_facts1 V) (r1256_cond V) :=
  carrySwizzle (base := 2250) (p := 2755) (s := 2756) (m := 2757) (d := 2758) (k := 86048)
    (by decide) (cert_code% 1256) (cert_code% 1257) (cert_code% 1258) (cert_code% 1259)

theorem r1261_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1261 (r1261_facts0 V) 1265
      (r1261_facts1 V) (r1261_cond V) :=
  carrySwizzle (base := 2250) (p := 2759) (s := 2760) (m := 2761) (d := 2762) (k := 82176)
    (by decide) (cert_code% 1261) (cert_code% 1262) (cert_code% 1263) (cert_code% 1264)

theorem r1266_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1266 (r1266_facts0 V) 1270
      (r1266_facts1 V) (r1266_cond V) :=
  carrySwizzle (base := 2250) (p := 2763) (s := 2764) (m := 2765) (d := 2766) (k := 82208)
    (by decide) (cert_code% 1266) (cert_code% 1267) (cert_code% 1268) (cert_code% 1269)

theorem r1271_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1271 (r1271_facts0 V) 1275
      (r1271_facts1 V) (r1271_cond V) :=
  carrySwizzle (base := 2250) (p := 2767) (s := 2768) (m := 2769) (d := 2770) (k := 86272)
    (by decide) (cert_code% 1271) (cert_code% 1272) (cert_code% 1273) (cert_code% 1274)

theorem r1276_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1276 (r1276_facts0 V) 1280
      (r1276_facts1 V) (r1276_cond V) :=
  carrySwizzle (base := 2250) (p := 2771) (s := 2772) (m := 2773) (d := 2774) (k := 86304)
    (by decide) (cert_code% 1276) (cert_code% 1277) (cert_code% 1278) (cert_code% 1279)

theorem r1281_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1281 (r1281_facts0 V) 1285
      (r1281_facts1 V) (r1281_cond V) :=
  carrySwizzle (base := 2250) (p := 2775) (s := 2776) (m := 2777) (d := 2778) (k := 82432)
    (by decide) (cert_code% 1281) (cert_code% 1282) (cert_code% 1283) (cert_code% 1284)

theorem r1286_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1286 (r1286_facts0 V) 1290
      (r1286_facts1 V) (r1286_cond V) :=
  carrySwizzle (base := 2250) (p := 2779) (s := 2780) (m := 2781) (d := 2782) (k := 82464)
    (by decide) (cert_code% 1286) (cert_code% 1287) (cert_code% 1288) (cert_code% 1289)

theorem r1291_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1291 (r1291_facts0 V) 1295
      (r1291_facts1 V) (r1291_cond V) :=
  carrySwizzle (base := 2250) (p := 2783) (s := 2784) (m := 2785) (d := 2786) (k := 86528)
    (by decide) (cert_code% 1291) (cert_code% 1292) (cert_code% 1293) (cert_code% 1294)

theorem r1296_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1296 (r1296_facts0 V) 1300
      (r1296_facts1 V) (r1296_cond V) :=
  carrySwizzle (base := 2250) (p := 2787) (s := 2788) (m := 2789) (d := 2790) (k := 86560)
    (by decide) (cert_code% 1296) (cert_code% 1297) (cert_code% 1298) (cert_code% 1299)

theorem r1301_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1301 (r1301_facts0 V) 1305
      (r1301_facts1 V) (r1301_cond V) :=
  carrySwizzle (base := 2250) (p := 2791) (s := 2792) (m := 2793) (d := 2794) (k := 82688)
    (by decide) (cert_code% 1301) (cert_code% 1302) (cert_code% 1303) (cert_code% 1304)

theorem r1306_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1306 (r1306_facts0 V) 1310
      (r1306_facts1 V) (r1306_cond V) :=
  carrySwizzle (base := 2250) (p := 2795) (s := 2796) (m := 2797) (d := 2798) (k := 82720)
    (by decide) (cert_code% 1306) (cert_code% 1307) (cert_code% 1308) (cert_code% 1309)

theorem r1311_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1311 (r1311_facts0 V) 1315
      (r1311_facts1 V) (r1311_cond V) :=
  carrySwizzle (base := 2250) (p := 2799) (s := 2800) (m := 2801) (d := 2802) (k := 86784)
    (by decide) (cert_code% 1311) (cert_code% 1312) (cert_code% 1313) (cert_code% 1314)

theorem r1316_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1316 (r1316_facts0 V) 1320
      (r1316_facts1 V) (r1316_cond V) :=
  carrySwizzle (base := 2250) (p := 2803) (s := 2804) (m := 2805) (d := 2806) (k := 86816)
    (by decide) (cert_code% 1316) (cert_code% 1317) (cert_code% 1318) (cert_code% 1319)

theorem r1321_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1321 (r1321_facts0 V) 1325
      (r1321_facts1 V) (r1321_cond V) :=
  carrySwizzle (base := 2250) (p := 2807) (s := 2808) (m := 2809) (d := 2810) (k := 90112)
    (by decide) (cert_code% 1321) (cert_code% 1322) (cert_code% 1323) (cert_code% 1324)

theorem r1326_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1326 (r1326_facts0 V) 1330
      (r1326_facts1 V) (r1326_cond V) :=
  carrySwizzle (base := 2250) (p := 2811) (s := 2812) (m := 2813) (d := 2814) (k := 90144)
    (by decide) (cert_code% 1326) (cert_code% 1327) (cert_code% 1328) (cert_code% 1329)

theorem r1331_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1331 (r1331_facts0 V) 1335
      (r1331_facts1 V) (r1331_cond V) :=
  carrySwizzle (base := 2250) (p := 2815) (s := 2816) (m := 2817) (d := 2818) (k := 94208)
    (by decide) (cert_code% 1331) (cert_code% 1332) (cert_code% 1333) (cert_code% 1334)

theorem r1336_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1336 (r1336_facts0 V) 1340
      (r1336_facts1 V) (r1336_cond V) :=
  carrySwizzle (base := 2250) (p := 2819) (s := 2820) (m := 2821) (d := 2822) (k := 94240)
    (by decide) (cert_code% 1336) (cert_code% 1337) (cert_code% 1338) (cert_code% 1339)

theorem r1341_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1341 (r1341_facts0 V) 1345
      (r1341_facts1 V) (r1341_cond V) :=
  carrySwizzle (base := 2250) (p := 2823) (s := 2824) (m := 2825) (d := 2826) (k := 90368)
    (by decide) (cert_code% 1341) (cert_code% 1342) (cert_code% 1343) (cert_code% 1344)

theorem r1346_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1346 (r1346_facts0 V) 1350
      (r1346_facts1 V) (r1346_cond V) :=
  carrySwizzle (base := 2250) (p := 2827) (s := 2828) (m := 2829) (d := 2830) (k := 90400)
    (by decide) (cert_code% 1346) (cert_code% 1347) (cert_code% 1348) (cert_code% 1349)

theorem r1351_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1351 (r1351_facts0 V) 1355
      (r1351_facts1 V) (r1351_cond V) :=
  carrySwizzle (base := 2250) (p := 2831) (s := 2832) (m := 2833) (d := 2834) (k := 94464)
    (by decide) (cert_code% 1351) (cert_code% 1352) (cert_code% 1353) (cert_code% 1354)

theorem r1356_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1356 (r1356_facts0 V) 1360
      (r1356_facts1 V) (r1356_cond V) :=
  carrySwizzle (base := 2250) (p := 2835) (s := 2836) (m := 2837) (d := 2838) (k := 94496)
    (by decide) (cert_code% 1356) (cert_code% 1357) (cert_code% 1358) (cert_code% 1359)

theorem r1361_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1361 (r1361_facts0 V) 1365
      (r1361_facts1 V) (r1361_cond V) :=
  carrySwizzle (base := 2250) (p := 2839) (s := 2840) (m := 2841) (d := 2842) (k := 90624)
    (by decide) (cert_code% 1361) (cert_code% 1362) (cert_code% 1363) (cert_code% 1364)

theorem r1366_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1366 (r1366_facts0 V) 1370
      (r1366_facts1 V) (r1366_cond V) :=
  carrySwizzle (base := 2250) (p := 2843) (s := 2844) (m := 2845) (d := 2846) (k := 90656)
    (by decide) (cert_code% 1366) (cert_code% 1367) (cert_code% 1368) (cert_code% 1369)

theorem r1371_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1371 (r1371_facts0 V) 1375
      (r1371_facts1 V) (r1371_cond V) :=
  carrySwizzle (base := 2250) (p := 2847) (s := 2848) (m := 2849) (d := 2850) (k := 94720)
    (by decide) (cert_code% 1371) (cert_code% 1372) (cert_code% 1373) (cert_code% 1374)

theorem r1376_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1376 (r1376_facts0 V) 1380
      (r1376_facts1 V) (r1376_cond V) :=
  carrySwizzle (base := 2250) (p := 2851) (s := 2852) (m := 2853) (d := 2854) (k := 94752)
    (by decide) (cert_code% 1376) (cert_code% 1377) (cert_code% 1378) (cert_code% 1379)

theorem r1381_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1381 (r1381_facts0 V) 1385
      (r1381_facts1 V) (r1381_cond V) :=
  carrySwizzle (base := 2250) (p := 2855) (s := 2856) (m := 2857) (d := 2858) (k := 90880)
    (by decide) (cert_code% 1381) (cert_code% 1382) (cert_code% 1383) (cert_code% 1384)

theorem r1386_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1386 (r1386_facts0 V) 1390
      (r1386_facts1 V) (r1386_cond V) :=
  carrySwizzle (base := 2250) (p := 2859) (s := 2860) (m := 2861) (d := 2862) (k := 90912)
    (by decide) (cert_code% 1386) (cert_code% 1387) (cert_code% 1388) (cert_code% 1389)

theorem r1391_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1391 (r1391_facts0 V) 1395
      (r1391_facts1 V) (r1391_cond V) :=
  carrySwizzle (base := 2250) (p := 2863) (s := 2864) (m := 2865) (d := 2866) (k := 94976)
    (by decide) (cert_code% 1391) (cert_code% 1392) (cert_code% 1393) (cert_code% 1394)

theorem r1396_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 1396 (r1396_facts0 V) 1400
      (r1396_facts1 V) (r1396_cond V) :=
  carrySwizzle (base := 2250) (p := 2867) (s := 2868) (m := 2869) (d := 2870) (k := 95008)
    (by decide) (cert_code% 1396) (cert_code% 1397) (cert_code% 1398) (cert_code% 1399)

theorem r3133_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3133 (r3133_facts0 V) 3137
      (r3133_facts1 V) (r3133_cond V) :=
  carrySwizzle (base := 2897) (p := 2902) (s := 2903) (m := 2904) (d := 2905) (k := 32800)
    (by decide)
    (PTX.V5.Cert.codeTable_at Paths6.path_store_18_to_store_19_ok (i := 0) rfl)
    (PTX.V5.Cert.codeTable_at Paths6.path_store_18_to_store_19_ok (i := 1) rfl)
    (PTX.V5.Cert.codeTable_at Paths6.path_store_18_to_store_19_ok (i := 2) rfl)
    (PTX.V5.Cert.codeTable_at Paths6.path_store_18_to_store_19_ok (i := 3) rfl)

theorem r3138_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3138 (r3138_facts0 V) 3142
      (r3138_facts1 V) (r3138_cond V) :=
  carrySwizzle (base := 2897) (p := 2906) (s := 2907) (m := 2908) (d := 2909) (k := 36864)
    (by decide) (cert_code% 3138) (cert_code% 3139) (cert_code% 3140) (cert_code% 3141)

theorem r3143_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3143 (r3143_facts0 V) 3147
      (r3143_facts1 V) (r3143_cond V) :=
  carrySwizzle (base := 2897) (p := 2910) (s := 2911) (m := 2912) (d := 2913) (k := 36896)
    (by decide) (cert_code% 3143) (cert_code% 3144) (cert_code% 3145) (cert_code% 3146)

theorem r3148_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3148 (r3148_facts0 V) 3152
      (r3148_facts1 V) (r3148_cond V) :=
  carrySwizzle (base := 2897) (p := 2914) (s := 2915) (m := 2916) (d := 2917) (k := 33024)
    (by decide) (cert_code% 3148) (cert_code% 3149) (cert_code% 3150) (cert_code% 3151)

theorem r3153_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3153 (r3153_facts0 V) 3157
      (r3153_facts1 V) (r3153_cond V) :=
  carrySwizzle (base := 2897) (p := 2918) (s := 2919) (m := 2920) (d := 2921) (k := 33056)
    (by decide) (cert_code% 3153) (cert_code% 3154) (cert_code% 3155) (cert_code% 3156)

theorem r3158_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3158 (r3158_facts0 V) 3162
      (r3158_facts1 V) (r3158_cond V) :=
  carrySwizzle (base := 2897) (p := 2922) (s := 2923) (m := 2924) (d := 2925) (k := 37120)
    (by decide) (cert_code% 3158) (cert_code% 3159) (cert_code% 3160) (cert_code% 3161)

theorem r3163_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3163 (r3163_facts0 V) 3167
      (r3163_facts1 V) (r3163_cond V) :=
  carrySwizzle (base := 2897) (p := 2926) (s := 2927) (m := 2928) (d := 2929) (k := 37152)
    (by decide) (cert_code% 3163) (cert_code% 3164) (cert_code% 3165) (cert_code% 3166)

theorem r3168_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3168 (r3168_facts0 V) 3172
      (r3168_facts1 V) (r3168_cond V) :=
  carrySwizzle (base := 2897) (p := 2930) (s := 2931) (m := 2932) (d := 2933) (k := 33280)
    (by decide) (cert_code% 3168) (cert_code% 3169) (cert_code% 3170) (cert_code% 3171)

theorem r3173_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3173 (r3173_facts0 V) 3177
      (r3173_facts1 V) (r3173_cond V) :=
  carrySwizzle (base := 2897) (p := 2934) (s := 2935) (m := 2936) (d := 2937) (k := 33312)
    (by decide) (cert_code% 3173) (cert_code% 3174) (cert_code% 3175) (cert_code% 3176)

theorem r3178_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3178 (r3178_facts0 V) 3182
      (r3178_facts1 V) (r3178_cond V) :=
  carrySwizzle (base := 2897) (p := 2938) (s := 2939) (m := 2940) (d := 2941) (k := 37376)
    (by decide) (cert_code% 3178) (cert_code% 3179) (cert_code% 3180) (cert_code% 3181)

theorem r3183_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3183 (r3183_facts0 V) 3187
      (r3183_facts1 V) (r3183_cond V) :=
  carrySwizzle (base := 2897) (p := 2942) (s := 2943) (m := 2944) (d := 2945) (k := 37408)
    (by decide) (cert_code% 3183) (cert_code% 3184) (cert_code% 3185) (cert_code% 3186)

theorem r3188_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3188 (r3188_facts0 V) 3192
      (r3188_facts1 V) (r3188_cond V) :=
  carrySwizzle (base := 2897) (p := 2946) (s := 2947) (m := 2948) (d := 2949) (k := 33536)
    (by decide) (cert_code% 3188) (cert_code% 3189) (cert_code% 3190) (cert_code% 3191)

theorem r3193_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3193 (r3193_facts0 V) 3197
      (r3193_facts1 V) (r3193_cond V) :=
  carrySwizzle (base := 2897) (p := 2950) (s := 2951) (m := 2952) (d := 2953) (k := 33568)
    (by decide) (cert_code% 3193) (cert_code% 3194) (cert_code% 3195) (cert_code% 3196)

theorem r3198_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3198 (r3198_facts0 V) 3202
      (r3198_facts1 V) (r3198_cond V) :=
  carrySwizzle (base := 2897) (p := 2954) (s := 2955) (m := 2956) (d := 2957) (k := 37632)
    (by decide) (cert_code% 3198) (cert_code% 3199) (cert_code% 3200) (cert_code% 3201)

theorem r3203_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3203 (r3203_facts0 V) 3207
      (r3203_facts1 V) (r3203_cond V) :=
  carrySwizzle (base := 2897) (p := 2958) (s := 2959) (m := 2960) (d := 2961) (k := 37664)
    (by decide) (cert_code% 3203) (cert_code% 3204) (cert_code% 3205) (cert_code% 3206)

theorem r3208_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3208 (r3208_facts0 V) 3212
      (r3208_facts1 V) (r3208_cond V) :=
  carrySwizzle (base := 2897) (p := 2962) (s := 2963) (m := 2964) (d := 2965) (k := 40960)
    (by decide) (cert_code% 3208) (cert_code% 3209) (cert_code% 3210) (cert_code% 3211)

theorem r3213_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3213 (r3213_facts0 V) 3217
      (r3213_facts1 V) (r3213_cond V) :=
  carrySwizzle (base := 2897) (p := 2966) (s := 2967) (m := 2968) (d := 2969) (k := 40992)
    (by decide) (cert_code% 3213) (cert_code% 3214) (cert_code% 3215) (cert_code% 3216)

theorem r3218_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3218 (r3218_facts0 V) 3222
      (r3218_facts1 V) (r3218_cond V) :=
  carrySwizzle (base := 2897) (p := 2970) (s := 2971) (m := 2972) (d := 2973) (k := 45056)
    (by decide) (cert_code% 3218) (cert_code% 3219) (cert_code% 3220) (cert_code% 3221)

theorem r3223_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3223 (r3223_facts0 V) 3227
      (r3223_facts1 V) (r3223_cond V) :=
  carrySwizzle (base := 2897) (p := 2974) (s := 2975) (m := 2976) (d := 2977) (k := 45088)
    (by decide) (cert_code% 3223) (cert_code% 3224) (cert_code% 3225) (cert_code% 3226)

theorem r3228_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3228 (r3228_facts0 V) 3232
      (r3228_facts1 V) (r3228_cond V) :=
  carrySwizzle (base := 2897) (p := 2978) (s := 2979) (m := 2980) (d := 2981) (k := 41216)
    (by decide) (cert_code% 3228) (cert_code% 3229) (cert_code% 3230) (cert_code% 3231)

theorem r3233_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3233 (r3233_facts0 V) 3237
      (r3233_facts1 V) (r3233_cond V) :=
  carrySwizzle (base := 2897) (p := 2982) (s := 2983) (m := 2984) (d := 2985) (k := 41248)
    (by decide) (cert_code% 3233) (cert_code% 3234) (cert_code% 3235) (cert_code% 3236)

theorem r3238_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3238 (r3238_facts0 V) 3242
      (r3238_facts1 V) (r3238_cond V) :=
  carrySwizzle (base := 2897) (p := 2986) (s := 2987) (m := 2988) (d := 2989) (k := 45312)
    (by decide) (cert_code% 3238) (cert_code% 3239) (cert_code% 3240) (cert_code% 3241)

theorem r3243_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3243 (r3243_facts0 V) 3247
      (r3243_facts1 V) (r3243_cond V) :=
  carrySwizzle (base := 2897) (p := 2990) (s := 2991) (m := 2992) (d := 2993) (k := 45344)
    (by decide) (cert_code% 3243) (cert_code% 3244) (cert_code% 3245) (cert_code% 3246)

theorem r3248_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3248 (r3248_facts0 V) 3252
      (r3248_facts1 V) (r3248_cond V) :=
  carrySwizzle (base := 2897) (p := 2994) (s := 2995) (m := 2996) (d := 2997) (k := 41472)
    (by decide) (cert_code% 3248) (cert_code% 3249) (cert_code% 3250) (cert_code% 3251)

theorem r3253_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3253 (r3253_facts0 V) 3257
      (r3253_facts1 V) (r3253_cond V) :=
  carrySwizzle (base := 2897) (p := 2998) (s := 2999) (m := 3000) (d := 3001) (k := 41504)
    (by decide) (cert_code% 3253) (cert_code% 3254) (cert_code% 3255) (cert_code% 3256)

theorem r3258_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3258 (r3258_facts0 V) 3262
      (r3258_facts1 V) (r3258_cond V) :=
  carrySwizzle (base := 2897) (p := 3002) (s := 3003) (m := 3004) (d := 3005) (k := 45568)
    (by decide) (cert_code% 3258) (cert_code% 3259) (cert_code% 3260) (cert_code% 3261)

theorem r3263_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3263 (r3263_facts0 V) 3267
      (r3263_facts1 V) (r3263_cond V) :=
  carrySwizzle (base := 2897) (p := 3006) (s := 3007) (m := 3008) (d := 3009) (k := 45600)
    (by decide) (cert_code% 3263) (cert_code% 3264) (cert_code% 3265) (cert_code% 3266)

theorem r3268_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3268 (r3268_facts0 V) 3272
      (r3268_facts1 V) (r3268_cond V) :=
  carrySwizzle (base := 2897) (p := 3010) (s := 3011) (m := 3012) (d := 3013) (k := 41728)
    (by decide) (cert_code% 3268) (cert_code% 3269) (cert_code% 3270) (cert_code% 3271)

theorem r3273_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3273 (r3273_facts0 V) 3277
      (r3273_facts1 V) (r3273_cond V) :=
  carrySwizzle (base := 2897) (p := 3014) (s := 3015) (m := 3016) (d := 3017) (k := 41760)
    (by decide) (cert_code% 3273) (cert_code% 3274) (cert_code% 3275) (cert_code% 3276)

theorem r3278_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3278 (r3278_facts0 V) 3282
      (r3278_facts1 V) (r3278_cond V) :=
  carrySwizzle (base := 2897) (p := 3018) (s := 3019) (m := 3020) (d := 3021) (k := 45824)
    (by decide) (cert_code% 3278) (cert_code% 3279) (cert_code% 3280) (cert_code% 3281)

theorem r3283_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3283 (r3283_facts0 V) 3287
      (r3283_facts1 V) (r3283_cond V) :=
  carrySwizzle (base := 2897) (p := 3022) (s := 3023) (m := 3024) (d := 3025) (k := 45856)
    (by decide) (cert_code% 3283) (cert_code% 3284) (cert_code% 3285) (cert_code% 3286)

theorem r3288_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3288 (r3288_facts0 V) 3292
      (r3288_facts1 V) (r3288_cond V) :=
  carrySwizzle (base := 2897) (p := 3026) (s := 3027) (m := 3028) (d := 3029) (k := 49152)
    (by decide) (cert_code% 3288) (cert_code% 3289) (cert_code% 3290) (cert_code% 3291)

theorem r3293_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3293 (r3293_facts0 V) 3297
      (r3293_facts1 V) (r3293_cond V) :=
  carrySwizzle (base := 2897) (p := 3030) (s := 3031) (m := 3032) (d := 3033) (k := 49184)
    (by decide) (cert_code% 3293) (cert_code% 3294) (cert_code% 3295) (cert_code% 3296)

theorem r3298_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3298 (r3298_facts0 V) 3302
      (r3298_facts1 V) (r3298_cond V) :=
  carrySwizzle (base := 2897) (p := 3034) (s := 3035) (m := 3036) (d := 3037) (k := 53248)
    (by decide) (cert_code% 3298) (cert_code% 3299) (cert_code% 3300) (cert_code% 3301)

theorem r3303_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3303 (r3303_facts0 V) 3307
      (r3303_facts1 V) (r3303_cond V) :=
  carrySwizzle (base := 2897) (p := 3038) (s := 3039) (m := 3040) (d := 3041) (k := 53280)
    (by decide) (cert_code% 3303) (cert_code% 3304) (cert_code% 3305) (cert_code% 3306)

theorem r3308_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3308 (r3308_facts0 V) 3312
      (r3308_facts1 V) (r3308_cond V) :=
  carrySwizzle (base := 2897) (p := 3042) (s := 3043) (m := 3044) (d := 3045) (k := 49408)
    (by decide) (cert_code% 3308) (cert_code% 3309) (cert_code% 3310) (cert_code% 3311)

theorem r3313_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3313 (r3313_facts0 V) 3317
      (r3313_facts1 V) (r3313_cond V) :=
  carrySwizzle (base := 2897) (p := 3046) (s := 3047) (m := 3048) (d := 3049) (k := 49440)
    (by decide) (cert_code% 3313) (cert_code% 3314) (cert_code% 3315) (cert_code% 3316)

theorem r3318_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3318 (r3318_facts0 V) 3322
      (r3318_facts1 V) (r3318_cond V) :=
  carrySwizzle (base := 2897) (p := 3050) (s := 3051) (m := 3052) (d := 3053) (k := 53504)
    (by decide) (cert_code% 3318) (cert_code% 3319) (cert_code% 3320) (cert_code% 3321)

theorem r3323_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3323 (r3323_facts0 V) 3327
      (r3323_facts1 V) (r3323_cond V) :=
  carrySwizzle (base := 2897) (p := 3054) (s := 3055) (m := 3056) (d := 3057) (k := 53536)
    (by decide) (cert_code% 3323) (cert_code% 3324) (cert_code% 3325) (cert_code% 3326)

theorem r3328_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3328 (r3328_facts0 V) 3332
      (r3328_facts1 V) (r3328_cond V) :=
  carrySwizzle (base := 2897) (p := 3058) (s := 3059) (m := 3060) (d := 3061) (k := 49664)
    (by decide) (cert_code% 3328) (cert_code% 3329) (cert_code% 3330) (cert_code% 3331)

theorem r3333_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3333 (r3333_facts0 V) 3337
      (r3333_facts1 V) (r3333_cond V) :=
  carrySwizzle (base := 2897) (p := 3062) (s := 3063) (m := 3064) (d := 3065) (k := 49696)
    (by decide) (cert_code% 3333) (cert_code% 3334) (cert_code% 3335) (cert_code% 3336)

theorem r3338_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3338 (r3338_facts0 V) 3342
      (r3338_facts1 V) (r3338_cond V) :=
  carrySwizzle (base := 2897) (p := 3066) (s := 3067) (m := 3068) (d := 3069) (k := 53760)
    (by decide) (cert_code% 3338) (cert_code% 3339) (cert_code% 3340) (cert_code% 3341)

theorem r3343_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3343 (r3343_facts0 V) 3347
      (r3343_facts1 V) (r3343_cond V) :=
  carrySwizzle (base := 2897) (p := 3070) (s := 3071) (m := 3072) (d := 3073) (k := 53792)
    (by decide) (cert_code% 3343) (cert_code% 3344) (cert_code% 3345) (cert_code% 3346)

theorem r3348_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3348 (r3348_facts0 V) 3352
      (r3348_facts1 V) (r3348_cond V) :=
  carrySwizzle (base := 2897) (p := 3074) (s := 3075) (m := 3076) (d := 3077) (k := 49920)
    (by decide) (cert_code% 3348) (cert_code% 3349) (cert_code% 3350) (cert_code% 3351)

theorem r3353_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3353 (r3353_facts0 V) 3357
      (r3353_facts1 V) (r3353_cond V) :=
  carrySwizzle (base := 2897) (p := 3078) (s := 3079) (m := 3080) (d := 3081) (k := 49952)
    (by decide) (cert_code% 3353) (cert_code% 3354) (cert_code% 3355) (cert_code% 3356)

theorem r3358_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3358 (r3358_facts0 V) 3362
      (r3358_facts1 V) (r3358_cond V) :=
  carrySwizzle (base := 2897) (p := 3082) (s := 3083) (m := 3084) (d := 3085) (k := 54016)
    (by decide) (cert_code% 3358) (cert_code% 3359) (cert_code% 3360) (cert_code% 3361)

theorem r3363_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3363 (r3363_facts0 V) 3367
      (r3363_facts1 V) (r3363_cond V) :=
  carrySwizzle (base := 2897) (p := 3086) (s := 3087) (m := 3088) (d := 3089) (k := 54048)
    (by decide) (cert_code% 3363) (cert_code% 3364) (cert_code% 3365) (cert_code% 3366)

theorem r3368_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3368 (r3368_facts0 V) 3372
      (r3368_facts1 V) (r3368_cond V) :=
  carrySwizzle (base := 2897) (p := 3090) (s := 3091) (m := 3092) (d := 3093) (k := 57344)
    (by decide) (cert_code% 3368) (cert_code% 3369) (cert_code% 3370) (cert_code% 3371)

theorem r3373_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3373 (r3373_facts0 V) 3377
      (r3373_facts1 V) (r3373_cond V) :=
  carrySwizzle (base := 2897) (p := 3094) (s := 3095) (m := 3096) (d := 3097) (k := 57376)
    (by decide) (cert_code% 3373) (cert_code% 3374) (cert_code% 3375) (cert_code% 3376)

theorem r3378_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3378 (r3378_facts0 V) 3382
      (r3378_facts1 V) (r3378_cond V) :=
  carrySwizzle (base := 2897) (p := 3098) (s := 3099) (m := 3100) (d := 3101) (k := 61440)
    (by decide) (cert_code% 3378) (cert_code% 3379) (cert_code% 3380) (cert_code% 3381)

theorem r3383_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3383 (r3383_facts0 V) 3387
      (r3383_facts1 V) (r3383_cond V) :=
  carrySwizzle (base := 2897) (p := 3102) (s := 3103) (m := 3104) (d := 3105) (k := 61472)
    (by decide) (cert_code% 3383) (cert_code% 3384) (cert_code% 3385) (cert_code% 3386)

theorem r3388_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3388 (r3388_facts0 V) 3392
      (r3388_facts1 V) (r3388_cond V) :=
  carrySwizzle (base := 2897) (p := 3106) (s := 3107) (m := 3108) (d := 3109) (k := 57600)
    (by decide) (cert_code% 3388) (cert_code% 3389) (cert_code% 3390) (cert_code% 3391)

theorem r3393_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3393 (r3393_facts0 V) 3397
      (r3393_facts1 V) (r3393_cond V) :=
  carrySwizzle (base := 2897) (p := 3110) (s := 3111) (m := 3112) (d := 3113) (k := 57632)
    (by decide) (cert_code% 3393) (cert_code% 3394) (cert_code% 3395) (cert_code% 3396)

theorem r3398_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3398 (r3398_facts0 V) 3402
      (r3398_facts1 V) (r3398_cond V) :=
  carrySwizzle (base := 2897) (p := 3114) (s := 3115) (m := 3116) (d := 3117) (k := 61696)
    (by decide) (cert_code% 3398) (cert_code% 3399) (cert_code% 3400) (cert_code% 3401)

theorem r3403_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3403 (r3403_facts0 V) 3407
      (r3403_facts1 V) (r3403_cond V) :=
  carrySwizzle (base := 2897) (p := 3118) (s := 3119) (m := 3120) (d := 3121) (k := 61728)
    (by decide) (cert_code% 3403) (cert_code% 3404) (cert_code% 3405) (cert_code% 3406)

theorem r3408_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3408 (r3408_facts0 V) 3412
      (r3408_facts1 V) (r3408_cond V) :=
  carrySwizzle (base := 2897) (p := 3122) (s := 3123) (m := 3124) (d := 3125) (k := 57856)
    (by decide) (cert_code% 3408) (cert_code% 3409) (cert_code% 3410) (cert_code% 3411)

theorem r3413_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3413 (r3413_facts0 V) 3417
      (r3413_facts1 V) (r3413_cond V) :=
  carrySwizzle (base := 2897) (p := 3126) (s := 3127) (m := 3128) (d := 3129) (k := 57888)
    (by decide) (cert_code% 3413) (cert_code% 3414) (cert_code% 3415) (cert_code% 3416)

theorem r3418_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3418 (r3418_facts0 V) 3422
      (r3418_facts1 V) (r3418_cond V) :=
  carrySwizzle (base := 2897) (p := 3130) (s := 3131) (m := 3132) (d := 3133) (k := 61952)
    (by decide) (cert_code% 3418) (cert_code% 3419) (cert_code% 3420) (cert_code% 3421)

theorem r3423_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3423 (r3423_facts0 V) 3427
      (r3423_facts1 V) (r3423_cond V) :=
  carrySwizzle (base := 2897) (p := 3134) (s := 3135) (m := 3136) (d := 3137) (k := 61984)
    (by decide) (cert_code% 3423) (cert_code% 3424) (cert_code% 3425) (cert_code% 3426)

theorem r3428_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3428 (r3428_facts0 V) 3432
      (r3428_facts1 V) (r3428_cond V) :=
  carrySwizzle (base := 2897) (p := 3138) (s := 3139) (m := 3140) (d := 3141) (k := 58112)
    (by decide) (cert_code% 3428) (cert_code% 3429) (cert_code% 3430) (cert_code% 3431)

theorem r3433_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3433 (r3433_facts0 V) 3437
      (r3433_facts1 V) (r3433_cond V) :=
  carrySwizzle (base := 2897) (p := 3142) (s := 3143) (m := 3144) (d := 3145) (k := 58144)
    (by decide) (cert_code% 3433) (cert_code% 3434) (cert_code% 3435) (cert_code% 3436)

theorem r3438_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3438 (r3438_facts0 V) 3442
      (r3438_facts1 V) (r3438_cond V) :=
  carrySwizzle (base := 2897) (p := 3146) (s := 3147) (m := 3148) (d := 3149) (k := 62208)
    (by decide) (cert_code% 3438) (cert_code% 3439) (cert_code% 3440) (cert_code% 3441)

theorem r3443_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3443 (r3443_facts0 V) 3447
      (r3443_facts1 V) (r3443_cond V) :=
  carrySwizzle (base := 2897) (p := 3150) (s := 3151) (m := 3152) (d := 3153) (k := 62240)
    (by decide) (cert_code% 3443) (cert_code% 3444) (cert_code% 3445) (cert_code% 3446)

theorem r3448_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3448 (r3448_facts0 V) 3452
      (r3448_facts1 V) (r3448_cond V) :=
  carrySwizzle (base := 2897) (p := 3154) (s := 3155) (m := 3156) (d := 3157) (k := 65536)
    (by decide) (cert_code% 3448) (cert_code% 3449) (cert_code% 3450) (cert_code% 3451)

theorem r3453_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 4 3453 (r3453_facts0 V) 3457
      (r3453_facts1 V) (r3453_cond V) :=
  carrySwizzle (base := 2897) (p := 3158) (s := 3159) (m := 3160) (d := 3161) (k := 65568)
    (by decide) (cert_code% 3453) (cert_code% 3454) (cert_code% 3455) (cert_code% 3456)

end

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread.Run
