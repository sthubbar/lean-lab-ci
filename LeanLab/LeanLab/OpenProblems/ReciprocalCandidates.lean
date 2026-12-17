import LeanLab.OpenProblems.ReciprocalCertificate

/-!
# Kernel certificate for the reciprocal search in Erdős Problem 273

AI wrote this Lean code. Erdős Problem 273 and binary Goldbach are open.

The factor search is split by prime exponents so each kernel check uses a bounded amount of memory.
Internal nodes join the verified subtrees through the same bound used by the search.
The source is the public search update of 28 September 2026.
https://github.com/veljjanoski/erdos273
-/

namespace LeanLab.OpenProblems.Feed1122DecompJ1235Split

open LeanLab.OpenProblems.ReciprocalCertificate

set_option maxRecDepth 20000 in
/-- The 828 numbers `L < 8000000` with `∑ 1/d ≥ 1` over divisors `d` of `L` with `d + 1` prime and
`4 ≤ d`, found by a sieve run of this session. Source: the reciprocal test of forum thread 273 as quoted in
the novelty report OpenProblems-deepseek-20261103T1237Z section 1.4; the list itself is lab computed. -/
def candidates : List ℕ := [55440,65520,100800,110880,131040,151200,166320,181440,196560,201600,205920,221760,226800,231840,241920,257040,262080,277200,302400,308880,327600,332640,342720,347760,360360,362880,378000,388080,393120,403200,411840,415800,423360,428400,438480,443520,453600,458640,463680,483840,498960,504000,514080,514800,524160,529200,544320,554400,574560,579600,584640,589680,604800,609840,617760,635040,637560,655200,665280,680400,685440,695520,705600,720720,725760,730800,756000,771120,776160,786240,806400,811440,823680,831600,846720,851760,856800,861840,876960,887040,907200,917280,926640,927360,942480,957600,960960,967680,982800,997920,1008000,1028160,1029600,1043280,1048320,1053360,1058400,1081080,1088640,1092960,1108800,1113840,1118880,1134000,1149120,1159200,1164240,1169280,1179360,1199520,1201200,1209600,1219680,1235520,1239840,1244880,1247400,1270080,1275120,1285200,1310400,1315440,1330560,1360800,1370880,1375920,1386000,1391040,1411200,1413720,1425600,1436400,1441440,1451520,1461600,1496880,1506960,1512000,1532160,1542240,1544400,1552320,1562400,1572480,1580040,1587600,1602720,1607760,1612800,1615680,1622880,1627920,1632960,1638000,1639440,1647360,1663200,1678320,1693440,1703520,1713600,1718640,1723680,1738800,1746360,1750320,1753920,1764000,1769040,1774080,1799280,1801800,1814400,1821600,1829520,1834560,1853280,1854720,1859760,1864800,1874880,1884960,1890000,1900080,1900800,1905120,1912680,1915200,1921920,1935360,1940400,1956240,1965600,1970640,1995840,2010960,2016000,2019600,2031120,2041200,2046240,2051280,2056320,2059200,2066400,2079000,2086560,2096640,2106720,2116800,2138400,2142000,2162160,2167200,2177280,2185920,2192400,2202480,2217600,2227680,2237760,2265120,2268000,2273040,2293200,2298240,2313360,2318400,2328480,2338560,2343600,2356200,2358720,2368080,2368800,2376000,2383920,2394000,2399040,2402400,2411640,2419200,2423520,2424240,2434320,2439360,2449440,2469600,2471040,2479680,2484720,2489760,2494800,2520000,2522520,2540160,2550240,2555280,2570400,2574000,2585520,2600640,2605680,2620800,2630880,2633400,2646000,2661120,2671200,2676960,2681280,2686320,2692800,2702700,2716560,2721600,2732400,2741760,2751840,2756160,2772000,2779920,2782080,2797200,2812320,2817360,2822400,2827440,2842560,2851200,2872800,2882880,2898000,2903040,2910600,2913120,2914560,2923200,2938320,2948400,2963520,2985840,2993760,2998800,3013920,3024000,3049200,3064320,3069360,3079440,3084480,3088800,3096720,3099600,3104640,3124800,3129840,3144960,3160080,3170160,3175200,3187800,3205440,3210480,3215520,3225600,3231360,3243240,3245760,3250800,3255840,3265920,3270960,3276000,3278880,3294720,3298680,3306240,3326400,3341520,3351600,3356640,3361680,3363360,3381840,3386880,3397680,3402000,3407040,3409560,3427200,3437280,3445200,3447360,3472560,3477600,3492720,3500640,3507840,3512880,3528000,3538080,3548160,3553200,3564000,3568320,3593520,3598560,3603600,3628800,3643200,3654000,3659040,3669120,3684240,3689280,3704400,3706560,3709440,3714480,3719520,3729600,3734640,3742200,3749760,3769920,3780000,3800160,3801600,3809520,3810240,3825360,3830400,3843840,3855600,3865680,3870720,3880800,3900960,3912480,3916080,3931200,3936240,3941280,3946320,3963960,3991680,3996720,4006800,4015440,4019400,4021920,4032000,4039200,4047120,4052160,4057200,4062240,4082400,4084080,4092480,4102560,4112640,4118400,4127760,4132800,4134240,4144140,4158000,4173120,4183200,4193280,4213440,4221360,4233600,4241160,4250400,4258800,4263840,4268880,4276800,4284000,4289040,4294080,4309200,4324320,4334400,4339440,4354560,4369680,4371840,4379760,4384800,4389840,4404960,4415040,4427280,4435200,4445280,4455360,4460400,4462920,4475520,4490640,4514400,4520880,4530240,4536000,4541040,4546080,4554000,4564560,4573800,4586400,4593600,4596480,4601520,4611600,4626720,4633200,4636800,4651920,4656960,4662000,4677120,4684680,4687200,4712400,4717440,4736160,4737600,4740120,4752000,4752720,4762800,4767840,4777920,4782960,4788000,4798080,4804800,4808160,4823280,4838400,4847040,4848480,4851000,4868640,4878720,4883760,4898880,4914000,4918320,4934160,4939200,4942080,4959360,4969440,4979520,4984560,4989600,5019840,5034960,5040000,5045040,5065200,5080320,5100480,5110560,5115600,5128200,5140800,5148000,5155920,5166000,5171040,5176080,5183640,5201280,5211360,5216400,5221440,5239080,5241600,5250960,5261760,5266800,5282640,5285280,5292000,5307120,5312160,5322240,5332320,5342400,5352480,5353920,5362560,5367600,5372640,5377680,5382720,5385600,5397840,5405400,5417280,5433120,5438160,5443200,5448240,5456880,5464800,5483520,5488560,5503680,5512320,5518800,5525520,5533920,5544000,5554080,5559840,5564160,5569200,5579280,5594400,5599440,5624640,5627160,5634720,5644800,5654880,5662800,5670000,5680080,5682600,5685120,5700240,5702400,5710320,5715360,5738040,5745600,5765760,5785920,5796000,5806080,5821200,5826240,5829120,5831280,5846400,5866560,5868720,5876640,5896800,5911920,5927040,5932080,5947200,5962320,5971680,5972400,5987520,5997600,6006000,6019200,6027840,6032880,6042960,6048000,6058800,6078240,6093360,6098400,6108480,6123600,6126120,6128640,6138720,6143760,6148800,6153840,6158880,6168960,6177600,6193440,6199200,6209280,6224400,6229440,6237000,6246240,6249600,6259680,6264720,6274800,6283200,6289920,6320160,6340320,6350400,6355440,6375600,6383520,6410880,6415200,6420960,6426000,6431040,6441120,6451200,6462720,6471360,6486480,6491520,6501600,6511680,6526800,6531840,6541920,6552000,6557760,6562080,6577200,6589440,6597360,6607440,6612480,6617520,6622560,6652800,6683040,6692400,6703200,6708240,6713280,6723360,6726720,6728400,6732000,6748560,6753600,6763680,6771600,6773760,6781320,6795360,6804000,6814080,6819120,6834240,6846840,6854400,6874560,6879600,6890400,6894720,6922080,6930000,6940080,6945120,6955200,6966960,6985440,7001280,7010640,7013160,7015680,7025760,7030800,7040880,7056000,7068600,7071120,7076160,7096320,7104240,7106400,7128000,7136640,7141680,7151760,7156800,7166880,7182000,7187040,7197120,7207200,7223040,7232400,7234920,7257600,7262640,7270560,7272720,7282800,7286400,7302960,7308000,7318080,7333200,7338240,7348320,7358400,7368480,7373520,7378560,7403760,7408800,7413120,7418880,7428960,7439040,7454160,7459200,7469280,7484400,7499520,7529760,7534800,7539840,7560000,7567560,7585200,7595280,7600320,7603200,7619040,7620480,7635600,7650720,7660800,7665840,7674480,7687680,7706160,7711200,7722000,7731360,7733880,7741440,7756560,7761600,7766640,7786800,7796880,7801920,7809120,7812000,7817040,7824960,7832160,7840800,7852320,7862400,7872480,7882560,7892640,7900200,7922880,7927920,7938000,7963200,7968240,7983360,7993440,7998480]

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem factorTree_1_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1 [1] = true := by
  decide +kernel

private theorem factorTree_3_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 3 [1, 3] = true := by
  decide +kernel

private theorem factorTree_9_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 9 [1, 3, 9] = true := by
  decide +kernel

private theorem factorTree_27_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 27 [1, 3, 9, 27] = true := by
  decide +kernel

private theorem factorTree_81_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 81 [1, 3, 9, 27, 81] = true := by
  decide +kernel

private theorem factorTree_243_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 243 [1, 3, 9, 27, 81, 243] = true := by
  decide +kernel

private theorem factorTree_729_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 729 [1, 3, 9, 27, 81, 243, 729] = true := by
  decide +kernel

private theorem factorTree_2187_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 2187 [1, 3, 9, 27, 81, 243, 729, 2187] = true := by
  decide +kernel

private theorem factorTree_6561_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 6561 [1, 3, 9, 27, 81, 243, 729, 2187, 6561] = true := by
  decide +kernel

private theorem factorTree_19683_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 19683 [1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683] = true := by
  decide +kernel

private theorem factorTree_59049_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 59049 [1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049] = true := by
  decide +kernel

private theorem factorTree_177147_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 177147 [1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147] = true := by
  decide +kernel

private theorem factorTree_531441_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 531441 [1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441] = true := by
  decide +kernel

private theorem factorTree_1594323_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1594323 [1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441, 1594323] = true := by
  decide +kernel

private theorem factorTree_1_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 1 [1] = true := by
  refine checkFactorTree_of_children (p := 3) (ps := smallPrimes.drop 2) ?_
  intro e he
  have he' : e < 14 := he
  clear he
  interval_cases e
  · exact factorTree_1_5
  · exact factorTree_3_5
  · exact factorTree_9_5
  · exact factorTree_27_5
  · exact factorTree_81_5
  · exact factorTree_243_5
  · exact factorTree_729_5
  · exact factorTree_2187_5
  · exact factorTree_6561_5
  · exact factorTree_19683_5
  · exact factorTree_59049_5
  · exact factorTree_177147_5
  · exact factorTree_531441_5
  · exact factorTree_1594323_5

private theorem factorTree_2_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 2 [1, 2] = true := by
  decide +kernel

private theorem factorTree_6_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 6 [1, 2, 3, 6] = true := by
  decide +kernel

private theorem factorTree_30_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 30 [1, 2, 3, 6, 5, 10, 15, 30] = true := by
  decide +kernel

private theorem factorTree_150_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 150 [1, 2, 3, 6, 5, 10, 15, 30, 25, 50, 75, 150] = true := by
  decide +kernel

private theorem factorTree_750_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 750 [1, 2, 3, 6, 5, 10, 15, 30, 25, 50, 75, 150, 125, 250, 375, 750] = true := by
  decide +kernel

private theorem factorTree_3750_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 3750 [1, 2, 3, 6, 5, 10, 15, 30, 25, 50, 75, 150, 125, 250, 375, 750, 625, 1250, 1875, 3750] = true := by
  decide +kernel

private theorem factorTree_18750_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 18750 [1, 2, 3, 6, 5, 10, 15, 30, 25, 50, 75, 150, 125, 250, 375, 750, 625, 1250, 1875, 3750, 3125, 6250, 9375, 18750] = true := by
  decide +kernel

private theorem factorTree_93750_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 93750 [1, 2, 3, 6, 5, 10, 15, 30, 25, 50, 75, 150, 125, 250, 375, 750, 625, 1250, 1875, 3750, 3125, 6250, 9375, 18750, 15625, 31250, 46875, 93750] = true := by
  decide +kernel

private theorem factorTree_468750_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 468750 [1, 2, 3, 6, 5, 10, 15, 30, 25, 50, 75, 150, 125, 250, 375, 750, 625, 1250, 1875, 3750, 3125, 6250, 9375, 18750, 15625, 31250, 46875, 93750, 78125, 156250, 234375, 468750] = true := by
  decide +kernel

private theorem factorTree_2343750_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 2343750 [1, 2, 3, 6, 5, 10, 15, 30, 25, 50, 75, 150, 125, 250, 375, 750, 625, 1250, 1875, 3750, 3125, 6250, 9375, 18750, 15625, 31250, 46875, 93750, 78125, 156250, 234375, 468750, 390625, 781250, 1171875, 2343750] = true := by
  decide +kernel

private theorem factorTree_6_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 6 [1, 2, 3, 6] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 9 := he
  clear he
  interval_cases e
  · exact factorTree_6_7
  · exact factorTree_30_7
  · exact factorTree_150_7
  · exact factorTree_750_7
  · exact factorTree_3750_7
  · exact factorTree_18750_7
  · exact factorTree_93750_7
  · exact factorTree_468750_7
  · exact factorTree_2343750_7

private theorem factorTree_18_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 18 [1, 2, 3, 6, 9, 18] = true := by
  decide +kernel

private theorem factorTree_90_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 90 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90] = true := by
  decide +kernel

private theorem factorTree_450_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 450 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 25, 50, 75, 150, 225, 450] = true := by
  decide +kernel

private theorem factorTree_2250_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 2250 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 25, 50, 75, 150, 225, 450, 125, 250, 375, 750, 1125, 2250] = true := by
  decide +kernel

private theorem factorTree_11250_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 11250 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 25, 50, 75, 150, 225, 450, 125, 250, 375, 750, 1125, 2250, 625, 1250, 1875, 3750, 5625, 11250] = true := by
  decide +kernel

private theorem factorTree_56250_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 56250 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 25, 50, 75, 150, 225, 450, 125, 250, 375, 750, 1125, 2250, 625, 1250, 1875, 3750, 5625, 11250, 3125, 6250, 9375, 18750, 28125, 56250] = true := by
  decide +kernel

private theorem factorTree_281250_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 281250 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 25, 50, 75, 150, 225, 450, 125, 250, 375, 750, 1125, 2250, 625, 1250, 1875, 3750, 5625, 11250, 3125, 6250, 9375, 18750, 28125, 56250, 15625, 31250, 46875, 93750, 140625, 281250] = true := by
  decide +kernel

private theorem factorTree_1406250_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1406250 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 25, 50, 75, 150, 225, 450, 125, 250, 375, 750, 1125, 2250, 625, 1250, 1875, 3750, 5625, 11250, 3125, 6250, 9375, 18750, 28125, 56250, 15625, 31250, 46875, 93750, 140625, 281250, 78125, 156250, 234375, 468750, 703125, 1406250] = true := by
  decide +kernel

private theorem factorTree_18_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 18 [1, 2, 3, 6, 9, 18] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 8 := he
  clear he
  interval_cases e
  · exact factorTree_18_7
  · exact factorTree_90_7
  · exact factorTree_450_7
  · exact factorTree_2250_7
  · exact factorTree_11250_7
  · exact factorTree_56250_7
  · exact factorTree_281250_7
  · exact factorTree_1406250_7

private theorem factorTree_54_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 54 [1, 2, 3, 6, 9, 18, 27, 54] = true := by
  decide +kernel

private theorem factorTree_270_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 270 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270] = true := by
  decide +kernel

private theorem factorTree_1350_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1350 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 25, 50, 75, 150, 225, 450, 675, 1350] = true := by
  decide +kernel

private theorem factorTree_6750_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 6750 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 25, 50, 75, 150, 225, 450, 675, 1350, 125, 250, 375, 750, 1125, 2250, 3375, 6750] = true := by
  decide +kernel

private theorem factorTree_33750_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 33750 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 25, 50, 75, 150, 225, 450, 675, 1350, 125, 250, 375, 750, 1125, 2250, 3375, 6750, 625, 1250, 1875, 3750, 5625, 11250, 16875, 33750] = true := by
  decide +kernel

private theorem factorTree_168750_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 168750 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 25, 50, 75, 150, 225, 450, 675, 1350, 125, 250, 375, 750, 1125, 2250, 3375, 6750, 625, 1250, 1875, 3750, 5625, 11250, 16875, 33750, 3125, 6250, 9375, 18750, 28125, 56250, 84375, 168750] = true := by
  decide +kernel

private theorem factorTree_843750_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 843750 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 25, 50, 75, 150, 225, 450, 675, 1350, 125, 250, 375, 750, 1125, 2250, 3375, 6750, 625, 1250, 1875, 3750, 5625, 11250, 16875, 33750, 3125, 6250, 9375, 18750, 28125, 56250, 84375, 168750, 15625, 31250, 46875, 93750, 140625, 281250, 421875, 843750] = true := by
  decide +kernel

private theorem factorTree_54_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 54 [1, 2, 3, 6, 9, 18, 27, 54] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 7 := he
  clear he
  interval_cases e
  · exact factorTree_54_7
  · exact factorTree_270_7
  · exact factorTree_1350_7
  · exact factorTree_6750_7
  · exact factorTree_33750_7
  · exact factorTree_168750_7
  · exact factorTree_843750_7

private theorem factorTree_162_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 162 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162] = true := by
  decide +kernel

private theorem factorTree_486_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 486 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486] = true := by
  decide +kernel

private theorem factorTree_1458_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1458 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458] = true := by
  decide +kernel

private theorem factorTree_4374_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 4374 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374] = true := by
  decide +kernel

private theorem factorTree_13122_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 13122 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374, 6561, 13122] = true := by
  decide +kernel

private theorem factorTree_39366_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 39366 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374, 6561, 13122, 19683, 39366] = true := by
  decide +kernel

private theorem factorTree_118098_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 118098 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374, 6561, 13122, 19683, 39366, 59049, 118098] = true := by
  decide +kernel

private theorem factorTree_354294_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 354294 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374, 6561, 13122, 19683, 39366, 59049, 118098, 177147, 354294] = true := by
  decide +kernel

private theorem factorTree_1062882_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1062882 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374, 6561, 13122, 19683, 39366, 59049, 118098, 177147, 354294, 531441, 1062882] = true := by
  decide +kernel

private theorem factorTree_3188646_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 3188646 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374, 6561, 13122, 19683, 39366, 59049, 118098, 177147, 354294, 531441, 1062882, 1594323, 3188646] = true := by
  decide +kernel

private theorem factorTree_2_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 2 [1, 2] = true := by
  refine checkFactorTree_of_children (p := 3) (ps := smallPrimes.drop 2) ?_
  intro e he
  have he' : e < 14 := he
  clear he
  interval_cases e
  · exact factorTree_2_5
  · exact factorTree_6_5
  · exact factorTree_18_5
  · exact factorTree_54_5
  · exact factorTree_162_5
  · exact factorTree_486_5
  · exact factorTree_1458_5
  · exact factorTree_4374_5
  · exact factorTree_13122_5
  · exact factorTree_39366_5
  · exact factorTree_118098_5
  · exact factorTree_354294_5
  · exact factorTree_1062882_5
  · exact factorTree_3188646_5

private theorem factorTree_4_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 4 [1, 2, 4] = true := by
  decide +kernel

private theorem factorTree_12_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 12 [1, 2, 4, 3, 6, 12] = true := by
  decide +kernel

private theorem factorTree_60_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 60 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60] = true := by
  decide +kernel

private theorem factorTree_300_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 300 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 25, 50, 100, 75, 150, 300] = true := by
  decide +kernel

private theorem factorTree_1500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1500 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 25, 50, 100, 75, 150, 300, 125, 250, 500, 375, 750, 1500] = true := by
  decide +kernel

private theorem factorTree_7500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 7500 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 25, 50, 100, 75, 150, 300, 125, 250, 500, 375, 750, 1500, 625, 1250, 2500, 1875, 3750, 7500] = true := by
  decide +kernel

private theorem factorTree_37500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 37500 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 25, 50, 100, 75, 150, 300, 125, 250, 500, 375, 750, 1500, 625, 1250, 2500, 1875, 3750, 7500, 3125, 6250, 12500, 9375, 18750, 37500] = true := by
  decide +kernel

private theorem factorTree_187500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 187500 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 25, 50, 100, 75, 150, 300, 125, 250, 500, 375, 750, 1500, 625, 1250, 2500, 1875, 3750, 7500, 3125, 6250, 12500, 9375, 18750, 37500, 15625, 31250, 62500, 46875, 93750, 187500] = true := by
  decide +kernel

private theorem factorTree_937500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 937500 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 25, 50, 100, 75, 150, 300, 125, 250, 500, 375, 750, 1500, 625, 1250, 2500, 1875, 3750, 7500, 3125, 6250, 12500, 9375, 18750, 37500, 15625, 31250, 62500, 46875, 93750, 187500, 78125, 156250, 312500, 234375, 468750, 937500] = true := by
  decide +kernel

private theorem factorTree_12_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 12 [1, 2, 4, 3, 6, 12] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 8 := he
  clear he
  interval_cases e
  · exact factorTree_12_7
  · exact factorTree_60_7
  · exact factorTree_300_7
  · exact factorTree_1500_7
  · exact factorTree_7500_7
  · exact factorTree_37500_7
  · exact factorTree_187500_7
  · exact factorTree_937500_7

private theorem factorTree_36_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 36 [1, 2, 4, 3, 6, 12, 9, 18, 36] = true := by
  decide +kernel

private theorem factorTree_180_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 180 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180] = true := by
  decide +kernel

private theorem factorTree_1260_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 1260 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260] = true := by
  decide +kernel

private theorem factorTree_8820_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 8820 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820] = true := by
  decide +kernel

private theorem factorTree_61740_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 61740 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740] = true := by
  decide +kernel

private theorem factorTree_432180_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 432180 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 2401, 4802, 9604, 7203, 14406, 28812, 21609, 43218, 86436, 12005, 24010, 48020, 36015, 72030, 144060, 108045, 216090, 432180] = true := by
  decide +kernel

private theorem factorTree_3025260_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 3025260 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 2401, 4802, 9604, 7203, 14406, 28812, 21609, 43218, 86436, 12005, 24010, 48020, 36015, 72030, 144060, 108045, 216090, 432180, 16807, 33614, 67228, 50421, 100842, 201684, 151263, 302526, 605052, 84035, 168070, 336140, 252105, 504210, 1008420, 756315, 1512630, 3025260] = true := by
  decide +kernel

private theorem factorTree_180_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 180 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180] = true := by
  refine checkFactorTree_of_children (p := 7) (ps := smallPrimes.drop 4) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact factorTree_180_11
  · exact factorTree_1260_11
  · exact factorTree_8820_11
  · exact factorTree_61740_11
  · exact factorTree_432180_11
  · exact factorTree_3025260_11

private theorem factorTree_900_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 900 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900] = true := by
  decide +kernel

private theorem factorTree_4500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 4500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500] = true := by
  decide +kernel

private theorem factorTree_22500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 22500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500] = true := by
  decide +kernel

private theorem factorTree_112500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 112500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 3125, 6250, 12500, 9375, 18750, 37500, 28125, 56250, 112500] = true := by
  decide +kernel

private theorem factorTree_562500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 562500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 3125, 6250, 12500, 9375, 18750, 37500, 28125, 56250, 112500, 15625, 31250, 62500, 46875, 93750, 187500, 140625, 281250, 562500] = true := by
  decide +kernel

private theorem factorTree_2812500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 2812500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 3125, 6250, 12500, 9375, 18750, 37500, 28125, 56250, 112500, 15625, 31250, 62500, 46875, 93750, 187500, 140625, 281250, 562500, 78125, 156250, 312500, 234375, 468750, 937500, 703125, 1406250, 2812500] = true := by
  decide +kernel

private theorem factorTree_36_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 36 [1, 2, 4, 3, 6, 12, 9, 18, 36] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 8 := he
  clear he
  interval_cases e
  · exact factorTree_36_7
  · exact factorTree_180_7
  · exact factorTree_900_7
  · exact factorTree_4500_7
  · exact factorTree_22500_7
  · exact factorTree_112500_7
  · exact factorTree_562500_7
  · exact factorTree_2812500_7

private theorem factorTree_108_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 108 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108] = true := by
  decide +kernel

private theorem factorTree_540_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 540 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540] = true := by
  decide +kernel

private theorem factorTree_3780_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 3780 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780] = true := by
  decide +kernel

private theorem factorTree_26460_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 26460 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 6615, 13230, 26460] = true := by
  decide +kernel

private theorem factorTree_185220_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 185220 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 6615, 13230, 26460, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 9261, 18522, 37044, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 46305, 92610, 185220] = true := by
  decide +kernel

private theorem factorTree_1296540_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 1296540 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 6615, 13230, 26460, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 9261, 18522, 37044, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 46305, 92610, 185220, 2401, 4802, 9604, 7203, 14406, 28812, 21609, 43218, 86436, 64827, 129654, 259308, 12005, 24010, 48020, 36015, 72030, 144060, 108045, 216090, 432180, 324135, 648270, 1296540] = true := by
  decide +kernel

private theorem factorTree_540_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 540 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540] = true := by
  refine checkFactorTree_of_children (p := 7) (ps := smallPrimes.drop 4) ?_
  intro e he
  have he' : e < 5 := he
  clear he
  interval_cases e
  · exact factorTree_540_11
  · exact factorTree_3780_11
  · exact factorTree_26460_11
  · exact factorTree_185220_11
  · exact factorTree_1296540_11

private theorem factorTree_2700_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 2700 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700] = true := by
  decide +kernel

private theorem factorTree_13500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 13500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500] = true := by
  decide +kernel

private theorem factorTree_67500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 67500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 16875, 33750, 67500] = true := by
  decide +kernel

private theorem factorTree_337500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 337500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 16875, 33750, 67500, 3125, 6250, 12500, 9375, 18750, 37500, 28125, 56250, 112500, 84375, 168750, 337500] = true := by
  decide +kernel

private theorem factorTree_1687500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1687500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 16875, 33750, 67500, 3125, 6250, 12500, 9375, 18750, 37500, 28125, 56250, 112500, 84375, 168750, 337500, 15625, 31250, 62500, 46875, 93750, 187500, 140625, 281250, 562500, 421875, 843750, 1687500] = true := by
  decide +kernel

private theorem factorTree_108_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 108 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 7 := he
  clear he
  interval_cases e
  · exact factorTree_108_7
  · exact factorTree_540_7
  · exact factorTree_2700_7
  · exact factorTree_13500_7
  · exact factorTree_67500_7
  · exact factorTree_337500_7
  · exact factorTree_1687500_7

private theorem factorTree_324_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 324 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324] = true := by
  decide +kernel

private theorem factorTree_1620_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1620 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620] = true := by
  decide +kernel

private theorem factorTree_8100_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 8100 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100] = true := by
  decide +kernel

private theorem factorTree_40500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 40500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 10125, 20250, 40500] = true := by
  decide +kernel

private theorem factorTree_202500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 202500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 10125, 20250, 40500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 16875, 33750, 67500, 50625, 101250, 202500] = true := by
  decide +kernel

private theorem factorTree_1012500_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1012500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 10125, 20250, 40500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 16875, 33750, 67500, 50625, 101250, 202500, 3125, 6250, 12500, 9375, 18750, 37500, 28125, 56250, 112500, 84375, 168750, 337500, 253125, 506250, 1012500] = true := by
  decide +kernel

private theorem factorTree_324_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 324 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact factorTree_324_7
  · exact factorTree_1620_7
  · exact factorTree_8100_7
  · exact factorTree_40500_7
  · exact factorTree_202500_7
  · exact factorTree_1012500_7

private theorem factorTree_972_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 972 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972] = true := by
  decide +kernel

private theorem factorTree_2916_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 2916 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916] = true := by
  decide +kernel

private theorem factorTree_8748_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 8748 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 2187, 4374, 8748] = true := by
  decide +kernel

private theorem factorTree_26244_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 26244 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 2187, 4374, 8748, 6561, 13122, 26244] = true := by
  decide +kernel

private theorem factorTree_78732_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 78732 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 2187, 4374, 8748, 6561, 13122, 26244, 19683, 39366, 78732] = true := by
  decide +kernel

private theorem factorTree_236196_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 236196 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 2187, 4374, 8748, 6561, 13122, 26244, 19683, 39366, 78732, 59049, 118098, 236196] = true := by
  decide +kernel

private theorem factorTree_708588_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 708588 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 2187, 4374, 8748, 6561, 13122, 26244, 19683, 39366, 78732, 59049, 118098, 236196, 177147, 354294, 708588] = true := by
  decide +kernel

private theorem factorTree_2125764_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 2125764 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 2187, 4374, 8748, 6561, 13122, 26244, 19683, 39366, 78732, 59049, 118098, 236196, 177147, 354294, 708588, 531441, 1062882, 2125764] = true := by
  decide +kernel

private theorem factorTree_4_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 4 [1, 2, 4] = true := by
  refine checkFactorTree_of_children (p := 3) (ps := smallPrimes.drop 2) ?_
  intro e he
  have he' : e < 13 := he
  clear he
  interval_cases e
  · exact factorTree_4_5
  · exact factorTree_12_5
  · exact factorTree_36_5
  · exact factorTree_108_5
  · exact factorTree_324_5
  · exact factorTree_972_5
  · exact factorTree_2916_5
  · exact factorTree_8748_5
  · exact factorTree_26244_5
  · exact factorTree_78732_5
  · exact factorTree_236196_5
  · exact factorTree_708588_5
  · exact factorTree_2125764_5

private theorem factorTree_8_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 8 [1, 2, 4, 8] = true := by
  decide +kernel

private theorem factorTree_24_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 24 [1, 2, 4, 8, 3, 6, 12, 24] = true := by
  decide +kernel

private theorem factorTree_120_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 120 [1, 2, 4, 8, 3, 6, 12, 24, 5, 10, 20, 40, 15, 30, 60, 120] = true := by
  decide +kernel

private theorem factorTree_840_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 840 [1, 2, 4, 8, 3, 6, 12, 24, 5, 10, 20, 40, 15, 30, 60, 120, 7, 14, 28, 56, 21, 42, 84, 168, 35, 70, 140, 280, 105, 210, 420, 840] = true := by
  decide +kernel

private theorem factorTree_5880_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 5880 [1, 2, 4, 8, 3, 6, 12, 24, 5, 10, 20, 40, 15, 30, 60, 120, 7, 14, 28, 56, 21, 42, 84, 168, 35, 70, 140, 280, 105, 210, 420, 840, 49, 98, 196, 392, 147, 294, 588, 1176, 245, 490, 980, 1960, 735, 1470, 2940, 5880] = true := by
  decide +kernel

private theorem factorTree_41160_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 41160 [1, 2, 4, 8, 3, 6, 12, 24, 5, 10, 20, 40, 15, 30, 60, 120, 7, 14, 28, 56, 21, 42, 84, 168, 35, 70, 140, 280, 105, 210, 420, 840, 49, 98, 196, 392, 147, 294, 588, 1176, 245, 490, 980, 1960, 735, 1470, 2940, 5880, 343, 686, 1372, 2744, 1029, 2058, 4116, 8232, 1715, 3430, 6860, 13720, 5145, 10290, 20580, 41160] = true := by
  decide +kernel

private theorem factorTree_288120_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 288120 [1, 2, 4, 8, 3, 6, 12, 24, 5, 10, 20, 40, 15, 30, 60, 120, 7, 14, 28, 56, 21, 42, 84, 168, 35, 70, 140, 280, 105, 210, 420, 840, 49, 98, 196, 392, 147, 294, 588, 1176, 245, 490, 980, 1960, 735, 1470, 2940, 5880, 343, 686, 1372, 2744, 1029, 2058, 4116, 8232, 1715, 3430, 6860, 13720, 5145, 10290, 20580, 41160, 2401, 4802, 9604, 19208, 7203, 14406, 28812, 57624, 12005, 24010, 48020, 96040, 36015, 72030, 144060, 288120] = true := by
  decide +kernel

private theorem factorTree_2016840_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 2016840 [1, 2, 4, 8, 3, 6, 12, 24, 5, 10, 20, 40, 15, 30, 60, 120, 7, 14, 28, 56, 21, 42, 84, 168, 35, 70, 140, 280, 105, 210, 420, 840, 49, 98, 196, 392, 147, 294, 588, 1176, 245, 490, 980, 1960, 735, 1470, 2940, 5880, 343, 686, 1372, 2744, 1029, 2058, 4116, 8232, 1715, 3430, 6860, 13720, 5145, 10290, 20580, 41160, 2401, 4802, 9604, 19208, 7203, 14406, 28812, 57624, 12005, 24010, 48020, 96040, 36015, 72030, 144060, 288120, 16807, 33614, 67228, 134456, 50421, 100842, 201684, 403368, 84035, 168070, 336140, 672280, 252105, 504210, 1008420, 2016840] = true := by
  decide +kernel

private theorem factorTree_120_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 120 [1, 2, 4, 8, 3, 6, 12, 24, 5, 10, 20, 40, 15, 30, 60, 120] = true := by
  refine checkFactorTree_of_children (p := 7) (ps := smallPrimes.drop 4) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact factorTree_120_11
  · exact factorTree_840_11
  · exact factorTree_5880_11
  · exact factorTree_41160_11
  · exact factorTree_288120_11
  · exact factorTree_2016840_11

private theorem factorTree_600_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 600 [1, 2, 4, 8, 3, 6, 12, 24, 5, 10, 20, 40, 15, 30, 60, 120, 25, 50, 100, 200, 75, 150, 300, 600] = true := by
  decide +kernel

private theorem factorTree_3000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 3000 [1, 2, 4, 8, 3, 6, 12, 24, 5, 10, 20, 40, 15, 30, 60, 120, 25, 50, 100, 200, 75, 150, 300, 600, 125, 250, 500, 1000, 375, 750, 1500, 3000] = true := by
  decide +kernel

private theorem factorTree_15000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 15000 [1, 2, 4, 8, 3, 6, 12, 24, 5, 10, 20, 40, 15, 30, 60, 120, 25, 50, 100, 200, 75, 150, 300, 600, 125, 250, 500, 1000, 375, 750, 1500, 3000, 625, 1250, 2500, 5000, 1875, 3750, 7500, 15000] = true := by
  decide +kernel

private theorem factorTree_75000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 75000 [1, 2, 4, 8, 3, 6, 12, 24, 5, 10, 20, 40, 15, 30, 60, 120, 25, 50, 100, 200, 75, 150, 300, 600, 125, 250, 500, 1000, 375, 750, 1500, 3000, 625, 1250, 2500, 5000, 1875, 3750, 7500, 15000, 3125, 6250, 12500, 25000, 9375, 18750, 37500, 75000] = true := by
  decide +kernel

private theorem factorTree_375000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 375000 [1, 2, 4, 8, 3, 6, 12, 24, 5, 10, 20, 40, 15, 30, 60, 120, 25, 50, 100, 200, 75, 150, 300, 600, 125, 250, 500, 1000, 375, 750, 1500, 3000, 625, 1250, 2500, 5000, 1875, 3750, 7500, 15000, 3125, 6250, 12500, 25000, 9375, 18750, 37500, 75000, 15625, 31250, 62500, 125000, 46875, 93750, 187500, 375000] = true := by
  decide +kernel

private theorem factorTree_1875000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1875000 [1, 2, 4, 8, 3, 6, 12, 24, 5, 10, 20, 40, 15, 30, 60, 120, 25, 50, 100, 200, 75, 150, 300, 600, 125, 250, 500, 1000, 375, 750, 1500, 3000, 625, 1250, 2500, 5000, 1875, 3750, 7500, 15000, 3125, 6250, 12500, 25000, 9375, 18750, 37500, 75000, 15625, 31250, 62500, 125000, 46875, 93750, 187500, 375000, 78125, 156250, 312500, 625000, 234375, 468750, 937500, 1875000] = true := by
  decide +kernel

private theorem factorTree_24_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 24 [1, 2, 4, 8, 3, 6, 12, 24] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 8 := he
  clear he
  interval_cases e
  · exact factorTree_24_7
  · exact factorTree_120_7
  · exact factorTree_600_7
  · exact factorTree_3000_7
  · exact factorTree_15000_7
  · exact factorTree_75000_7
  · exact factorTree_375000_7
  · exact factorTree_1875000_7

private theorem factorTree_72_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 72 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72] = true := by
  decide +kernel

private theorem factorTree_360_13 :
    checkFactorTree candidates (smallPrimes.drop 5) 360 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360] = true := by
  decide +kernel

private theorem factorTree_3960_13 :
    checkFactorTree candidates (smallPrimes.drop 5) 3960 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 11, 22, 44, 88, 33, 66, 132, 264, 99, 198, 396, 792, 55, 110, 220, 440, 165, 330, 660, 1320, 495, 990, 1980, 3960] = true := by
  decide +kernel

private theorem factorTree_43560_13 :
    checkFactorTree candidates (smallPrimes.drop 5) 43560 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 11, 22, 44, 88, 33, 66, 132, 264, 99, 198, 396, 792, 55, 110, 220, 440, 165, 330, 660, 1320, 495, 990, 1980, 3960, 121, 242, 484, 968, 363, 726, 1452, 2904, 1089, 2178, 4356, 8712, 605, 1210, 2420, 4840, 1815, 3630, 7260, 14520, 5445, 10890, 21780, 43560] = true := by
  decide +kernel

private theorem factorTree_479160_13 :
    checkFactorTree candidates (smallPrimes.drop 5) 479160 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 11, 22, 44, 88, 33, 66, 132, 264, 99, 198, 396, 792, 55, 110, 220, 440, 165, 330, 660, 1320, 495, 990, 1980, 3960, 121, 242, 484, 968, 363, 726, 1452, 2904, 1089, 2178, 4356, 8712, 605, 1210, 2420, 4840, 1815, 3630, 7260, 14520, 5445, 10890, 21780, 43560, 1331, 2662, 5324, 10648, 3993, 7986, 15972, 31944, 11979, 23958, 47916, 95832, 6655, 13310, 26620, 53240, 19965, 39930, 79860, 159720, 59895, 119790, 239580, 479160] = true := by
  decide +kernel

private theorem factorTree_360_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 360 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360] = true := by
  refine checkFactorTree_of_children (p := 11) (ps := smallPrimes.drop 5) ?_
  intro e he
  have he' : e < 4 := he
  clear he
  interval_cases e
  · exact factorTree_360_13
  · exact factorTree_3960_13
  · exact factorTree_43560_13
  · exact factorTree_479160_13

private theorem factorTree_2520_19 :
    checkFactorTree candidates (smallPrimes.drop 7) 2520 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520] = true := by
  decide +kernel

private theorem factorTree_42840_19 :
    checkFactorTree candidates (smallPrimes.drop 7) 42840 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 17, 34, 68, 136, 51, 102, 204, 408, 153, 306, 612, 1224, 85, 170, 340, 680, 255, 510, 1020, 2040, 765, 1530, 3060, 6120, 119, 238, 476, 952, 357, 714, 1428, 2856, 1071, 2142, 4284, 8568, 595, 1190, 2380, 4760, 1785, 3570, 7140, 14280, 5355, 10710, 21420, 42840] = true := by
  decide +kernel

private theorem factorTree_728280_19 :
    checkFactorTree candidates (smallPrimes.drop 7) 728280 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 17, 34, 68, 136, 51, 102, 204, 408, 153, 306, 612, 1224, 85, 170, 340, 680, 255, 510, 1020, 2040, 765, 1530, 3060, 6120, 119, 238, 476, 952, 357, 714, 1428, 2856, 1071, 2142, 4284, 8568, 595, 1190, 2380, 4760, 1785, 3570, 7140, 14280, 5355, 10710, 21420, 42840, 289, 578, 1156, 2312, 867, 1734, 3468, 6936, 2601, 5202, 10404, 20808, 1445, 2890, 5780, 11560, 4335, 8670, 17340, 34680, 13005, 26010, 52020, 104040, 2023, 4046, 8092, 16184, 6069, 12138, 24276, 48552, 18207, 36414, 72828, 145656, 10115, 20230, 40460, 80920, 30345, 60690, 121380, 242760, 91035, 182070, 364140, 728280] = true := by
  decide +kernel

private theorem factorTree_2520_17 :
    checkFactorTree candidates (smallPrimes.drop 6) 2520 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520] = true := by
  refine checkFactorTree_of_children (p := 17) (ps := smallPrimes.drop 7) ?_
  intro e he
  have he' : e < 3 := he
  clear he
  interval_cases e
  · exact factorTree_2520_19
  · exact factorTree_42840_19
  · exact factorTree_728280_19

private theorem factorTree_32760_17 :
    checkFactorTree candidates (smallPrimes.drop 6) 32760 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 13, 26, 52, 104, 39, 78, 156, 312, 117, 234, 468, 936, 65, 130, 260, 520, 195, 390, 780, 1560, 585, 1170, 2340, 4680, 91, 182, 364, 728, 273, 546, 1092, 2184, 819, 1638, 3276, 6552, 455, 910, 1820, 3640, 1365, 2730, 5460, 10920, 4095, 8190, 16380, 32760] = true := by
  decide +kernel

private theorem factorTree_425880_17 :
    checkFactorTree candidates (smallPrimes.drop 6) 425880 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 13, 26, 52, 104, 39, 78, 156, 312, 117, 234, 468, 936, 65, 130, 260, 520, 195, 390, 780, 1560, 585, 1170, 2340, 4680, 91, 182, 364, 728, 273, 546, 1092, 2184, 819, 1638, 3276, 6552, 455, 910, 1820, 3640, 1365, 2730, 5460, 10920, 4095, 8190, 16380, 32760, 169, 338, 676, 1352, 507, 1014, 2028, 4056, 1521, 3042, 6084, 12168, 845, 1690, 3380, 6760, 2535, 5070, 10140, 20280, 7605, 15210, 30420, 60840, 1183, 2366, 4732, 9464, 3549, 7098, 14196, 28392, 10647, 21294, 42588, 85176, 5915, 11830, 23660, 47320, 17745, 35490, 70980, 141960, 53235, 106470, 212940, 425880] = true := by
  decide +kernel

private theorem factorTree_2520_13 :
    checkFactorTree candidates (smallPrimes.drop 5) 2520 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520] = true := by
  refine checkFactorTree_of_children (p := 13) (ps := smallPrimes.drop 6) ?_
  intro e he
  have he' : e < 3 := he
  clear he
  interval_cases e
  · exact factorTree_2520_17
  · exact factorTree_32760_17
  · exact factorTree_425880_17

private theorem factorTree_27720_13 :
    checkFactorTree candidates (smallPrimes.drop 5) 27720 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 11, 22, 44, 88, 33, 66, 132, 264, 99, 198, 396, 792, 55, 110, 220, 440, 165, 330, 660, 1320, 495, 990, 1980, 3960, 77, 154, 308, 616, 231, 462, 924, 1848, 693, 1386, 2772, 5544, 385, 770, 1540, 3080, 1155, 2310, 4620, 9240, 3465, 6930, 13860, 27720] = true := by
  decide +kernel

private theorem factorTree_304920_13 :
    checkFactorTree candidates (smallPrimes.drop 5) 304920 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 11, 22, 44, 88, 33, 66, 132, 264, 99, 198, 396, 792, 55, 110, 220, 440, 165, 330, 660, 1320, 495, 990, 1980, 3960, 77, 154, 308, 616, 231, 462, 924, 1848, 693, 1386, 2772, 5544, 385, 770, 1540, 3080, 1155, 2310, 4620, 9240, 3465, 6930, 13860, 27720, 121, 242, 484, 968, 363, 726, 1452, 2904, 1089, 2178, 4356, 8712, 605, 1210, 2420, 4840, 1815, 3630, 7260, 14520, 5445, 10890, 21780, 43560, 847, 1694, 3388, 6776, 2541, 5082, 10164, 20328, 7623, 15246, 30492, 60984, 4235, 8470, 16940, 33880, 12705, 25410, 50820, 101640, 38115, 76230, 152460, 304920] = true := by
  decide +kernel

private theorem factorTree_3354120_13 :
    checkFactorTree candidates (smallPrimes.drop 5) 3354120 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 11, 22, 44, 88, 33, 66, 132, 264, 99, 198, 396, 792, 55, 110, 220, 440, 165, 330, 660, 1320, 495, 990, 1980, 3960, 77, 154, 308, 616, 231, 462, 924, 1848, 693, 1386, 2772, 5544, 385, 770, 1540, 3080, 1155, 2310, 4620, 9240, 3465, 6930, 13860, 27720, 121, 242, 484, 968, 363, 726, 1452, 2904, 1089, 2178, 4356, 8712, 605, 1210, 2420, 4840, 1815, 3630, 7260, 14520, 5445, 10890, 21780, 43560, 847, 1694, 3388, 6776, 2541, 5082, 10164, 20328, 7623, 15246, 30492, 60984, 4235, 8470, 16940, 33880, 12705, 25410, 50820, 101640, 38115, 76230, 152460, 304920, 1331, 2662, 5324, 10648, 3993, 7986, 15972, 31944, 11979, 23958, 47916, 95832, 6655, 13310, 26620, 53240, 19965, 39930, 79860, 159720, 59895, 119790, 239580, 479160, 9317, 18634, 37268, 74536, 27951, 55902, 111804, 223608, 83853, 167706, 335412, 670824, 46585, 93170, 186340, 372680, 139755, 279510, 559020, 1118040, 419265, 838530, 1677060, 3354120] = true := by
  decide +kernel

private theorem factorTree_2520_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 2520 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520] = true := by
  refine checkFactorTree_of_children (p := 11) (ps := smallPrimes.drop 5) ?_
  intro e he
  have he' : e < 4 := he
  clear he
  interval_cases e
  · exact factorTree_2520_13
  · exact factorTree_27720_13
  · exact factorTree_304920_13
  · exact factorTree_3354120_13

private theorem factorTree_17640_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 17640 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 49, 98, 196, 392, 147, 294, 588, 1176, 441, 882, 1764, 3528, 245, 490, 980, 1960, 735, 1470, 2940, 5880, 2205, 4410, 8820, 17640] = true := by
  decide +kernel

private theorem factorTree_123480_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 123480 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 49, 98, 196, 392, 147, 294, 588, 1176, 441, 882, 1764, 3528, 245, 490, 980, 1960, 735, 1470, 2940, 5880, 2205, 4410, 8820, 17640, 343, 686, 1372, 2744, 1029, 2058, 4116, 8232, 3087, 6174, 12348, 24696, 1715, 3430, 6860, 13720, 5145, 10290, 20580, 41160, 15435, 30870, 61740, 123480] = true := by
  decide +kernel

private theorem factorTree_864360_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 864360 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 49, 98, 196, 392, 147, 294, 588, 1176, 441, 882, 1764, 3528, 245, 490, 980, 1960, 735, 1470, 2940, 5880, 2205, 4410, 8820, 17640, 343, 686, 1372, 2744, 1029, 2058, 4116, 8232, 3087, 6174, 12348, 24696, 1715, 3430, 6860, 13720, 5145, 10290, 20580, 41160, 15435, 30870, 61740, 123480, 2401, 4802, 9604, 19208, 7203, 14406, 28812, 57624, 21609, 43218, 86436, 172872, 12005, 24010, 48020, 96040, 36015, 72030, 144060, 288120, 108045, 216090, 432180, 864360] = true := by
  decide +kernel

private theorem factorTree_360_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 360 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360] = true := by
  refine checkFactorTree_of_children (p := 7) (ps := smallPrimes.drop 4) ?_
  intro e he
  have he' : e < 5 := he
  clear he
  interval_cases e
  · exact factorTree_360_11
  · exact factorTree_2520_11
  · exact factorTree_17640_11
  · exact factorTree_123480_11
  · exact factorTree_864360_11

private theorem factorTree_1800_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1800 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800] = true := by
  decide +kernel

private theorem factorTree_9000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 9000 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800, 125, 250, 500, 1000, 375, 750, 1500, 3000, 1125, 2250, 4500, 9000] = true := by
  decide +kernel

private theorem factorTree_45000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 45000 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800, 125, 250, 500, 1000, 375, 750, 1500, 3000, 1125, 2250, 4500, 9000, 625, 1250, 2500, 5000, 1875, 3750, 7500, 15000, 5625, 11250, 22500, 45000] = true := by
  decide +kernel

private theorem factorTree_225000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 225000 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800, 125, 250, 500, 1000, 375, 750, 1500, 3000, 1125, 2250, 4500, 9000, 625, 1250, 2500, 5000, 1875, 3750, 7500, 15000, 5625, 11250, 22500, 45000, 3125, 6250, 12500, 25000, 9375, 18750, 37500, 75000, 28125, 56250, 112500, 225000] = true := by
  decide +kernel

private theorem factorTree_1125000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1125000 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800, 125, 250, 500, 1000, 375, 750, 1500, 3000, 1125, 2250, 4500, 9000, 625, 1250, 2500, 5000, 1875, 3750, 7500, 15000, 5625, 11250, 22500, 45000, 3125, 6250, 12500, 25000, 9375, 18750, 37500, 75000, 28125, 56250, 112500, 225000, 15625, 31250, 62500, 125000, 46875, 93750, 187500, 375000, 140625, 281250, 562500, 1125000] = true := by
  decide +kernel

private theorem factorTree_72_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 72 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 7 := he
  clear he
  interval_cases e
  · exact factorTree_72_7
  · exact factorTree_360_7
  · exact factorTree_1800_7
  · exact factorTree_9000_7
  · exact factorTree_45000_7
  · exact factorTree_225000_7
  · exact factorTree_1125000_7

private theorem factorTree_216_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 216 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216] = true := by
  decide +kernel

private theorem factorTree_1080_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 1080 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080] = true := by
  decide +kernel

private theorem factorTree_7560_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 7560 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 189, 378, 756, 1512, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 945, 1890, 3780, 7560] = true := by
  decide +kernel

private theorem factorTree_52920_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 52920 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 189, 378, 756, 1512, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 945, 1890, 3780, 7560, 49, 98, 196, 392, 147, 294, 588, 1176, 441, 882, 1764, 3528, 1323, 2646, 5292, 10584, 245, 490, 980, 1960, 735, 1470, 2940, 5880, 2205, 4410, 8820, 17640, 6615, 13230, 26460, 52920] = true := by
  decide +kernel

private theorem factorTree_370440_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 370440 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 189, 378, 756, 1512, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 945, 1890, 3780, 7560, 49, 98, 196, 392, 147, 294, 588, 1176, 441, 882, 1764, 3528, 1323, 2646, 5292, 10584, 245, 490, 980, 1960, 735, 1470, 2940, 5880, 2205, 4410, 8820, 17640, 6615, 13230, 26460, 52920, 343, 686, 1372, 2744, 1029, 2058, 4116, 8232, 3087, 6174, 12348, 24696, 9261, 18522, 37044, 74088, 1715, 3430, 6860, 13720, 5145, 10290, 20580, 41160, 15435, 30870, 61740, 123480, 46305, 92610, 185220, 370440] = true := by
  decide +kernel

private theorem factorTree_2593080_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 2593080 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 7, 14, 28, 56, 21, 42, 84, 168, 63, 126, 252, 504, 189, 378, 756, 1512, 35, 70, 140, 280, 105, 210, 420, 840, 315, 630, 1260, 2520, 945, 1890, 3780, 7560, 49, 98, 196, 392, 147, 294, 588, 1176, 441, 882, 1764, 3528, 1323, 2646, 5292, 10584, 245, 490, 980, 1960, 735, 1470, 2940, 5880, 2205, 4410, 8820, 17640, 6615, 13230, 26460, 52920, 343, 686, 1372, 2744, 1029, 2058, 4116, 8232, 3087, 6174, 12348, 24696, 9261, 18522, 37044, 74088, 1715, 3430, 6860, 13720, 5145, 10290, 20580, 41160, 15435, 30870, 61740, 123480, 46305, 92610, 185220, 370440, 2401, 4802, 9604, 19208, 7203, 14406, 28812, 57624, 21609, 43218, 86436, 172872, 64827, 129654, 259308, 518616, 12005, 24010, 48020, 96040, 36015, 72030, 144060, 288120, 108045, 216090, 432180, 864360, 324135, 648270, 1296540, 2593080] = true := by
  decide +kernel

private theorem factorTree_1080_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1080 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080] = true := by
  refine checkFactorTree_of_children (p := 7) (ps := smallPrimes.drop 4) ?_
  intro e he
  have he' : e < 5 := he
  clear he
  interval_cases e
  · exact factorTree_1080_11
  · exact factorTree_7560_11
  · exact factorTree_52920_11
  · exact factorTree_370440_11
  · exact factorTree_2593080_11

private theorem factorTree_5400_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 5400 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800, 675, 1350, 2700, 5400] = true := by
  decide +kernel

private theorem factorTree_27000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 27000 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800, 675, 1350, 2700, 5400, 125, 250, 500, 1000, 375, 750, 1500, 3000, 1125, 2250, 4500, 9000, 3375, 6750, 13500, 27000] = true := by
  decide +kernel

private theorem factorTree_135000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 135000 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800, 675, 1350, 2700, 5400, 125, 250, 500, 1000, 375, 750, 1500, 3000, 1125, 2250, 4500, 9000, 3375, 6750, 13500, 27000, 625, 1250, 2500, 5000, 1875, 3750, 7500, 15000, 5625, 11250, 22500, 45000, 16875, 33750, 67500, 135000] = true := by
  decide +kernel

private theorem factorTree_675000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 675000 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800, 675, 1350, 2700, 5400, 125, 250, 500, 1000, 375, 750, 1500, 3000, 1125, 2250, 4500, 9000, 3375, 6750, 13500, 27000, 625, 1250, 2500, 5000, 1875, 3750, 7500, 15000, 5625, 11250, 22500, 45000, 16875, 33750, 67500, 135000, 3125, 6250, 12500, 25000, 9375, 18750, 37500, 75000, 28125, 56250, 112500, 225000, 84375, 168750, 337500, 675000] = true := by
  decide +kernel

private theorem factorTree_3375000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 3375000 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800, 675, 1350, 2700, 5400, 125, 250, 500, 1000, 375, 750, 1500, 3000, 1125, 2250, 4500, 9000, 3375, 6750, 13500, 27000, 625, 1250, 2500, 5000, 1875, 3750, 7500, 15000, 5625, 11250, 22500, 45000, 16875, 33750, 67500, 135000, 3125, 6250, 12500, 25000, 9375, 18750, 37500, 75000, 28125, 56250, 112500, 225000, 84375, 168750, 337500, 675000, 15625, 31250, 62500, 125000, 46875, 93750, 187500, 375000, 140625, 281250, 562500, 1125000, 421875, 843750, 1687500, 3375000] = true := by
  decide +kernel

private theorem factorTree_216_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 216 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 7 := he
  clear he
  interval_cases e
  · exact factorTree_216_7
  · exact factorTree_1080_7
  · exact factorTree_5400_7
  · exact factorTree_27000_7
  · exact factorTree_135000_7
  · exact factorTree_675000_7
  · exact factorTree_3375000_7

private theorem factorTree_648_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 648 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648] = true := by
  decide +kernel

private theorem factorTree_3240_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 3240 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 405, 810, 1620, 3240] = true := by
  decide +kernel

private theorem factorTree_16200_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 16200 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 405, 810, 1620, 3240, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800, 675, 1350, 2700, 5400, 2025, 4050, 8100, 16200] = true := by
  decide +kernel

private theorem factorTree_81000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 81000 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 405, 810, 1620, 3240, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800, 675, 1350, 2700, 5400, 2025, 4050, 8100, 16200, 125, 250, 500, 1000, 375, 750, 1500, 3000, 1125, 2250, 4500, 9000, 3375, 6750, 13500, 27000, 10125, 20250, 40500, 81000] = true := by
  decide +kernel

private theorem factorTree_405000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 405000 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 405, 810, 1620, 3240, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800, 675, 1350, 2700, 5400, 2025, 4050, 8100, 16200, 125, 250, 500, 1000, 375, 750, 1500, 3000, 1125, 2250, 4500, 9000, 3375, 6750, 13500, 27000, 10125, 20250, 40500, 81000, 625, 1250, 2500, 5000, 1875, 3750, 7500, 15000, 5625, 11250, 22500, 45000, 16875, 33750, 67500, 135000, 50625, 101250, 202500, 405000] = true := by
  decide +kernel

private theorem factorTree_2025000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 2025000 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648, 5, 10, 20, 40, 15, 30, 60, 120, 45, 90, 180, 360, 135, 270, 540, 1080, 405, 810, 1620, 3240, 25, 50, 100, 200, 75, 150, 300, 600, 225, 450, 900, 1800, 675, 1350, 2700, 5400, 2025, 4050, 8100, 16200, 125, 250, 500, 1000, 375, 750, 1500, 3000, 1125, 2250, 4500, 9000, 3375, 6750, 13500, 27000, 10125, 20250, 40500, 81000, 625, 1250, 2500, 5000, 1875, 3750, 7500, 15000, 5625, 11250, 22500, 45000, 16875, 33750, 67500, 135000, 50625, 101250, 202500, 405000, 3125, 6250, 12500, 25000, 9375, 18750, 37500, 75000, 28125, 56250, 112500, 225000, 84375, 168750, 337500, 675000, 253125, 506250, 1012500, 2025000] = true := by
  decide +kernel

private theorem factorTree_648_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 648 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact factorTree_648_7
  · exact factorTree_3240_7
  · exact factorTree_16200_7
  · exact factorTree_81000_7
  · exact factorTree_405000_7
  · exact factorTree_2025000_7

private theorem factorTree_1944_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1944 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648, 243, 486, 972, 1944] = true := by
  decide +kernel

private theorem factorTree_5832_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 5832 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648, 243, 486, 972, 1944, 729, 1458, 2916, 5832] = true := by
  decide +kernel

private theorem factorTree_17496_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 17496 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648, 243, 486, 972, 1944, 729, 1458, 2916, 5832, 2187, 4374, 8748, 17496] = true := by
  decide +kernel

private theorem factorTree_52488_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 52488 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648, 243, 486, 972, 1944, 729, 1458, 2916, 5832, 2187, 4374, 8748, 17496, 6561, 13122, 26244, 52488] = true := by
  decide +kernel

private theorem factorTree_157464_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 157464 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648, 243, 486, 972, 1944, 729, 1458, 2916, 5832, 2187, 4374, 8748, 17496, 6561, 13122, 26244, 52488, 19683, 39366, 78732, 157464] = true := by
  decide +kernel

private theorem factorTree_472392_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 472392 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648, 243, 486, 972, 1944, 729, 1458, 2916, 5832, 2187, 4374, 8748, 17496, 6561, 13122, 26244, 52488, 19683, 39366, 78732, 157464, 59049, 118098, 236196, 472392] = true := by
  decide +kernel

private theorem factorTree_1417176_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1417176 [1, 2, 4, 8, 3, 6, 12, 24, 9, 18, 36, 72, 27, 54, 108, 216, 81, 162, 324, 648, 243, 486, 972, 1944, 729, 1458, 2916, 5832, 2187, 4374, 8748, 17496, 6561, 13122, 26244, 52488, 19683, 39366, 78732, 157464, 59049, 118098, 236196, 472392, 177147, 354294, 708588, 1417176] = true := by
  decide +kernel

private theorem factorTree_8_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 8 [1, 2, 4, 8] = true := by
  refine checkFactorTree_of_children (p := 3) (ps := smallPrimes.drop 2) ?_
  intro e he
  have he' : e < 12 := he
  clear he
  interval_cases e
  · exact factorTree_8_5
  · exact factorTree_24_5
  · exact factorTree_72_5
  · exact factorTree_216_5
  · exact factorTree_648_5
  · exact factorTree_1944_5
  · exact factorTree_5832_5
  · exact factorTree_17496_5
  · exact factorTree_52488_5
  · exact factorTree_157464_5
  · exact factorTree_472392_5
  · exact factorTree_1417176_5

private theorem factorTree_16_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 16 [1, 2, 4, 8, 16] = true := by
  decide +kernel

private theorem factorTree_48_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 48 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48] = true := by
  decide +kernel

private theorem factorTree_240_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 240 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240] = true := by
  decide +kernel

private theorem factorTree_1200_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1200 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200] = true := by
  decide +kernel

private theorem factorTree_6000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 6000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000] = true := by
  decide +kernel

private theorem factorTree_30000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 30000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000, 625, 1250, 2500, 5000, 10000, 1875, 3750, 7500, 15000, 30000] = true := by
  decide +kernel

private theorem factorTree_150000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 150000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000, 625, 1250, 2500, 5000, 10000, 1875, 3750, 7500, 15000, 30000, 3125, 6250, 12500, 25000, 50000, 9375, 18750, 37500, 75000, 150000] = true := by
  decide +kernel

private theorem factorTree_750000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 750000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000, 625, 1250, 2500, 5000, 10000, 1875, 3750, 7500, 15000, 30000, 3125, 6250, 12500, 25000, 50000, 9375, 18750, 37500, 75000, 150000, 15625, 31250, 62500, 125000, 250000, 46875, 93750, 187500, 375000, 750000] = true := by
  decide +kernel

private theorem factorTree_3750000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 3750000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000, 625, 1250, 2500, 5000, 10000, 1875, 3750, 7500, 15000, 30000, 3125, 6250, 12500, 25000, 50000, 9375, 18750, 37500, 75000, 150000, 15625, 31250, 62500, 125000, 250000, 46875, 93750, 187500, 375000, 750000, 78125, 156250, 312500, 625000, 1250000, 234375, 468750, 937500, 1875000, 3750000] = true := by
  decide +kernel

private theorem factorTree_48_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 48 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 8 := he
  clear he
  interval_cases e
  · exact factorTree_48_7
  · exact factorTree_240_7
  · exact factorTree_1200_7
  · exact factorTree_6000_7
  · exact factorTree_30000_7
  · exact factorTree_150000_7
  · exact factorTree_750000_7
  · exact factorTree_3750000_7

private theorem factorTree_144_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 144 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144] = true := by
  decide +kernel

private theorem factorTree_720_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 720 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720] = true := by
  decide +kernel

private theorem factorTree_5040_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 5040 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 7, 14, 28, 56, 112, 21, 42, 84, 168, 336, 63, 126, 252, 504, 1008, 35, 70, 140, 280, 560, 105, 210, 420, 840, 1680, 315, 630, 1260, 2520, 5040] = true := by
  decide +kernel

private theorem factorTree_35280_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 35280 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 7, 14, 28, 56, 112, 21, 42, 84, 168, 336, 63, 126, 252, 504, 1008, 35, 70, 140, 280, 560, 105, 210, 420, 840, 1680, 315, 630, 1260, 2520, 5040, 49, 98, 196, 392, 784, 147, 294, 588, 1176, 2352, 441, 882, 1764, 3528, 7056, 245, 490, 980, 1960, 3920, 735, 1470, 2940, 5880, 11760, 2205, 4410, 8820, 17640, 35280] = true := by
  decide +kernel

private theorem factorTree_246960_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 246960 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 7, 14, 28, 56, 112, 21, 42, 84, 168, 336, 63, 126, 252, 504, 1008, 35, 70, 140, 280, 560, 105, 210, 420, 840, 1680, 315, 630, 1260, 2520, 5040, 49, 98, 196, 392, 784, 147, 294, 588, 1176, 2352, 441, 882, 1764, 3528, 7056, 245, 490, 980, 1960, 3920, 735, 1470, 2940, 5880, 11760, 2205, 4410, 8820, 17640, 35280, 343, 686, 1372, 2744, 5488, 1029, 2058, 4116, 8232, 16464, 3087, 6174, 12348, 24696, 49392, 1715, 3430, 6860, 13720, 27440, 5145, 10290, 20580, 41160, 82320, 15435, 30870, 61740, 123480, 246960] = true := by
  decide +kernel

private theorem factorTree_1728720_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 1728720 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 7, 14, 28, 56, 112, 21, 42, 84, 168, 336, 63, 126, 252, 504, 1008, 35, 70, 140, 280, 560, 105, 210, 420, 840, 1680, 315, 630, 1260, 2520, 5040, 49, 98, 196, 392, 784, 147, 294, 588, 1176, 2352, 441, 882, 1764, 3528, 7056, 245, 490, 980, 1960, 3920, 735, 1470, 2940, 5880, 11760, 2205, 4410, 8820, 17640, 35280, 343, 686, 1372, 2744, 5488, 1029, 2058, 4116, 8232, 16464, 3087, 6174, 12348, 24696, 49392, 1715, 3430, 6860, 13720, 27440, 5145, 10290, 20580, 41160, 82320, 15435, 30870, 61740, 123480, 246960, 2401, 4802, 9604, 19208, 38416, 7203, 14406, 28812, 57624, 115248, 21609, 43218, 86436, 172872, 345744, 12005, 24010, 48020, 96040, 192080, 36015, 72030, 144060, 288120, 576240, 108045, 216090, 432180, 864360, 1728720] = true := by
  decide +kernel

private theorem factorTree_720_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 720 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720] = true := by
  refine checkFactorTree_of_children (p := 7) (ps := smallPrimes.drop 4) ?_
  intro e he
  have he' : e < 5 := he
  clear he
  interval_cases e
  · exact factorTree_720_11
  · exact factorTree_5040_11
  · exact factorTree_35280_11
  · exact factorTree_246960_11
  · exact factorTree_1728720_11

private theorem factorTree_3600_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 3600 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600] = true := by
  decide +kernel

private theorem factorTree_25200_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 25200 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 7, 14, 28, 56, 112, 21, 42, 84, 168, 336, 63, 126, 252, 504, 1008, 35, 70, 140, 280, 560, 105, 210, 420, 840, 1680, 315, 630, 1260, 2520, 5040, 175, 350, 700, 1400, 2800, 525, 1050, 2100, 4200, 8400, 1575, 3150, 6300, 12600, 25200] = true := by
  decide +kernel

private theorem factorTree_176400_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 176400 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 7, 14, 28, 56, 112, 21, 42, 84, 168, 336, 63, 126, 252, 504, 1008, 35, 70, 140, 280, 560, 105, 210, 420, 840, 1680, 315, 630, 1260, 2520, 5040, 175, 350, 700, 1400, 2800, 525, 1050, 2100, 4200, 8400, 1575, 3150, 6300, 12600, 25200, 49, 98, 196, 392, 784, 147, 294, 588, 1176, 2352, 441, 882, 1764, 3528, 7056, 245, 490, 980, 1960, 3920, 735, 1470, 2940, 5880, 11760, 2205, 4410, 8820, 17640, 35280, 1225, 2450, 4900, 9800, 19600, 3675, 7350, 14700, 29400, 58800, 11025, 22050, 44100, 88200, 176400] = true := by
  decide +kernel

private theorem factorTree_1234800_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 1234800 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 7, 14, 28, 56, 112, 21, 42, 84, 168, 336, 63, 126, 252, 504, 1008, 35, 70, 140, 280, 560, 105, 210, 420, 840, 1680, 315, 630, 1260, 2520, 5040, 175, 350, 700, 1400, 2800, 525, 1050, 2100, 4200, 8400, 1575, 3150, 6300, 12600, 25200, 49, 98, 196, 392, 784, 147, 294, 588, 1176, 2352, 441, 882, 1764, 3528, 7056, 245, 490, 980, 1960, 3920, 735, 1470, 2940, 5880, 11760, 2205, 4410, 8820, 17640, 35280, 1225, 2450, 4900, 9800, 19600, 3675, 7350, 14700, 29400, 58800, 11025, 22050, 44100, 88200, 176400, 343, 686, 1372, 2744, 5488, 1029, 2058, 4116, 8232, 16464, 3087, 6174, 12348, 24696, 49392, 1715, 3430, 6860, 13720, 27440, 5145, 10290, 20580, 41160, 82320, 15435, 30870, 61740, 123480, 246960, 8575, 17150, 34300, 68600, 137200, 25725, 51450, 102900, 205800, 411600, 77175, 154350, 308700, 617400, 1234800] = true := by
  decide +kernel

private theorem factorTree_3600_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 3600 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600] = true := by
  refine checkFactorTree_of_children (p := 7) (ps := smallPrimes.drop 4) ?_
  intro e he
  have he' : e < 4 := he
  clear he
  interval_cases e
  · exact factorTree_3600_11
  · exact factorTree_25200_11
  · exact factorTree_176400_11
  · exact factorTree_1234800_11

private theorem factorTree_18000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 18000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000, 1125, 2250, 4500, 9000, 18000] = true := by
  decide +kernel

private theorem factorTree_90000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 90000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000, 1125, 2250, 4500, 9000, 18000, 625, 1250, 2500, 5000, 10000, 1875, 3750, 7500, 15000, 30000, 5625, 11250, 22500, 45000, 90000] = true := by
  decide +kernel

private theorem factorTree_450000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 450000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000, 1125, 2250, 4500, 9000, 18000, 625, 1250, 2500, 5000, 10000, 1875, 3750, 7500, 15000, 30000, 5625, 11250, 22500, 45000, 90000, 3125, 6250, 12500, 25000, 50000, 9375, 18750, 37500, 75000, 150000, 28125, 56250, 112500, 225000, 450000] = true := by
  decide +kernel

private theorem factorTree_2250000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 2250000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000, 1125, 2250, 4500, 9000, 18000, 625, 1250, 2500, 5000, 10000, 1875, 3750, 7500, 15000, 30000, 5625, 11250, 22500, 45000, 90000, 3125, 6250, 12500, 25000, 50000, 9375, 18750, 37500, 75000, 150000, 28125, 56250, 112500, 225000, 450000, 15625, 31250, 62500, 125000, 250000, 46875, 93750, 187500, 375000, 750000, 140625, 281250, 562500, 1125000, 2250000] = true := by
  decide +kernel

private theorem factorTree_144_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 144 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 7 := he
  clear he
  interval_cases e
  · exact factorTree_144_7
  · exact factorTree_720_7
  · exact factorTree_3600_7
  · exact factorTree_18000_7
  · exact factorTree_90000_7
  · exact factorTree_450000_7
  · exact factorTree_2250000_7

private theorem factorTree_432_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 432 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432] = true := by
  decide +kernel

private theorem factorTree_2160_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 2160 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 135, 270, 540, 1080, 2160] = true := by
  decide +kernel

private theorem factorTree_15120_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 15120 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 135, 270, 540, 1080, 2160, 7, 14, 28, 56, 112, 21, 42, 84, 168, 336, 63, 126, 252, 504, 1008, 189, 378, 756, 1512, 3024, 35, 70, 140, 280, 560, 105, 210, 420, 840, 1680, 315, 630, 1260, 2520, 5040, 945, 1890, 3780, 7560, 15120] = true := by
  decide +kernel

private theorem factorTree_105840_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 105840 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 135, 270, 540, 1080, 2160, 7, 14, 28, 56, 112, 21, 42, 84, 168, 336, 63, 126, 252, 504, 1008, 189, 378, 756, 1512, 3024, 35, 70, 140, 280, 560, 105, 210, 420, 840, 1680, 315, 630, 1260, 2520, 5040, 945, 1890, 3780, 7560, 15120, 49, 98, 196, 392, 784, 147, 294, 588, 1176, 2352, 441, 882, 1764, 3528, 7056, 1323, 2646, 5292, 10584, 21168, 245, 490, 980, 1960, 3920, 735, 1470, 2940, 5880, 11760, 2205, 4410, 8820, 17640, 35280, 6615, 13230, 26460, 52920, 105840] = true := by
  decide +kernel

private theorem factorTree_740880_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 740880 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 135, 270, 540, 1080, 2160, 7, 14, 28, 56, 112, 21, 42, 84, 168, 336, 63, 126, 252, 504, 1008, 189, 378, 756, 1512, 3024, 35, 70, 140, 280, 560, 105, 210, 420, 840, 1680, 315, 630, 1260, 2520, 5040, 945, 1890, 3780, 7560, 15120, 49, 98, 196, 392, 784, 147, 294, 588, 1176, 2352, 441, 882, 1764, 3528, 7056, 1323, 2646, 5292, 10584, 21168, 245, 490, 980, 1960, 3920, 735, 1470, 2940, 5880, 11760, 2205, 4410, 8820, 17640, 35280, 6615, 13230, 26460, 52920, 105840, 343, 686, 1372, 2744, 5488, 1029, 2058, 4116, 8232, 16464, 3087, 6174, 12348, 24696, 49392, 9261, 18522, 37044, 74088, 148176, 1715, 3430, 6860, 13720, 27440, 5145, 10290, 20580, 41160, 82320, 15435, 30870, 61740, 123480, 246960, 46305, 92610, 185220, 370440, 740880] = true := by
  decide +kernel

private theorem factorTree_2160_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 2160 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 135, 270, 540, 1080, 2160] = true := by
  refine checkFactorTree_of_children (p := 7) (ps := smallPrimes.drop 4) ?_
  intro e he
  have he' : e < 4 := he
  clear he
  interval_cases e
  · exact factorTree_2160_11
  · exact factorTree_15120_11
  · exact factorTree_105840_11
  · exact factorTree_740880_11

private theorem factorTree_10800_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 10800 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 135, 270, 540, 1080, 2160, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 675, 1350, 2700, 5400, 10800] = true := by
  decide +kernel

private theorem factorTree_54000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 54000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 135, 270, 540, 1080, 2160, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 675, 1350, 2700, 5400, 10800, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000, 1125, 2250, 4500, 9000, 18000, 3375, 6750, 13500, 27000, 54000] = true := by
  decide +kernel

private theorem factorTree_270000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 270000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 135, 270, 540, 1080, 2160, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 675, 1350, 2700, 5400, 10800, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000, 1125, 2250, 4500, 9000, 18000, 3375, 6750, 13500, 27000, 54000, 625, 1250, 2500, 5000, 10000, 1875, 3750, 7500, 15000, 30000, 5625, 11250, 22500, 45000, 90000, 16875, 33750, 67500, 135000, 270000] = true := by
  decide +kernel

private theorem factorTree_1350000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1350000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 135, 270, 540, 1080, 2160, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 675, 1350, 2700, 5400, 10800, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000, 1125, 2250, 4500, 9000, 18000, 3375, 6750, 13500, 27000, 54000, 625, 1250, 2500, 5000, 10000, 1875, 3750, 7500, 15000, 30000, 5625, 11250, 22500, 45000, 90000, 16875, 33750, 67500, 135000, 270000, 3125, 6250, 12500, 25000, 50000, 9375, 18750, 37500, 75000, 150000, 28125, 56250, 112500, 225000, 450000, 84375, 168750, 337500, 675000, 1350000] = true := by
  decide +kernel

private theorem factorTree_432_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 432 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact factorTree_432_7
  · exact factorTree_2160_7
  · exact factorTree_10800_7
  · exact factorTree_54000_7
  · exact factorTree_270000_7
  · exact factorTree_1350000_7

private theorem factorTree_1296_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1296 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 81, 162, 324, 648, 1296] = true := by
  decide +kernel

private theorem factorTree_6480_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 6480 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 81, 162, 324, 648, 1296, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 135, 270, 540, 1080, 2160, 405, 810, 1620, 3240, 6480] = true := by
  decide +kernel

private theorem factorTree_32400_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 32400 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 81, 162, 324, 648, 1296, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 135, 270, 540, 1080, 2160, 405, 810, 1620, 3240, 6480, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 675, 1350, 2700, 5400, 10800, 2025, 4050, 8100, 16200, 32400] = true := by
  decide +kernel

private theorem factorTree_162000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 162000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 81, 162, 324, 648, 1296, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 135, 270, 540, 1080, 2160, 405, 810, 1620, 3240, 6480, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 675, 1350, 2700, 5400, 10800, 2025, 4050, 8100, 16200, 32400, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000, 1125, 2250, 4500, 9000, 18000, 3375, 6750, 13500, 27000, 54000, 10125, 20250, 40500, 81000, 162000] = true := by
  decide +kernel

private theorem factorTree_810000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 810000 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 81, 162, 324, 648, 1296, 5, 10, 20, 40, 80, 15, 30, 60, 120, 240, 45, 90, 180, 360, 720, 135, 270, 540, 1080, 2160, 405, 810, 1620, 3240, 6480, 25, 50, 100, 200, 400, 75, 150, 300, 600, 1200, 225, 450, 900, 1800, 3600, 675, 1350, 2700, 5400, 10800, 2025, 4050, 8100, 16200, 32400, 125, 250, 500, 1000, 2000, 375, 750, 1500, 3000, 6000, 1125, 2250, 4500, 9000, 18000, 3375, 6750, 13500, 27000, 54000, 10125, 20250, 40500, 81000, 162000, 625, 1250, 2500, 5000, 10000, 1875, 3750, 7500, 15000, 30000, 5625, 11250, 22500, 45000, 90000, 16875, 33750, 67500, 135000, 270000, 50625, 101250, 202500, 405000, 810000] = true := by
  decide +kernel

private theorem factorTree_1296_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1296 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 81, 162, 324, 648, 1296] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 5 := he
  clear he
  interval_cases e
  · exact factorTree_1296_7
  · exact factorTree_6480_7
  · exact factorTree_32400_7
  · exact factorTree_162000_7
  · exact factorTree_810000_7

private theorem factorTree_3888_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 3888 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 81, 162, 324, 648, 1296, 243, 486, 972, 1944, 3888] = true := by
  decide +kernel

private theorem factorTree_11664_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 11664 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 81, 162, 324, 648, 1296, 243, 486, 972, 1944, 3888, 729, 1458, 2916, 5832, 11664] = true := by
  decide +kernel

private theorem factorTree_34992_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 34992 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 81, 162, 324, 648, 1296, 243, 486, 972, 1944, 3888, 729, 1458, 2916, 5832, 11664, 2187, 4374, 8748, 17496, 34992] = true := by
  decide +kernel

private theorem factorTree_104976_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 104976 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 81, 162, 324, 648, 1296, 243, 486, 972, 1944, 3888, 729, 1458, 2916, 5832, 11664, 2187, 4374, 8748, 17496, 34992, 6561, 13122, 26244, 52488, 104976] = true := by
  decide +kernel

private theorem factorTree_314928_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 314928 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 81, 162, 324, 648, 1296, 243, 486, 972, 1944, 3888, 729, 1458, 2916, 5832, 11664, 2187, 4374, 8748, 17496, 34992, 6561, 13122, 26244, 52488, 104976, 19683, 39366, 78732, 157464, 314928] = true := by
  decide +kernel

private theorem factorTree_944784_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 944784 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 81, 162, 324, 648, 1296, 243, 486, 972, 1944, 3888, 729, 1458, 2916, 5832, 11664, 2187, 4374, 8748, 17496, 34992, 6561, 13122, 26244, 52488, 104976, 19683, 39366, 78732, 157464, 314928, 59049, 118098, 236196, 472392, 944784] = true := by
  decide +kernel

private theorem factorTree_2834352_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 2834352 [1, 2, 4, 8, 16, 3, 6, 12, 24, 48, 9, 18, 36, 72, 144, 27, 54, 108, 216, 432, 81, 162, 324, 648, 1296, 243, 486, 972, 1944, 3888, 729, 1458, 2916, 5832, 11664, 2187, 4374, 8748, 17496, 34992, 6561, 13122, 26244, 52488, 104976, 19683, 39366, 78732, 157464, 314928, 59049, 118098, 236196, 472392, 944784, 177147, 354294, 708588, 1417176, 2834352] = true := by
  decide +kernel

private theorem factorTree_16_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 16 [1, 2, 4, 8, 16] = true := by
  refine checkFactorTree_of_children (p := 3) (ps := smallPrimes.drop 2) ?_
  intro e he
  have he' : e < 12 := he
  clear he
  interval_cases e
  · exact factorTree_16_5
  · exact factorTree_48_5
  · exact factorTree_144_5
  · exact factorTree_432_5
  · exact factorTree_1296_5
  · exact factorTree_3888_5
  · exact factorTree_11664_5
  · exact factorTree_34992_5
  · exact factorTree_104976_5
  · exact factorTree_314928_5
  · exact factorTree_944784_5
  · exact factorTree_2834352_5

private theorem factorTree_32_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 32 [1, 2, 4, 8, 16, 32] = true := by
  decide +kernel

private theorem factorTree_96_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 96 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96] = true := by
  decide +kernel

private theorem factorTree_480_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 480 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480] = true := by
  decide +kernel

private theorem factorTree_2400_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 2400 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 25, 50, 100, 200, 400, 800, 75, 150, 300, 600, 1200, 2400] = true := by
  decide +kernel

private theorem factorTree_12000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 12000 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 25, 50, 100, 200, 400, 800, 75, 150, 300, 600, 1200, 2400, 125, 250, 500, 1000, 2000, 4000, 375, 750, 1500, 3000, 6000, 12000] = true := by
  decide +kernel

private theorem factorTree_60000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 60000 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 25, 50, 100, 200, 400, 800, 75, 150, 300, 600, 1200, 2400, 125, 250, 500, 1000, 2000, 4000, 375, 750, 1500, 3000, 6000, 12000, 625, 1250, 2500, 5000, 10000, 20000, 1875, 3750, 7500, 15000, 30000, 60000] = true := by
  decide +kernel

private theorem factorTree_300000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 300000 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 25, 50, 100, 200, 400, 800, 75, 150, 300, 600, 1200, 2400, 125, 250, 500, 1000, 2000, 4000, 375, 750, 1500, 3000, 6000, 12000, 625, 1250, 2500, 5000, 10000, 20000, 1875, 3750, 7500, 15000, 30000, 60000, 3125, 6250, 12500, 25000, 50000, 100000, 9375, 18750, 37500, 75000, 150000, 300000] = true := by
  decide +kernel

private theorem factorTree_1500000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1500000 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 25, 50, 100, 200, 400, 800, 75, 150, 300, 600, 1200, 2400, 125, 250, 500, 1000, 2000, 4000, 375, 750, 1500, 3000, 6000, 12000, 625, 1250, 2500, 5000, 10000, 20000, 1875, 3750, 7500, 15000, 30000, 60000, 3125, 6250, 12500, 25000, 50000, 100000, 9375, 18750, 37500, 75000, 150000, 300000, 15625, 31250, 62500, 125000, 250000, 500000, 46875, 93750, 187500, 375000, 750000, 1500000] = true := by
  decide +kernel

private theorem factorTree_96_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 96 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 7 := he
  clear he
  interval_cases e
  · exact factorTree_96_7
  · exact factorTree_480_7
  · exact factorTree_2400_7
  · exact factorTree_12000_7
  · exact factorTree_60000_7
  · exact factorTree_300000_7
  · exact factorTree_1500000_7

private theorem factorTree_288_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 288 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288] = true := by
  decide +kernel

private theorem factorTree_1440_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1440 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440] = true := by
  decide +kernel

private theorem factorTree_7200_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 7200 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440, 25, 50, 100, 200, 400, 800, 75, 150, 300, 600, 1200, 2400, 225, 450, 900, 1800, 3600, 7200] = true := by
  decide +kernel

private theorem factorTree_36000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 36000 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440, 25, 50, 100, 200, 400, 800, 75, 150, 300, 600, 1200, 2400, 225, 450, 900, 1800, 3600, 7200, 125, 250, 500, 1000, 2000, 4000, 375, 750, 1500, 3000, 6000, 12000, 1125, 2250, 4500, 9000, 18000, 36000] = true := by
  decide +kernel

private theorem factorTree_180000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 180000 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440, 25, 50, 100, 200, 400, 800, 75, 150, 300, 600, 1200, 2400, 225, 450, 900, 1800, 3600, 7200, 125, 250, 500, 1000, 2000, 4000, 375, 750, 1500, 3000, 6000, 12000, 1125, 2250, 4500, 9000, 18000, 36000, 625, 1250, 2500, 5000, 10000, 20000, 1875, 3750, 7500, 15000, 30000, 60000, 5625, 11250, 22500, 45000, 90000, 180000] = true := by
  decide +kernel

private theorem factorTree_900000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 900000 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440, 25, 50, 100, 200, 400, 800, 75, 150, 300, 600, 1200, 2400, 225, 450, 900, 1800, 3600, 7200, 125, 250, 500, 1000, 2000, 4000, 375, 750, 1500, 3000, 6000, 12000, 1125, 2250, 4500, 9000, 18000, 36000, 625, 1250, 2500, 5000, 10000, 20000, 1875, 3750, 7500, 15000, 30000, 60000, 5625, 11250, 22500, 45000, 90000, 180000, 3125, 6250, 12500, 25000, 50000, 100000, 9375, 18750, 37500, 75000, 150000, 300000, 28125, 56250, 112500, 225000, 450000, 900000] = true := by
  decide +kernel

private theorem factorTree_288_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 288 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact factorTree_288_7
  · exact factorTree_1440_7
  · exact factorTree_7200_7
  · exact factorTree_36000_7
  · exact factorTree_180000_7
  · exact factorTree_900000_7

private theorem factorTree_864_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 864 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864] = true := by
  decide +kernel

private theorem factorTree_4320_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 4320 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440, 135, 270, 540, 1080, 2160, 4320] = true := by
  decide +kernel

private theorem factorTree_30240_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 30240 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440, 135, 270, 540, 1080, 2160, 4320, 7, 14, 28, 56, 112, 224, 21, 42, 84, 168, 336, 672, 63, 126, 252, 504, 1008, 2016, 189, 378, 756, 1512, 3024, 6048, 35, 70, 140, 280, 560, 1120, 105, 210, 420, 840, 1680, 3360, 315, 630, 1260, 2520, 5040, 10080, 945, 1890, 3780, 7560, 15120, 30240] = true := by
  decide +kernel

private theorem factorTree_211680_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 211680 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440, 135, 270, 540, 1080, 2160, 4320, 7, 14, 28, 56, 112, 224, 21, 42, 84, 168, 336, 672, 63, 126, 252, 504, 1008, 2016, 189, 378, 756, 1512, 3024, 6048, 35, 70, 140, 280, 560, 1120, 105, 210, 420, 840, 1680, 3360, 315, 630, 1260, 2520, 5040, 10080, 945, 1890, 3780, 7560, 15120, 30240, 49, 98, 196, 392, 784, 1568, 147, 294, 588, 1176, 2352, 4704, 441, 882, 1764, 3528, 7056, 14112, 1323, 2646, 5292, 10584, 21168, 42336, 245, 490, 980, 1960, 3920, 7840, 735, 1470, 2940, 5880, 11760, 23520, 2205, 4410, 8820, 17640, 35280, 70560, 6615, 13230, 26460, 52920, 105840, 211680] = true := by
  decide +kernel

private theorem factorTree_1481760_11 :
    checkFactorTree candidates (smallPrimes.drop 4) 1481760 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440, 135, 270, 540, 1080, 2160, 4320, 7, 14, 28, 56, 112, 224, 21, 42, 84, 168, 336, 672, 63, 126, 252, 504, 1008, 2016, 189, 378, 756, 1512, 3024, 6048, 35, 70, 140, 280, 560, 1120, 105, 210, 420, 840, 1680, 3360, 315, 630, 1260, 2520, 5040, 10080, 945, 1890, 3780, 7560, 15120, 30240, 49, 98, 196, 392, 784, 1568, 147, 294, 588, 1176, 2352, 4704, 441, 882, 1764, 3528, 7056, 14112, 1323, 2646, 5292, 10584, 21168, 42336, 245, 490, 980, 1960, 3920, 7840, 735, 1470, 2940, 5880, 11760, 23520, 2205, 4410, 8820, 17640, 35280, 70560, 6615, 13230, 26460, 52920, 105840, 211680, 343, 686, 1372, 2744, 5488, 10976, 1029, 2058, 4116, 8232, 16464, 32928, 3087, 6174, 12348, 24696, 49392, 98784, 9261, 18522, 37044, 74088, 148176, 296352, 1715, 3430, 6860, 13720, 27440, 54880, 5145, 10290, 20580, 41160, 82320, 164640, 15435, 30870, 61740, 123480, 246960, 493920, 46305, 92610, 185220, 370440, 740880, 1481760] = true := by
  decide +kernel

private theorem factorTree_4320_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 4320 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440, 135, 270, 540, 1080, 2160, 4320] = true := by
  refine checkFactorTree_of_children (p := 7) (ps := smallPrimes.drop 4) ?_
  intro e he
  have he' : e < 4 := he
  clear he
  interval_cases e
  · exact factorTree_4320_11
  · exact factorTree_30240_11
  · exact factorTree_211680_11
  · exact factorTree_1481760_11

private theorem factorTree_21600_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 21600 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440, 135, 270, 540, 1080, 2160, 4320, 25, 50, 100, 200, 400, 800, 75, 150, 300, 600, 1200, 2400, 225, 450, 900, 1800, 3600, 7200, 675, 1350, 2700, 5400, 10800, 21600] = true := by
  decide +kernel

private theorem factorTree_108000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 108000 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440, 135, 270, 540, 1080, 2160, 4320, 25, 50, 100, 200, 400, 800, 75, 150, 300, 600, 1200, 2400, 225, 450, 900, 1800, 3600, 7200, 675, 1350, 2700, 5400, 10800, 21600, 125, 250, 500, 1000, 2000, 4000, 375, 750, 1500, 3000, 6000, 12000, 1125, 2250, 4500, 9000, 18000, 36000, 3375, 6750, 13500, 27000, 54000, 108000] = true := by
  decide +kernel

private theorem factorTree_540000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 540000 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440, 135, 270, 540, 1080, 2160, 4320, 25, 50, 100, 200, 400, 800, 75, 150, 300, 600, 1200, 2400, 225, 450, 900, 1800, 3600, 7200, 675, 1350, 2700, 5400, 10800, 21600, 125, 250, 500, 1000, 2000, 4000, 375, 750, 1500, 3000, 6000, 12000, 1125, 2250, 4500, 9000, 18000, 36000, 3375, 6750, 13500, 27000, 54000, 108000, 625, 1250, 2500, 5000, 10000, 20000, 1875, 3750, 7500, 15000, 30000, 60000, 5625, 11250, 22500, 45000, 90000, 180000, 16875, 33750, 67500, 135000, 270000, 540000] = true := by
  decide +kernel

private theorem factorTree_2700000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 2700000 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 5, 10, 20, 40, 80, 160, 15, 30, 60, 120, 240, 480, 45, 90, 180, 360, 720, 1440, 135, 270, 540, 1080, 2160, 4320, 25, 50, 100, 200, 400, 800, 75, 150, 300, 600, 1200, 2400, 225, 450, 900, 1800, 3600, 7200, 675, 1350, 2700, 5400, 10800, 21600, 125, 250, 500, 1000, 2000, 4000, 375, 750, 1500, 3000, 6000, 12000, 1125, 2250, 4500, 9000, 18000, 36000, 3375, 6750, 13500, 27000, 54000, 108000, 625, 1250, 2500, 5000, 10000, 20000, 1875, 3750, 7500, 15000, 30000, 60000, 5625, 11250, 22500, 45000, 90000, 180000, 16875, 33750, 67500, 135000, 270000, 540000, 3125, 6250, 12500, 25000, 50000, 100000, 9375, 18750, 37500, 75000, 150000, 300000, 28125, 56250, 112500, 225000, 450000, 900000, 84375, 168750, 337500, 675000, 1350000, 2700000] = true := by
  decide +kernel

private theorem factorTree_864_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 864 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact factorTree_864_7
  · exact factorTree_4320_7
  · exact factorTree_21600_7
  · exact factorTree_108000_7
  · exact factorTree_540000_7
  · exact factorTree_2700000_7

private theorem factorTree_2592_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 2592 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 81, 162, 324, 648, 1296, 2592] = true := by
  decide +kernel

private theorem factorTree_7776_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 7776 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 81, 162, 324, 648, 1296, 2592, 243, 486, 972, 1944, 3888, 7776] = true := by
  decide +kernel

private theorem factorTree_23328_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 23328 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 81, 162, 324, 648, 1296, 2592, 243, 486, 972, 1944, 3888, 7776, 729, 1458, 2916, 5832, 11664, 23328] = true := by
  decide +kernel

private theorem factorTree_69984_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 69984 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 81, 162, 324, 648, 1296, 2592, 243, 486, 972, 1944, 3888, 7776, 729, 1458, 2916, 5832, 11664, 23328, 2187, 4374, 8748, 17496, 34992, 69984] = true := by
  decide +kernel

private theorem factorTree_209952_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 209952 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 81, 162, 324, 648, 1296, 2592, 243, 486, 972, 1944, 3888, 7776, 729, 1458, 2916, 5832, 11664, 23328, 2187, 4374, 8748, 17496, 34992, 69984, 6561, 13122, 26244, 52488, 104976, 209952] = true := by
  decide +kernel

private theorem factorTree_629856_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 629856 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 81, 162, 324, 648, 1296, 2592, 243, 486, 972, 1944, 3888, 7776, 729, 1458, 2916, 5832, 11664, 23328, 2187, 4374, 8748, 17496, 34992, 69984, 6561, 13122, 26244, 52488, 104976, 209952, 19683, 39366, 78732, 157464, 314928, 629856] = true := by
  decide +kernel

private theorem factorTree_1889568_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1889568 [1, 2, 4, 8, 16, 32, 3, 6, 12, 24, 48, 96, 9, 18, 36, 72, 144, 288, 27, 54, 108, 216, 432, 864, 81, 162, 324, 648, 1296, 2592, 243, 486, 972, 1944, 3888, 7776, 729, 1458, 2916, 5832, 11664, 23328, 2187, 4374, 8748, 17496, 34992, 69984, 6561, 13122, 26244, 52488, 104976, 209952, 19683, 39366, 78732, 157464, 314928, 629856, 59049, 118098, 236196, 472392, 944784, 1889568] = true := by
  decide +kernel

private theorem factorTree_32_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 32 [1, 2, 4, 8, 16, 32] = true := by
  refine checkFactorTree_of_children (p := 3) (ps := smallPrimes.drop 2) ?_
  intro e he
  have he' : e < 11 := he
  clear he
  interval_cases e
  · exact factorTree_32_5
  · exact factorTree_96_5
  · exact factorTree_288_5
  · exact factorTree_864_5
  · exact factorTree_2592_5
  · exact factorTree_7776_5
  · exact factorTree_23328_5
  · exact factorTree_69984_5
  · exact factorTree_209952_5
  · exact factorTree_629856_5
  · exact factorTree_1889568_5

private theorem factorTree_64_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 64 [1, 2, 4, 8, 16, 32, 64] = true := by
  decide +kernel

private theorem factorTree_192_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 192 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192] = true := by
  decide +kernel

private theorem factorTree_960_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 960 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960] = true := by
  decide +kernel

private theorem factorTree_4800_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 4800 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 25, 50, 100, 200, 400, 800, 1600, 75, 150, 300, 600, 1200, 2400, 4800] = true := by
  decide +kernel

private theorem factorTree_24000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 24000 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 25, 50, 100, 200, 400, 800, 1600, 75, 150, 300, 600, 1200, 2400, 4800, 125, 250, 500, 1000, 2000, 4000, 8000, 375, 750, 1500, 3000, 6000, 12000, 24000] = true := by
  decide +kernel

private theorem factorTree_120000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 120000 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 25, 50, 100, 200, 400, 800, 1600, 75, 150, 300, 600, 1200, 2400, 4800, 125, 250, 500, 1000, 2000, 4000, 8000, 375, 750, 1500, 3000, 6000, 12000, 24000, 625, 1250, 2500, 5000, 10000, 20000, 40000, 1875, 3750, 7500, 15000, 30000, 60000, 120000] = true := by
  decide +kernel

private theorem factorTree_600000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 600000 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 25, 50, 100, 200, 400, 800, 1600, 75, 150, 300, 600, 1200, 2400, 4800, 125, 250, 500, 1000, 2000, 4000, 8000, 375, 750, 1500, 3000, 6000, 12000, 24000, 625, 1250, 2500, 5000, 10000, 20000, 40000, 1875, 3750, 7500, 15000, 30000, 60000, 120000, 3125, 6250, 12500, 25000, 50000, 100000, 200000, 9375, 18750, 37500, 75000, 150000, 300000, 600000] = true := by
  decide +kernel

private theorem factorTree_3000000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 3000000 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 25, 50, 100, 200, 400, 800, 1600, 75, 150, 300, 600, 1200, 2400, 4800, 125, 250, 500, 1000, 2000, 4000, 8000, 375, 750, 1500, 3000, 6000, 12000, 24000, 625, 1250, 2500, 5000, 10000, 20000, 40000, 1875, 3750, 7500, 15000, 30000, 60000, 120000, 3125, 6250, 12500, 25000, 50000, 100000, 200000, 9375, 18750, 37500, 75000, 150000, 300000, 600000, 15625, 31250, 62500, 125000, 250000, 500000, 1000000, 46875, 93750, 187500, 375000, 750000, 1500000, 3000000] = true := by
  decide +kernel

private theorem factorTree_192_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 192 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 7 := he
  clear he
  interval_cases e
  · exact factorTree_192_7
  · exact factorTree_960_7
  · exact factorTree_4800_7
  · exact factorTree_24000_7
  · exact factorTree_120000_7
  · exact factorTree_600000_7
  · exact factorTree_3000000_7

private theorem factorTree_576_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 576 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576] = true := by
  decide +kernel

private theorem factorTree_2880_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 2880 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 45, 90, 180, 360, 720, 1440, 2880] = true := by
  decide +kernel

private theorem factorTree_14400_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 14400 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 45, 90, 180, 360, 720, 1440, 2880, 25, 50, 100, 200, 400, 800, 1600, 75, 150, 300, 600, 1200, 2400, 4800, 225, 450, 900, 1800, 3600, 7200, 14400] = true := by
  decide +kernel

private theorem factorTree_72000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 72000 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 45, 90, 180, 360, 720, 1440, 2880, 25, 50, 100, 200, 400, 800, 1600, 75, 150, 300, 600, 1200, 2400, 4800, 225, 450, 900, 1800, 3600, 7200, 14400, 125, 250, 500, 1000, 2000, 4000, 8000, 375, 750, 1500, 3000, 6000, 12000, 24000, 1125, 2250, 4500, 9000, 18000, 36000, 72000] = true := by
  decide +kernel

private theorem factorTree_360000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 360000 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 45, 90, 180, 360, 720, 1440, 2880, 25, 50, 100, 200, 400, 800, 1600, 75, 150, 300, 600, 1200, 2400, 4800, 225, 450, 900, 1800, 3600, 7200, 14400, 125, 250, 500, 1000, 2000, 4000, 8000, 375, 750, 1500, 3000, 6000, 12000, 24000, 1125, 2250, 4500, 9000, 18000, 36000, 72000, 625, 1250, 2500, 5000, 10000, 20000, 40000, 1875, 3750, 7500, 15000, 30000, 60000, 120000, 5625, 11250, 22500, 45000, 90000, 180000, 360000] = true := by
  decide +kernel

private theorem factorTree_1800000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1800000 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 45, 90, 180, 360, 720, 1440, 2880, 25, 50, 100, 200, 400, 800, 1600, 75, 150, 300, 600, 1200, 2400, 4800, 225, 450, 900, 1800, 3600, 7200, 14400, 125, 250, 500, 1000, 2000, 4000, 8000, 375, 750, 1500, 3000, 6000, 12000, 24000, 1125, 2250, 4500, 9000, 18000, 36000, 72000, 625, 1250, 2500, 5000, 10000, 20000, 40000, 1875, 3750, 7500, 15000, 30000, 60000, 120000, 5625, 11250, 22500, 45000, 90000, 180000, 360000, 3125, 6250, 12500, 25000, 50000, 100000, 200000, 9375, 18750, 37500, 75000, 150000, 300000, 600000, 28125, 56250, 112500, 225000, 450000, 900000, 1800000] = true := by
  decide +kernel

private theorem factorTree_576_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 576 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact factorTree_576_7
  · exact factorTree_2880_7
  · exact factorTree_14400_7
  · exact factorTree_72000_7
  · exact factorTree_360000_7
  · exact factorTree_1800000_7

private theorem factorTree_1728_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1728 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 27, 54, 108, 216, 432, 864, 1728] = true := by
  decide +kernel

private theorem factorTree_8640_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 8640 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 27, 54, 108, 216, 432, 864, 1728, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 45, 90, 180, 360, 720, 1440, 2880, 135, 270, 540, 1080, 2160, 4320, 8640] = true := by
  decide +kernel

private theorem factorTree_43200_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 43200 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 27, 54, 108, 216, 432, 864, 1728, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 45, 90, 180, 360, 720, 1440, 2880, 135, 270, 540, 1080, 2160, 4320, 8640, 25, 50, 100, 200, 400, 800, 1600, 75, 150, 300, 600, 1200, 2400, 4800, 225, 450, 900, 1800, 3600, 7200, 14400, 675, 1350, 2700, 5400, 10800, 21600, 43200] = true := by
  decide +kernel

private theorem factorTree_216000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 216000 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 27, 54, 108, 216, 432, 864, 1728, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 45, 90, 180, 360, 720, 1440, 2880, 135, 270, 540, 1080, 2160, 4320, 8640, 25, 50, 100, 200, 400, 800, 1600, 75, 150, 300, 600, 1200, 2400, 4800, 225, 450, 900, 1800, 3600, 7200, 14400, 675, 1350, 2700, 5400, 10800, 21600, 43200, 125, 250, 500, 1000, 2000, 4000, 8000, 375, 750, 1500, 3000, 6000, 12000, 24000, 1125, 2250, 4500, 9000, 18000, 36000, 72000, 3375, 6750, 13500, 27000, 54000, 108000, 216000] = true := by
  decide +kernel

private theorem factorTree_1080000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1080000 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 27, 54, 108, 216, 432, 864, 1728, 5, 10, 20, 40, 80, 160, 320, 15, 30, 60, 120, 240, 480, 960, 45, 90, 180, 360, 720, 1440, 2880, 135, 270, 540, 1080, 2160, 4320, 8640, 25, 50, 100, 200, 400, 800, 1600, 75, 150, 300, 600, 1200, 2400, 4800, 225, 450, 900, 1800, 3600, 7200, 14400, 675, 1350, 2700, 5400, 10800, 21600, 43200, 125, 250, 500, 1000, 2000, 4000, 8000, 375, 750, 1500, 3000, 6000, 12000, 24000, 1125, 2250, 4500, 9000, 18000, 36000, 72000, 3375, 6750, 13500, 27000, 54000, 108000, 216000, 625, 1250, 2500, 5000, 10000, 20000, 40000, 1875, 3750, 7500, 15000, 30000, 60000, 120000, 5625, 11250, 22500, 45000, 90000, 180000, 360000, 16875, 33750, 67500, 135000, 270000, 540000, 1080000] = true := by
  decide +kernel

private theorem factorTree_1728_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1728 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 27, 54, 108, 216, 432, 864, 1728] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 5 := he
  clear he
  interval_cases e
  · exact factorTree_1728_7
  · exact factorTree_8640_7
  · exact factorTree_43200_7
  · exact factorTree_216000_7
  · exact factorTree_1080000_7

private theorem factorTree_5184_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 5184 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 27, 54, 108, 216, 432, 864, 1728, 81, 162, 324, 648, 1296, 2592, 5184] = true := by
  decide +kernel

private theorem factorTree_15552_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 15552 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 27, 54, 108, 216, 432, 864, 1728, 81, 162, 324, 648, 1296, 2592, 5184, 243, 486, 972, 1944, 3888, 7776, 15552] = true := by
  decide +kernel

private theorem factorTree_46656_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 46656 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 27, 54, 108, 216, 432, 864, 1728, 81, 162, 324, 648, 1296, 2592, 5184, 243, 486, 972, 1944, 3888, 7776, 15552, 729, 1458, 2916, 5832, 11664, 23328, 46656] = true := by
  decide +kernel

private theorem factorTree_139968_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 139968 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 27, 54, 108, 216, 432, 864, 1728, 81, 162, 324, 648, 1296, 2592, 5184, 243, 486, 972, 1944, 3888, 7776, 15552, 729, 1458, 2916, 5832, 11664, 23328, 46656, 2187, 4374, 8748, 17496, 34992, 69984, 139968] = true := by
  decide +kernel

private theorem factorTree_419904_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 419904 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 27, 54, 108, 216, 432, 864, 1728, 81, 162, 324, 648, 1296, 2592, 5184, 243, 486, 972, 1944, 3888, 7776, 15552, 729, 1458, 2916, 5832, 11664, 23328, 46656, 2187, 4374, 8748, 17496, 34992, 69984, 139968, 6561, 13122, 26244, 52488, 104976, 209952, 419904] = true := by
  decide +kernel

private theorem factorTree_1259712_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1259712 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 27, 54, 108, 216, 432, 864, 1728, 81, 162, 324, 648, 1296, 2592, 5184, 243, 486, 972, 1944, 3888, 7776, 15552, 729, 1458, 2916, 5832, 11664, 23328, 46656, 2187, 4374, 8748, 17496, 34992, 69984, 139968, 6561, 13122, 26244, 52488, 104976, 209952, 419904, 19683, 39366, 78732, 157464, 314928, 629856, 1259712] = true := by
  decide +kernel

private theorem factorTree_3779136_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 3779136 [1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96, 192, 9, 18, 36, 72, 144, 288, 576, 27, 54, 108, 216, 432, 864, 1728, 81, 162, 324, 648, 1296, 2592, 5184, 243, 486, 972, 1944, 3888, 7776, 15552, 729, 1458, 2916, 5832, 11664, 23328, 46656, 2187, 4374, 8748, 17496, 34992, 69984, 139968, 6561, 13122, 26244, 52488, 104976, 209952, 419904, 19683, 39366, 78732, 157464, 314928, 629856, 1259712, 59049, 118098, 236196, 472392, 944784, 1889568, 3779136] = true := by
  decide +kernel

private theorem factorTree_64_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 64 [1, 2, 4, 8, 16, 32, 64] = true := by
  refine checkFactorTree_of_children (p := 3) (ps := smallPrimes.drop 2) ?_
  intro e he
  have he' : e < 11 := he
  clear he
  interval_cases e
  · exact factorTree_64_5
  · exact factorTree_192_5
  · exact factorTree_576_5
  · exact factorTree_1728_5
  · exact factorTree_5184_5
  · exact factorTree_15552_5
  · exact factorTree_46656_5
  · exact factorTree_139968_5
  · exact factorTree_419904_5
  · exact factorTree_1259712_5
  · exact factorTree_3779136_5

private theorem factorTree_128_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 128 [1, 2, 4, 8, 16, 32, 64, 128] = true := by
  decide +kernel

private theorem factorTree_384_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 384 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384] = true := by
  decide +kernel

private theorem factorTree_1152_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 1152 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152] = true := by
  decide +kernel

private theorem factorTree_5760_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 5760 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152, 5, 10, 20, 40, 80, 160, 320, 640, 15, 30, 60, 120, 240, 480, 960, 1920, 45, 90, 180, 360, 720, 1440, 2880, 5760] = true := by
  decide +kernel

private theorem factorTree_28800_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 28800 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152, 5, 10, 20, 40, 80, 160, 320, 640, 15, 30, 60, 120, 240, 480, 960, 1920, 45, 90, 180, 360, 720, 1440, 2880, 5760, 25, 50, 100, 200, 400, 800, 1600, 3200, 75, 150, 300, 600, 1200, 2400, 4800, 9600, 225, 450, 900, 1800, 3600, 7200, 14400, 28800] = true := by
  decide +kernel

private theorem factorTree_144000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 144000 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152, 5, 10, 20, 40, 80, 160, 320, 640, 15, 30, 60, 120, 240, 480, 960, 1920, 45, 90, 180, 360, 720, 1440, 2880, 5760, 25, 50, 100, 200, 400, 800, 1600, 3200, 75, 150, 300, 600, 1200, 2400, 4800, 9600, 225, 450, 900, 1800, 3600, 7200, 14400, 28800, 125, 250, 500, 1000, 2000, 4000, 8000, 16000, 375, 750, 1500, 3000, 6000, 12000, 24000, 48000, 1125, 2250, 4500, 9000, 18000, 36000, 72000, 144000] = true := by
  decide +kernel

private theorem factorTree_720000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 720000 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152, 5, 10, 20, 40, 80, 160, 320, 640, 15, 30, 60, 120, 240, 480, 960, 1920, 45, 90, 180, 360, 720, 1440, 2880, 5760, 25, 50, 100, 200, 400, 800, 1600, 3200, 75, 150, 300, 600, 1200, 2400, 4800, 9600, 225, 450, 900, 1800, 3600, 7200, 14400, 28800, 125, 250, 500, 1000, 2000, 4000, 8000, 16000, 375, 750, 1500, 3000, 6000, 12000, 24000, 48000, 1125, 2250, 4500, 9000, 18000, 36000, 72000, 144000, 625, 1250, 2500, 5000, 10000, 20000, 40000, 80000, 1875, 3750, 7500, 15000, 30000, 60000, 120000, 240000, 5625, 11250, 22500, 45000, 90000, 180000, 360000, 720000] = true := by
  decide +kernel

private theorem factorTree_3600000_7 :
    checkFactorTree candidates (smallPrimes.drop 3) 3600000 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152, 5, 10, 20, 40, 80, 160, 320, 640, 15, 30, 60, 120, 240, 480, 960, 1920, 45, 90, 180, 360, 720, 1440, 2880, 5760, 25, 50, 100, 200, 400, 800, 1600, 3200, 75, 150, 300, 600, 1200, 2400, 4800, 9600, 225, 450, 900, 1800, 3600, 7200, 14400, 28800, 125, 250, 500, 1000, 2000, 4000, 8000, 16000, 375, 750, 1500, 3000, 6000, 12000, 24000, 48000, 1125, 2250, 4500, 9000, 18000, 36000, 72000, 144000, 625, 1250, 2500, 5000, 10000, 20000, 40000, 80000, 1875, 3750, 7500, 15000, 30000, 60000, 120000, 240000, 5625, 11250, 22500, 45000, 90000, 180000, 360000, 720000, 3125, 6250, 12500, 25000, 50000, 100000, 200000, 400000, 9375, 18750, 37500, 75000, 150000, 300000, 600000, 1200000, 28125, 56250, 112500, 225000, 450000, 900000, 1800000, 3600000] = true := by
  decide +kernel

private theorem factorTree_1152_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1152 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152] = true := by
  refine checkFactorTree_of_children (p := 5) (ps := smallPrimes.drop 3) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact factorTree_1152_7
  · exact factorTree_5760_7
  · exact factorTree_28800_7
  · exact factorTree_144000_7
  · exact factorTree_720000_7
  · exact factorTree_3600000_7

private theorem factorTree_3456_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 3456 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152, 27, 54, 108, 216, 432, 864, 1728, 3456] = true := by
  decide +kernel

private theorem factorTree_10368_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 10368 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152, 27, 54, 108, 216, 432, 864, 1728, 3456, 81, 162, 324, 648, 1296, 2592, 5184, 10368] = true := by
  decide +kernel

private theorem factorTree_31104_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 31104 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152, 27, 54, 108, 216, 432, 864, 1728, 3456, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 243, 486, 972, 1944, 3888, 7776, 15552, 31104] = true := by
  decide +kernel

private theorem factorTree_93312_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 93312 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152, 27, 54, 108, 216, 432, 864, 1728, 3456, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312] = true := by
  decide +kernel

private theorem factorTree_279936_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 279936 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152, 27, 54, 108, 216, 432, 864, 1728, 3456, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 2187, 4374, 8748, 17496, 34992, 69984, 139968, 279936] = true := by
  decide +kernel

private theorem factorTree_839808_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 839808 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152, 27, 54, 108, 216, 432, 864, 1728, 3456, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 2187, 4374, 8748, 17496, 34992, 69984, 139968, 279936, 6561, 13122, 26244, 52488, 104976, 209952, 419904, 839808] = true := by
  decide +kernel

private theorem factorTree_2519424_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 2519424 [1, 2, 4, 8, 16, 32, 64, 128, 3, 6, 12, 24, 48, 96, 192, 384, 9, 18, 36, 72, 144, 288, 576, 1152, 27, 54, 108, 216, 432, 864, 1728, 3456, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 2187, 4374, 8748, 17496, 34992, 69984, 139968, 279936, 6561, 13122, 26244, 52488, 104976, 209952, 419904, 839808, 19683, 39366, 78732, 157464, 314928, 629856, 1259712, 2519424] = true := by
  decide +kernel

private theorem factorTree_128_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 128 [1, 2, 4, 8, 16, 32, 64, 128] = true := by
  refine checkFactorTree_of_children (p := 3) (ps := smallPrimes.drop 2) ?_
  intro e he
  have he' : e < 10 := he
  clear he
  interval_cases e
  · exact factorTree_128_5
  · exact factorTree_384_5
  · exact factorTree_1152_5
  · exact factorTree_3456_5
  · exact factorTree_10368_5
  · exact factorTree_31104_5
  · exact factorTree_93312_5
  · exact factorTree_279936_5
  · exact factorTree_839808_5
  · exact factorTree_2519424_5

private theorem factorTree_256_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 256 [1, 2, 4, 8, 16, 32, 64, 128, 256] = true := by
  decide +kernel

private theorem factorTree_768_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 768 [1, 2, 4, 8, 16, 32, 64, 128, 256, 3, 6, 12, 24, 48, 96, 192, 384, 768] = true := by
  decide +kernel

private theorem factorTree_2304_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 2304 [1, 2, 4, 8, 16, 32, 64, 128, 256, 3, 6, 12, 24, 48, 96, 192, 384, 768, 9, 18, 36, 72, 144, 288, 576, 1152, 2304] = true := by
  decide +kernel

private theorem factorTree_6912_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 6912 [1, 2, 4, 8, 16, 32, 64, 128, 256, 3, 6, 12, 24, 48, 96, 192, 384, 768, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912] = true := by
  decide +kernel

private theorem factorTree_20736_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 20736 [1, 2, 4, 8, 16, 32, 64, 128, 256, 3, 6, 12, 24, 48, 96, 192, 384, 768, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736] = true := by
  decide +kernel

private theorem factorTree_62208_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 62208 [1, 2, 4, 8, 16, 32, 64, 128, 256, 3, 6, 12, 24, 48, 96, 192, 384, 768, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208] = true := by
  decide +kernel

private theorem factorTree_186624_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 186624 [1, 2, 4, 8, 16, 32, 64, 128, 256, 3, 6, 12, 24, 48, 96, 192, 384, 768, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 186624] = true := by
  decide +kernel

private theorem factorTree_559872_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 559872 [1, 2, 4, 8, 16, 32, 64, 128, 256, 3, 6, 12, 24, 48, 96, 192, 384, 768, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 186624, 2187, 4374, 8748, 17496, 34992, 69984, 139968, 279936, 559872] = true := by
  decide +kernel

private theorem factorTree_1679616_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1679616 [1, 2, 4, 8, 16, 32, 64, 128, 256, 3, 6, 12, 24, 48, 96, 192, 384, 768, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 186624, 2187, 4374, 8748, 17496, 34992, 69984, 139968, 279936, 559872, 6561, 13122, 26244, 52488, 104976, 209952, 419904, 839808, 1679616] = true := by
  decide +kernel

private theorem factorTree_256_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 256 [1, 2, 4, 8, 16, 32, 64, 128, 256] = true := by
  refine checkFactorTree_of_children (p := 3) (ps := smallPrimes.drop 2) ?_
  intro e he
  have he' : e < 9 := he
  clear he
  interval_cases e
  · exact factorTree_256_5
  · exact factorTree_768_5
  · exact factorTree_2304_5
  · exact factorTree_6912_5
  · exact factorTree_20736_5
  · exact factorTree_62208_5
  · exact factorTree_186624_5
  · exact factorTree_559872_5
  · exact factorTree_1679616_5

private theorem factorTree_512_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 512 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] = true := by
  decide +kernel

private theorem factorTree_1536_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1536 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] = true := by
  decide +kernel

private theorem factorTree_4608_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 4608 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608] = true := by
  decide +kernel

private theorem factorTree_13824_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 13824 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824] = true := by
  decide +kernel

private theorem factorTree_41472_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 41472 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472] = true := by
  decide +kernel

private theorem factorTree_124416_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 124416 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 124416] = true := by
  decide +kernel

private theorem factorTree_373248_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 373248 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 124416, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 186624, 373248] = true := by
  decide +kernel

private theorem factorTree_1119744_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 1119744 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 124416, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 186624, 373248, 2187, 4374, 8748, 17496, 34992, 69984, 139968, 279936, 559872, 1119744] = true := by
  decide +kernel

private theorem factorTree_3359232_5 :
    checkFactorTree candidates (smallPrimes.drop 2) 3359232 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 124416, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 186624, 373248, 2187, 4374, 8748, 17496, 34992, 69984, 139968, 279936, 559872, 1119744, 6561, 13122, 26244, 52488, 104976, 209952, 419904, 839808, 1679616, 3359232] = true := by
  decide +kernel

private theorem factorTree_512_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 512 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] = true := by
  refine checkFactorTree_of_children (p := 3) (ps := smallPrimes.drop 2) ?_
  intro e he
  have he' : e < 9 := he
  clear he
  interval_cases e
  · exact factorTree_512_5
  · exact factorTree_1536_5
  · exact factorTree_4608_5
  · exact factorTree_13824_5
  · exact factorTree_41472_5
  · exact factorTree_124416_5
  · exact factorTree_373248_5
  · exact factorTree_1119744_5
  · exact factorTree_3359232_5

private theorem factorTree_1024_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 1024 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] = true := by
  decide +kernel

private theorem factorTree_2048_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 2048 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] = true := by
  decide +kernel

private theorem factorTree_4096_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 4096 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] = true := by
  decide +kernel

private theorem factorTree_8192_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 8192 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192] = true := by
  decide +kernel

private theorem factorTree_16384_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 16384 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384] = true := by
  decide +kernel

private theorem factorTree_32768_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 32768 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768] = true := by
  decide +kernel

private theorem factorTree_65536_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 65536 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] = true := by
  decide +kernel

private theorem factorTree_131072_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 131072 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072] = true := by
  decide +kernel

private theorem factorTree_262144_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 262144 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144] = true := by
  decide +kernel

private theorem factorTree_524288_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 524288 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288] = true := by
  decide +kernel

private theorem factorTree_1048576_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 1048576 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576] = true := by
  decide +kernel

private theorem factorTree_2097152_3 :
    checkFactorTree candidates (smallPrimes.drop 1) 2097152 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152] = true := by
  decide +kernel

private theorem factorTree_1_2 :
    checkFactorTree candidates (smallPrimes.drop 0) 1 [1] = true := by
  refine checkFactorTree_of_children (p := 2) (ps := smallPrimes.drop 1) ?_
  intro e he
  have he' : e < 22 := he
  clear he
  interval_cases e
  · exact factorTree_1_3
  · exact factorTree_2_3
  · exact factorTree_4_3
  · exact factorTree_8_3
  · exact factorTree_16_3
  · exact factorTree_32_3
  · exact factorTree_64_3
  · exact factorTree_128_3
  · exact factorTree_256_3
  · exact factorTree_512_3
  · exact factorTree_1024_3
  · exact factorTree_2048_3
  · exact factorTree_4096_3
  · exact factorTree_8192_3
  · exact factorTree_16384_3
  · exact factorTree_32768_3
  · exact factorTree_65536_3
  · exact factorTree_131072_3
  · exact factorTree_262144_3
  · exact factorTree_524288_3
  · exact factorTree_1048576_3
  · exact factorTree_2097152_3

theorem candidates_reciprocal_certificate :
    checkFactorTree candidates smallPrimes 1 [1] = true :=
  factorTree_1_2

/-- LEAF: the reciprocal test step of the forum thread 273 search, every lcm below 8000000 outside the
candidate list fails the reciprocal test. Class MEDIUM, a finite but large computation over 8000000 values,
true by the sieve run recorded in the file header. -/
theorem leaf_recip_lt_one (L : ℕ) (hL : L < 8000000) (hC : L ∉ candidates) :
    (∑ d ∈ (Nat.divisors L).filter (fun d => (d + 1).Prime ∧ 4 ≤ d), (1 : ℚ) / d) < 1 := by
  by_cases hzero : L = 0
  · simp [hzero]
  by_cases heven : 2 ∣ L
  · obtain ⟨n, rfl⟩ := heven
    exact ReciprocalCertificate.reciprocal_double_lt_one_of_check
      candidates_reciprocal_certificate (by omega) (by omega) hC
  · rw [ReciprocalCertificate.reciprocal_zero_of_odd heven]
    norm_num

end LeanLab.OpenProblems.Feed1122DecompJ1235Split
