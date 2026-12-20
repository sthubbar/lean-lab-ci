import LeanLab.LiuWang2002.GapBounds352
import LeanLab.LiuWang2002.GapLate352
import LeanLab.LiuWang2002.Decomp352a

set_option Elab.async false

/-!
Supply split of the middle theta leaf in Decomp345c.
Schoenfeld 1976 page 356, displays 9.2, 9.3 and the following proof.
The table values are on page 358.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.LiuWang2002.Task352
open Real

/-! Private helpers for the middle psi bound. The numeric certificate below
extends the kernel-checked segmented sieve chain of Task664 from 99999999 to
133030143, then combines it with the already proved theta transfer and the
Costa-Pereira inequality. -/

private lemma theta_primorial_lt (n : ℕ) (hn : 1000000 < n) (hn' : n ≤ 100000000) :
    Chebyshev.theta (n : ℝ) < 1.00064 * (n : ℝ) := by
  have hcert := primorial_block_c n hn hn'
  have hc : (primorial n : ℝ) * 25 ^ n < (68 : ℝ) ^ n := by exact_mod_cast hcert
  have hp : (primorial n : ℝ) < (68 / 25 : ℝ) ^ n := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact hc
  have hbase : (68 / 25 : ℝ) < exp 1.00064 := by
    have he : (2.7182818283 : ℝ) < exp 1 := Real.exp_one_gt_d9
    have hx : (1.00064 : ℝ) ≤ exp 0.00064 := by
      have h := Real.add_one_le_exp (0.00064 : ℝ)
      norm_num at h ⊢
      linarith
    have hmul : (2.7182818283 : ℝ) * (1.00064 : ℝ) < exp 1 * exp 0.00064 := by
      nlinarith [exp_pos (0.00064 : ℝ)]
    rw [show (1.00064 : ℝ) = 1 + 0.00064 by norm_num, exp_add]
    norm_num at hmul ⊢
    linarith
  have hb := pow_lt_pow_left₀ hbase (by norm_num : (0 : ℝ) ≤ 68 / 25) (by omega : n ≠ 0)
  have hh : (primorial n : ℝ) < exp (1.00064 * n) := by
    calc (primorial n : ℝ) < (68 / 25 : ℝ) ^ n := hp
      _ < (exp 1.00064) ^ n := hb
      _ = exp (1.00064 * n) := by rw [mul_comm, exp_nat_mul]
  rw [Chebyshev.theta_eq_log_primorial (n : ℝ)]
  simp only [Nat.floor_natCast]
  exact (log_lt_iff_lt_exp (by exact_mod_cast primorial_pos n)).mpr hh

private theorem hi_0 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 99999998 ≤ (1845854962074572593069972542 : ℝ) := by
  have hθ := theta_primorial_lt 99999998 (by norm_num) (by norm_num)
  change (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Chebyshev.theta ((99999998 : ℕ) : ℝ) ≤ (1845854962074572593069972542 : ℝ)
  have hQ : (0 : ℝ) < LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q := by unfold LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q; positivity
  have h1 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Chebyshev.theta ((99999998 : ℕ) : ℝ) <
      (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (1.00064 * (99999998 : ℝ)) := mul_lt_mul_of_pos_left hθ hQ
  have h2 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (1.00064 * (99999998 : ℝ)) ≤ (1845854962074572593069972542 : ℝ) := by
    unfold LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q
    norm_num
  exact le_of_lt (h1.trans_le h2)

private theorem st_0 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 99999999 128 2048 1845854962074572593069972542 = some 1855524041956260019213607991 := by decide +kernel
private theorem st_1 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 100524287 128 2048 1855524041956260019213607991 = some 1865185667225149092195185120 := by decide +kernel
private theorem st_2 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 101048575 128 2048 1865185667225149092195185120 = some 1874871769734477654864869098 := by decide +kernel
private theorem st_3 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 101572863 128 2048 1874871769734477654864869098 = some 1884553786381680557045252380 := by decide +kernel
private theorem st_4 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 102097151 128 2048 1884553786381680557045252380 = some 1894264692752532985728359765 := by decide +kernel
private theorem st_5 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 102621439 128 2048 1894264692752532985728359765 = some 1903918052059998258047881669 := by decide +kernel
private theorem st_6 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 103145727 128 2048 1903918052059998258047881669 = some 1913572707109965652094869340 := by decide +kernel
private theorem st_7 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 103670015 128 2048 1913572707109965652094869340 = some 1923278703840046704037839217 := by decide +kernel
private theorem st_8 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 104194303 128 2048 1923278703840046704037839217 = some 1932962476828532159218482460 := by decide +kernel
private theorem st_9 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 104718591 128 2048 1932962476828532159218482460 = some 1942641727593399131520460102 := by decide +kernel
private theorem st_10 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 105242879 128 2048 1942641727593399131520460102 = some 1952290191195030372318230626 := by decide +kernel
private theorem st_11 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 105767167 128 2048 1952290191195030372318230626 = some 1961929649946535352678788121 := by decide +kernel
private theorem st_12 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 106291455 128 2048 1961929649946535352678788121 = some 1971607140709270725518368906 := by decide +kernel
private theorem st_13 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 106815743 128 2048 1971607140709270725518368906 = some 1981320972931590250668224908 := by decide +kernel
private theorem st_14 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 107340031 128 2048 1981320972931590250668224908 = some 1991000866572730449678782268 := by decide +kernel
private theorem st_15 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 107864319 128 2048 1991000866572730449678782268 = some 2000682967727036084600595454 := by decide +kernel
private theorem st_16 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 108388607 128 2048 2000682967727036084600595454 = some 2010365882921987626203099116 := by decide +kernel
private theorem st_17 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 108912895 128 2048 2010365882921987626203099116 = some 2020056786116291717934523858 := by decide +kernel
private theorem st_18 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 109437183 128 2048 2020056786116291717934523858 = some 2029747123181445731172281290 := by decide +kernel
private theorem st_19 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 109961471 128 2048 2029747123181445731172281290 = some 2039395203778080555051491779 := by decide +kernel
private theorem st_20 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 110485759 128 2048 2039395203778080555051491779 = some 2049064896208563263940867835 := by decide +kernel
private theorem st_21 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 111010047 128 2048 2049064896208563263940867835 = some 2058704582222267087632058297 := by decide +kernel
private theorem st_22 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 111534335 128 2048 2058704582222267087632058297 = some 2068365860292963116966734422 := by decide +kernel
private theorem st_23 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 112058623 128 2048 2068365860292963116966734422 = some 2078047351804136920776904427 := by decide +kernel
private theorem st_24 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 112582911 128 2048 2078047351804136920776904427 = some 2087746673197982486392729999 := by decide +kernel
private theorem st_25 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 113107199 128 2048 2087746673197982486392729999 = some 2097386491897507175674712024 := by decide +kernel
private theorem st_26 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 113631487 128 2048 2097386491897507175674712024 = some 2107023579361845651970329585 := by decide +kernel
private theorem st_27 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 114155775 128 2048 2107023579361845651970329585 = some 2116690434218326662511282605 := by decide +kernel
private theorem st_28 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 114680063 128 2048 2116690434218326662511282605 = some 2126348032703923322687940429 := by decide +kernel
private theorem st_29 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 115204351 128 2048 2126348032703923322687940429 = some 2136007656071894765283353845 := by decide +kernel
private theorem st_30 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 115728639 128 2048 2136007656071894765283353845 = some 2145708684090822345490102494 := by decide +kernel
private theorem st_31 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 116252927 128 2048 2145708684090822345490102494 = some 2155387741128025555661041350 := by decide +kernel
private theorem st_32 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 116777215 128 2048 2155387741128025555661041350 = some 2165055776007604406045211057 := by decide +kernel
private theorem st_33 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 117301503 128 2048 2165055776007604406045211057 = some 2174727852798808419956988502 := by decide +kernel
private theorem st_34 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 117825791 128 2048 2174727852798808419956988502 = some 2184375839944615995213182350 := by decide +kernel
private theorem st_35 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 118350079 128 2048 2184375839944615995213182350 = some 2194042243055160161740827635 := by decide +kernel
private theorem st_36 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 118874367 128 2048 2194042243055160161740827635 = some 2203659489966683805643255182 := by decide +kernel
private theorem st_37 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 119398655 128 2048 2203659489966683805643255182 = some 2213339393110741578306368818 := by decide +kernel
private theorem st_38 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 119922943 128 2048 2213339393110741578306368818 = some 2223020193290458657363226285 := by decide +kernel
private theorem st_39 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 120447231 128 2048 2223020193290458657363226285 = some 2232645249830262118197784760 := by decide +kernel
private theorem st_40 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 120971519 128 2048 2232645249830262118197784760 = some 2242351173275725081659011184 := by decide +kernel
private theorem st_41 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 121495807 128 2048 2242351173275725081659011184 = some 2252019857709517542954282537 := by decide +kernel
private theorem st_42 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 122020095 128 2048 2252019857709517542954282537 = some 2261636149476059722236491373 := by decide +kernel
private theorem st_43 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 122544383 128 2048 2261636149476059722236491373 = some 2271319932045795881492887125 := by decide +kernel
private theorem st_44 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 123068671 128 2048 2271319932045795881492887125 = some 2281011429507233581934639683 := by decide +kernel
private theorem st_45 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 123592959 128 2048 2281011429507233581934639683 = some 2290708570993589225095806087 := by decide +kernel
private theorem st_46 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 124117247 128 2048 2290708570993589225095806087 = some 2300399659388203183872457974 := by decide +kernel
private theorem st_47 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 124641535 128 2048 2300399659388203183872457974 = some 2310054418657000391587872437 := by decide +kernel
private theorem st_48 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 125165823 128 2048 2310054418657000391587872437 = some 2319725791796503610584605860 := by decide +kernel
private theorem st_49 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 125690111 128 2048 2319725791796503610584605860 = some 2329447499043029423517356128 := by decide +kernel
private theorem st_50 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 126214399 128 2048 2329447499043029423517356128 = some 2339112869096704929497370756 := by decide +kernel
private theorem st_51 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 126738687 128 2048 2339112869096704929497370756 = some 2348785889116909725632859167 := by decide +kernel
private theorem st_52 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 127262975 128 2048 2348785889116909725632859167 = some 2358445897872648525725391934 := by decide +kernel
private theorem st_53 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 127787263 128 2048 2358445897872648525725391934 = some 2368116292156323163556797319 := by decide +kernel
private theorem st_54 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 128311551 128 2048 2368116292156323163556797319 = some 2377828073395503437557680637 := by decide +kernel
private theorem st_55 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 128835839 128 2048 2377828073395503437557680637 = some 2387513029928498045170849303 := by decide +kernel
private theorem st_56 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 129360127 128 2048 2387513029928498045170849303 = some 2397195607095170750018464873 := by decide +kernel
private theorem st_57 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 129884415 128 2048 2397195607095170750018464873 = some 2406813071982734813946578266 := by decide +kernel
private theorem st_58 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 130408703 128 2048 2406813071982734813946578266 = some 2416501896762026715246081509 := by decide +kernel
private theorem st_59 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 130932991 128 2048 2416501896762026715246081509 = some 2426190725976886683601453916 := by decide +kernel
private theorem st_60 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 131457279 128 2048 2426190725976886683601453916 = some 2435854032088823852363699889 := by decide +kernel
private theorem st_61 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 131981567 128 2048 2435854032088823852363699889 = some 2445512838909072884765546689 := by decide +kernel
private theorem st_62 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg 18461501468968519257 99999998 132505855 128 2048 2445512838909072884765546689 = some 2455168512750149596056928233 := by decide +kernel
private theorem hi_1 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 100524286 ≤ (1855524041956260019213607991 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_0 hi_0).1
private theorem hi_2 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 101048574 ≤ (1865185667225149092195185120 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_1 hi_1).1
private theorem hi_3 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 101572862 ≤ (1874871769734477654864869098 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_2 hi_2).1
private theorem hi_4 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 102097150 ≤ (1884553786381680557045252380 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_3 hi_3).1
private theorem hi_5 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 102621438 ≤ (1894264692752532985728359765 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_4 hi_4).1
private theorem hi_6 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 103145726 ≤ (1903918052059998258047881669 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_5 hi_5).1
private theorem hi_7 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 103670014 ≤ (1913572707109965652094869340 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_6 hi_6).1
private theorem hi_8 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 104194302 ≤ (1923278703840046704037839217 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_7 hi_7).1
private theorem hi_9 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 104718590 ≤ (1932962476828532159218482460 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_8 hi_8).1
private theorem hi_10 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 105242878 ≤ (1942641727593399131520460102 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_9 hi_9).1
private theorem hi_11 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 105767166 ≤ (1952290191195030372318230626 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_10 hi_10).1
private theorem hi_12 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 106291454 ≤ (1961929649946535352678788121 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_11 hi_11).1
private theorem hi_13 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 106815742 ≤ (1971607140709270725518368906 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_12 hi_12).1
private theorem hi_14 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 107340030 ≤ (1981320972931590250668224908 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_13 hi_13).1
private theorem hi_15 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 107864318 ≤ (1991000866572730449678782268 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_14 hi_14).1
private theorem hi_16 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 108388606 ≤ (2000682967727036084600595454 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_15 hi_15).1
private theorem hi_17 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 108912894 ≤ (2010365882921987626203099116 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_16 hi_16).1
private theorem hi_18 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 109437182 ≤ (2020056786116291717934523858 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_17 hi_17).1
private theorem hi_19 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 109961470 ≤ (2029747123181445731172281290 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_18 hi_18).1
private theorem hi_20 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 110485758 ≤ (2039395203778080555051491779 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_19 hi_19).1
private theorem hi_21 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 111010046 ≤ (2049064896208563263940867835 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_20 hi_20).1
private theorem hi_22 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 111534334 ≤ (2058704582222267087632058297 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_21 hi_21).1
private theorem hi_23 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 112058622 ≤ (2068365860292963116966734422 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_22 hi_22).1
private theorem hi_24 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 112582910 ≤ (2078047351804136920776904427 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_23 hi_23).1
private theorem hi_25 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 113107198 ≤ (2087746673197982486392729999 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_24 hi_24).1
private theorem hi_26 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 113631486 ≤ (2097386491897507175674712024 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_25 hi_25).1
private theorem hi_27 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 114155774 ≤ (2107023579361845651970329585 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_26 hi_26).1
private theorem hi_28 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 114680062 ≤ (2116690434218326662511282605 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_27 hi_27).1
private theorem hi_29 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 115204350 ≤ (2126348032703923322687940429 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_28 hi_28).1
private theorem hi_30 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 115728638 ≤ (2136007656071894765283353845 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_29 hi_29).1
private theorem hi_31 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 116252926 ≤ (2145708684090822345490102494 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_30 hi_30).1
private theorem hi_32 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 116777214 ≤ (2155387741128025555661041350 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_31 hi_31).1
private theorem hi_33 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 117301502 ≤ (2165055776007604406045211057 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_32 hi_32).1
private theorem hi_34 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 117825790 ≤ (2174727852798808419956988502 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_33 hi_33).1
private theorem hi_35 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 118350078 ≤ (2184375839944615995213182350 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_34 hi_34).1
private theorem hi_36 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 118874366 ≤ (2194042243055160161740827635 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_35 hi_35).1
private theorem hi_37 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 119398654 ≤ (2203659489966683805643255182 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_36 hi_36).1
private theorem hi_38 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 119922942 ≤ (2213339393110741578306368818 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_37 hi_37).1
private theorem hi_39 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 120447230 ≤ (2223020193290458657363226285 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_38 hi_38).1
private theorem hi_40 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 120971518 ≤ (2232645249830262118197784760 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_39 hi_39).1
private theorem hi_41 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 121495806 ≤ (2242351173275725081659011184 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_40 hi_40).1
private theorem hi_42 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 122020094 ≤ (2252019857709517542954282537 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_41 hi_41).1
private theorem hi_43 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 122544382 ≤ (2261636149476059722236491373 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_42 hi_42).1
private theorem hi_44 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 123068670 ≤ (2271319932045795881492887125 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_43 hi_43).1
private theorem hi_45 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 123592958 ≤ (2281011429507233581934639683 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_44 hi_44).1
private theorem hi_46 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 124117246 ≤ (2290708570993589225095806087 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_45 hi_45).1
private theorem hi_47 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 124641534 ≤ (2300399659388203183872457974 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_46 hi_46).1
private theorem hi_48 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 125165822 ≤ (2310054418657000391587872437 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_47 hi_47).1
private theorem hi_49 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 125690110 ≤ (2319725791796503610584605860 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_48 hi_48).1
private theorem hi_50 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 126214398 ≤ (2329447499043029423517356128 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_49 hi_49).1
private theorem hi_51 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 126738686 ≤ (2339112869096704929497370756 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_50 hi_50).1
private theorem hi_52 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 127262974 ≤ (2348785889116909725632859167 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_51 hi_51).1
private theorem hi_53 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 127787262 ≤ (2358445897872648525725391934 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_52 hi_52).1
private theorem hi_54 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 128311550 ≤ (2368116292156323163556797319 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_53 hi_53).1
private theorem hi_55 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 128835838 ≤ (2377828073395503437557680637 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_54 hi_54).1
private theorem hi_56 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 129360126 ≤ (2387513029928498045170849303 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_55 hi_55).1
private theorem hi_57 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 129884414 ≤ (2397195607095170750018464873 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_56 hi_56).1
private theorem hi_58 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 130408702 ≤ (2406813071982734813946578266 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_57 hi_57).1
private theorem hi_59 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 130932990 ≤ (2416501896762026715246081509 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_58 hi_58).1
private theorem hi_60 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 131457278 ≤ (2426190725976886683601453916 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_59 hi_59).1
private theorem hi_61 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 131981566 ≤ (2435854032088823852363699889 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_60 hi_60).1
private theorem hi_62 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 132505854 ≤ (2445512838909072884765546689 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_61 hi_61).1
private theorem hi_63 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 133030142 ≤ (2455168512750149596056928233 : ℝ) :=
  (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_62 hi_62).1


private theorem theta_mid_cert (n : ℕ) (hn : 99999999 ≤ n) (hn' : n < 133030143) :
    (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th n < (n : ℝ) * 18461501468968519257 := by
  by_cases h0 : n < 100524287
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_0 hi_0).2 n (by omega) (by omega) h0
  by_cases h1 : n < 101048575
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_1 hi_1).2 n (by omega) (by omega) h1
  by_cases h2 : n < 101572863
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_2 hi_2).2 n (by omega) (by omega) h2
  by_cases h3 : n < 102097151
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_3 hi_3).2 n (by omega) (by omega) h3
  by_cases h4 : n < 102621439
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_4 hi_4).2 n (by omega) (by omega) h4
  by_cases h5 : n < 103145727
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_5 hi_5).2 n (by omega) (by omega) h5
  by_cases h6 : n < 103670015
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_6 hi_6).2 n (by omega) (by omega) h6
  by_cases h7 : n < 104194303
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_7 hi_7).2 n (by omega) (by omega) h7
  by_cases h8 : n < 104718591
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_8 hi_8).2 n (by omega) (by omega) h8
  by_cases h9 : n < 105242879
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_9 hi_9).2 n (by omega) (by omega) h9
  by_cases h10 : n < 105767167
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_10 hi_10).2 n (by omega) (by omega) h10
  by_cases h11 : n < 106291455
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_11 hi_11).2 n (by omega) (by omega) h11
  by_cases h12 : n < 106815743
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_12 hi_12).2 n (by omega) (by omega) h12
  by_cases h13 : n < 107340031
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_13 hi_13).2 n (by omega) (by omega) h13
  by_cases h14 : n < 107864319
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_14 hi_14).2 n (by omega) (by omega) h14
  by_cases h15 : n < 108388607
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_15 hi_15).2 n (by omega) (by omega) h15
  by_cases h16 : n < 108912895
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_16 hi_16).2 n (by omega) (by omega) h16
  by_cases h17 : n < 109437183
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_17 hi_17).2 n (by omega) (by omega) h17
  by_cases h18 : n < 109961471
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_18 hi_18).2 n (by omega) (by omega) h18
  by_cases h19 : n < 110485759
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_19 hi_19).2 n (by omega) (by omega) h19
  by_cases h20 : n < 111010047
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_20 hi_20).2 n (by omega) (by omega) h20
  by_cases h21 : n < 111534335
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_21 hi_21).2 n (by omega) (by omega) h21
  by_cases h22 : n < 112058623
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_22 hi_22).2 n (by omega) (by omega) h22
  by_cases h23 : n < 112582911
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_23 hi_23).2 n (by omega) (by omega) h23
  by_cases h24 : n < 113107199
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_24 hi_24).2 n (by omega) (by omega) h24
  by_cases h25 : n < 113631487
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_25 hi_25).2 n (by omega) (by omega) h25
  by_cases h26 : n < 114155775
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_26 hi_26).2 n (by omega) (by omega) h26
  by_cases h27 : n < 114680063
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_27 hi_27).2 n (by omega) (by omega) h27
  by_cases h28 : n < 115204351
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_28 hi_28).2 n (by omega) (by omega) h28
  by_cases h29 : n < 115728639
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_29 hi_29).2 n (by omega) (by omega) h29
  by_cases h30 : n < 116252927
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_30 hi_30).2 n (by omega) (by omega) h30
  by_cases h31 : n < 116777215
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_31 hi_31).2 n (by omega) (by omega) h31
  by_cases h32 : n < 117301503
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_32 hi_32).2 n (by omega) (by omega) h32
  by_cases h33 : n < 117825791
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_33 hi_33).2 n (by omega) (by omega) h33
  by_cases h34 : n < 118350079
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_34 hi_34).2 n (by omega) (by omega) h34
  by_cases h35 : n < 118874367
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_35 hi_35).2 n (by omega) (by omega) h35
  by_cases h36 : n < 119398655
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_36 hi_36).2 n (by omega) (by omega) h36
  by_cases h37 : n < 119922943
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_37 hi_37).2 n (by omega) (by omega) h37
  by_cases h38 : n < 120447231
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_38 hi_38).2 n (by omega) (by omega) h38
  by_cases h39 : n < 120971519
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_39 hi_39).2 n (by omega) (by omega) h39
  by_cases h40 : n < 121495807
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_40 hi_40).2 n (by omega) (by omega) h40
  by_cases h41 : n < 122020095
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_41 hi_41).2 n (by omega) (by omega) h41
  by_cases h42 : n < 122544383
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_42 hi_42).2 n (by omega) (by omega) h42
  by_cases h43 : n < 123068671
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_43 hi_43).2 n (by omega) (by omega) h43
  by_cases h44 : n < 123592959
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_44 hi_44).2 n (by omega) (by omega) h44
  by_cases h45 : n < 124117247
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_45 hi_45).2 n (by omega) (by omega) h45
  by_cases h46 : n < 124641535
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_46 hi_46).2 n (by omega) (by omega) h46
  by_cases h47 : n < 125165823
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_47 hi_47).2 n (by omega) (by omega) h47
  by_cases h48 : n < 125690111
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_48 hi_48).2 n (by omega) (by omega) h48
  by_cases h49 : n < 126214399
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_49 hi_49).2 n (by omega) (by omega) h49
  by_cases h50 : n < 126738687
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_50 hi_50).2 n (by omega) (by omega) h50
  by_cases h51 : n < 127262975
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_51 hi_51).2 n (by omega) (by omega) h51
  by_cases h52 : n < 127787263
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_52 hi_52).2 n (by omega) (by omega) h52
  by_cases h53 : n < 128311551
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_53 hi_53).2 n (by omega) (by omega) h53
  by_cases h54 : n < 128835839
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_54 hi_54).2 n (by omega) (by omega) h54
  by_cases h55 : n < 129360127
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_55 hi_55).2 n (by omega) (by omega) h55
  by_cases h56 : n < 129884415
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_56 hi_56).2 n (by omega) (by omega) h56
  by_cases h57 : n < 130408703
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_57 hi_57).2 n (by omega) (by omega) h57
  by_cases h58 : n < 130932991
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_58 hi_58).2 n (by omega) (by omega) h58
  by_cases h59 : n < 131457279
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_59 hi_59).2 n (by omega) (by omega) h59
  by_cases h60 : n < 131981567
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_60 hi_60).2 n (by omega) (by omega) h60
  by_cases h61 : n < 132505855
  · exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_61 hi_61).2 n (by omega) (by omega) h61
  exact (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.primSeg_sound st_62 hi_62).2 n (by omega) (by omega) hn'

private lemma theta_lt_10008 {X : ℝ} (hlo : (10 : ℝ) ^ 8 ≤ X) (hhi : X ≤ 133000000) :
    Chebyshev.theta X < 1.0008 * X := by
  have hX0 : 0 ≤ X := by norm_num at hlo ⊢; linarith
  have hnlo : 99999999 ≤ Nat.floor X := by
    have h := Nat.le_floor (show (100000000 : ℝ) ≤ X by norm_num at hlo ⊢; linarith)
    exact le_trans (by norm_num : (99999999 : ℕ) ≤ 100000000) h
  have hnhi : Nat.floor X < 133030143 := by
    have h := Nat.floor_le_of_le hhi
    exact lt_of_le_of_lt h (by norm_num)
  have hcert := theta_mid_cert (Nat.floor X) hnlo hnhi
  have hQ : (0 : ℝ) < LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q := by unfold LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q; positivity
  have hcp : ((18461501468968519257 : ℕ) : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * 1.0008 := by
    unfold LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q
    norm_num
  have hnX : ((Nat.floor X : ℕ) : ℝ) ≤ X := Nat.floor_le hX0
  have h1 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Chebyshev.theta ((Nat.floor X : ℕ) : ℝ) < ((Nat.floor X : ℕ) : ℝ) * (18461501468968519257 : ℕ) := hcert
  have h2 : ((Nat.floor X : ℕ) : ℝ) * (18461501468968519257 : ℕ) ≤ X * ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * 1.0008) :=
    mul_le_mul hnX hcp (by positivity) hX0
  have h3 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Chebyshev.theta ((Nat.floor X : ℕ) : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (1.0008 * X) := by
    calc (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Chebyshev.theta ((Nat.floor X : ℕ) : ℝ) < ((Nat.floor X : ℕ) : ℝ) * (18461501468968519257 : ℕ) := h1
      _ ≤ X * ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * 1.0008) := h2
      _ = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (1.0008 * X) := by ring
  have h4 : Chebyshev.theta ((Nat.floor X : ℕ) : ℝ) < 1.0008 * X := lt_of_mul_lt_mul_left h3 hQ.le
  rwa [Chebyshev.theta_eq_theta_coe_floor X]

private lemma psi_le_small {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 12000) :
    Chebyshev.psi y ≤ 1.0011 * y + 2200 := by
  by_cases h1 : y ≤ 1
  · rw [Chebyshev.psi_eq_zero_of_le_one h1]
    nlinarith
  · have hy1 : 1 ≤ y := le_of_lt (not_le.mp h1)
    have hθ := theta_small y (by linarith) (by norm_num; linarith)
    have hpt := Chebyshev.psi_sub_theta_le hy1
    have hs : √y ≤ 110 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith
    have hl : Real.log y ≤ 10 := by
      rw [Real.log_le_iff_le_exp (by linarith)]
      have he : (2.7182818283 : ℝ) < exp 1 := Real.exp_one_gt_d9
      have hp : (2.7182818283 : ℝ) ^ 10 ≤ (exp 1) ^ 10 :=
        pow_le_pow_left₀ (by norm_num) (le_of_lt he) 10
      have hnum : (12000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 10 := by norm_num
      have hexp : exp (10 : ℝ) = (exp 1) ^ 10 := by simp
      linarith
    have hl0 : 0 ≤ Real.log y := Real.log_nonneg hy1
    have h2 : 2 * √y * Real.log y ≤ 2 * 110 * 10 := by
      nlinarith [mul_le_mul hs hl hl0 (by norm_num : (0 : ℝ) ≤ 110)]
    nlinarith

private lemma psi_mid_aux {X : ℝ} (hX0 : 0 < X) (hlo : (10 : ℝ) ^ 8 ≤ X)
    (hhi : X ≤ 133000000) : Chebyshev.psi X - X < 0.0008 * X + 19000 := by
  have hXnonneg : 0 ≤ X := le_of_lt hX0
  have hXge1 : (1 : ℝ) ≤ X := by norm_num at hlo ⊢; linarith
  have hθ := theta_lt_10008 hlo hhi
  have hsplit := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi X
  have hz1 : 0 ≤ X ^ ((2 : ℝ)⁻¹) := Real.rpow_nonneg hXnonneg _
  have hz2 : 0 ≤ X ^ ((3 : ℝ)⁻¹) := Real.rpow_nonneg hXnonneg _
  have hz3 : 0 ≤ X ^ ((5 : ℝ)⁻¹) := Real.rpow_nonneg hXnonneg _
  have hy1 : X ^ ((2 : ℝ)⁻¹) ≤ 11533 := by
    have hxy : X ^ ((2 : ℝ)⁻¹) = √X := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [hxy, Real.sqrt_le_left (by norm_num)]
    norm_num at hhi ⊢
    linarith
  have hy2 : X ^ ((3 : ℝ)⁻¹) ≤ 512 := by
    have hXle : X ≤ (512 : ℝ) ^ (3 : ℕ) := by norm_num; linarith
    have h := Real.rpow_le_rpow hXnonneg hXle (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹)
    have heq : (((512 : ℝ) ^ (3 : ℕ)) ^ ((3 : ℝ)⁻¹)) = 512 := by
      simpa using Real.pow_rpow_inv_natCast (x := (512 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    simpa [heq] using h
  have hy3 : X ^ ((5 : ℝ)⁻¹) ≤ 64 := by
    have hXle : X ≤ (64 : ℝ) ^ (5 : ℕ) := by norm_num; linarith
    have h := Real.rpow_le_rpow hXnonneg hXle (by norm_num : (0 : ℝ) ≤ (5 : ℝ)⁻¹)
    have heq : (((64 : ℝ) ^ (5 : ℕ)) ^ ((5 : ℝ)⁻¹)) = 64 := by
      simpa using Real.pow_rpow_inv_natCast (x := (64 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simpa [heq] using h
  have hsum : X ^ ((2 : ℝ)⁻¹) + X ^ ((3 : ℝ)⁻¹) + X ^ ((5 : ℝ)⁻¹) ≤ 12200 := by
    nlinarith
  have hp1 := psi_le_small hz1 (by linarith)
  have hp2 := psi_le_small hz2 (by linarith)
  have hp3 := psi_le_small hz3 (by linarith)
  have hsum' : 1.0011 * (X ^ ((2 : ℝ)⁻¹) + X ^ ((3 : ℝ)⁻¹) + X ^ ((5 : ℝ)⁻¹)) ≤
      1.0011 * 12200 := mul_le_mul_of_nonneg_left hsum (by norm_num)
  linarith

private lemma exp_187_lt : exp (18.7 : ℝ) < 133000000 := by
  have he : exp (1 : ℝ) ≤ 2.719 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h187 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ exp 1) he 187
  have hh : (exp (18.7 : ℝ)) ^ 10 ≤ (2.719 : ℝ) ^ 187 := by
    rw [← exp_nat_mul] at h187 ⊢
    norm_num at h187 ⊢
    exact h187
  have hnum : (2.719 : ℝ) ^ 187 < (133000000 : ℝ) ^ 10 := by norm_num
  have hlt : (exp (18.7 : ℝ)) ^ 10 < (133000000 : ℝ) ^ 10 := hh.trans_lt hnum
  exact (pow_lt_pow_iff_left₀ (exp_pos _).le (by positivity) (by norm_num : (10 : ℕ) ≠ 0)).mp hlt


/-- LEAF. Page 358, rows 18.42068, 18.43, 18.45 and 18.5.
Only the upper psi estimates on the bounded middle interval are needed.
The first row is in the note beneath the table. -/
theorem middle_psi (X : ℝ) (hSmall : 10 ^ 8 < X) (hLarge : X < exp 18.7) :
    Chebyshev.psi X - X <
      (if X < exp 18.43 then 0.00119721 else
        if X < exp 18.45 then 0.0011930 else
          if X < exp 18.5 then 0.0011839 else 0.0011615) * X := by
  have hXlo : (10 : ℝ) ^ 8 ≤ X := le_of_lt hSmall
  have hX0 : 0 < X := by norm_num at hSmall; linarith
  have hXhi : X ≤ 133000000 := le_of_lt (hLarge.trans exp_187_lt)
  have hpsi := psi_mid_aux hX0 hXlo hXhi
  have hc : (0.0011615 : ℝ) ≤
      (if X < exp 18.43 then 0.00119721 else
        if X < exp 18.45 then 0.0011930 else
          if X < exp 18.5 then 0.0011839 else 0.0011615) := by
    split_ifs <;> norm_num
  have hgap : 0.0008 * X + 19000 < (0.0011615 : ℝ) * X := by
    norm_num at hXlo ⊢
    nlinarith
  have hlt : (0.0011615 : ℝ) * X ≤
      (if X < exp 18.43 then 0.00119721 else
        if X < exp 18.45 then 0.0011930 else
          if X < exp 18.5 then 0.0011839 else 0.0011615) * X :=
    mul_le_mul_of_nonneg_right hc hX0.le
  linarith

/-- LEAF. Page 356, display 9.3. This is the proper prime power lower
bound on the first middle interval, without any psi error estimate. -/
theorem middle_gap_early (X : ℝ) (hSmall : 10 ^ 8 < X) (hEnd : X < exp 18.43) :
    0.000104517 * X < Chebyshev.psi X - Chebyshev.theta X := by
  exact gap_early X hSmall hEnd

/-- LEAF. Page 356, the display after 9.3. This is the proper prime
power lower bound between exp 18.43 and exp 18.45. -/
theorem middle_gap_bridge (X : ℝ) (hStart : exp 18.43 ≤ X) (hEnd : X < exp 18.45) :
    0.000102563 * X < Chebyshev.psi X - Chebyshev.theta X := by
  exact gap_bridge X hStart hEnd

/-- Derived upper endpoints for the final two middle intervals on
page 356, proof of display 5.1 star. -/
theorem middle_endpoint_bounds : exp (18.5 : ℝ) < 110000000 ∧
    exp (18.7 : ℝ) < 133000000 := by
  have he : exp (1 : ℝ) ≤ 2.719 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h37 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ exp 1) he 37
  have h187 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ exp 1) he 187
  constructor
  · have hh : (exp (18.5 : ℝ)) ^ 2 ≤ (2.719 : ℝ) ^ 37 := by
      rw [← exp_nat_mul] at h37 ⊢
      norm_num at h37 ⊢
      exact h37
    norm_num at hh
    nlinarith [exp_pos (18.5 : ℝ)]
  · have hh : (exp (18.7 : ℝ)) ^ 10 ≤ (2.719 : ℝ) ^ 187 := by
      rw [← exp_nat_mul] at h187 ⊢
      norm_num at h187 ⊢
      exact h187
    have hnum : (2.719 : ℝ) ^ 187 < (133000000 : ℝ) ^ 10 := by norm_num
    have hlt : (exp (18.7 : ℝ)) ^ 10 < (133000000 : ℝ) ^ 10 := hh.trans_lt hnum
    exact (pow_lt_pow_iff_left₀ (exp_pos _).le (by positivity) (by norm_num : (10 : ℕ) ≠ 0)).mp hlt

/-- LEAF. Page 356, the last proper prime power lower bound in the proof
of 5.1 star. The printed c is 616.7872256 and log 467 is positive.
Discarding those positive margins gives this smaller sufficient input. -/
theorem middle_gap_late (X : ℝ) (hStart : exp 18.45 ≤ X) (hEnd : X < exp 18.7) :
    0.98 * sqrt X + 616 < Chebyshev.psi X - Chebyshev.theta X := by
  have hl : (100000000 : ℝ) < X := by
    have he : exp (18.43 : ℝ) ≤ exp 18.45 := exp_le_exp.mpr (by norm_num)
    have h := gap_endpoint_bounds.1
    rw [show (10 : ℝ) ^ 8 = 100000000 by norm_num] at h
    exact h.trans_le (he.trans hStart)
  exact gap_late X hl.le (hEnd.trans middle_endpoint_bounds.2).le

/-- The retained square root correction absorbs the two late table
excesses. Derived rational margins for page 356, display 5.1 star. -/
theorem middle_late_margins (X : ℝ) (hX : 10 ^ 8 < X) :
    (X < exp 18.5 → 0.0000909 * X < 0.98 * sqrt X + 616) ∧
    (X < exp 18.7 → 0.0000685 * X < 0.98 * sqrt X + 616) := by
  have hX0 : 0 ≤ X := by norm_num at hX; linarith
  have hs0 := sqrt_nonneg X
  have hs2 := sq_sqrt hX0
  have hs : 10000 < sqrt X := by norm_num at hX; nlinarith
  constructor
  · intro h
    have hu := h.trans middle_endpoint_bounds.1
    nlinarith
  · intro h
    have hu := h.trans middle_endpoint_bounds.2
    nlinarith

/-- The middle theta leaf with exactly the original statement.
CONDITIONAL ON the middle psi table. The three proper prime power
lower bounds are proved. Source page 356, proof of display 5.1 star. -/
theorem theta_middle (X : ℝ) (hSmall : 10 ^ 8 < X) (hLarge : X < exp 18.7) :
    Chebyshev.theta X < 1.001093 * X := by
  have hp := middle_psi X hSmall hLarge
  have hX0 : 0 < X := by norm_num at hSmall; linarith
  by_cases h43 : X < exp 18.43
  · rw [if_pos h43] at hp
    have hg := middle_gap_early X hSmall h43
    nlinarith
  · rw [if_neg h43] at hp
    by_cases h45 : X < exp 18.45
    · rw [if_pos h45] at hp
      have hg := middle_gap_bridge X (le_of_not_gt h43) h45
      nlinarith
    · rw [if_neg h45] at hp
      have hg := middle_gap_late X (le_of_not_gt h45) hLarge
      have hm := middle_late_margins X hSmall
      by_cases h5 : X < exp 18.5
      · rw [if_pos h5] at hp
        have ht := hm.1 h5
        linarith
      · rw [if_neg h5] at hp
        have ht := hm.2 hLarge
        linarith

end LeanLab.LiuWang2002.Task352

#print axioms LeanLab.LiuWang2002.Task352.middle_endpoint_bounds
#print axioms LeanLab.LiuWang2002.Task352.middle_late_margins
#print axioms LeanLab.LiuWang2002.Task352.theta_middle

#print axioms LeanLab.LiuWang2002.Task352.middle_gap_early
#print axioms LeanLab.LiuWang2002.Task352.middle_gap_bridge
#print axioms LeanLab.LiuWang2002.Task352.middle_gap_late

#print axioms LeanLab.LiuWang2002.Task352.middle_psi
