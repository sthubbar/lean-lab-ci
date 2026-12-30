import Mathlib
import LeanLab.Helfgott2013.GammaFine

/-!
The finite range in Dusart 2010 page 11 Theorem 6.12.
AI wrote the Lean code. Binary Goldbach is open.
-/
namespace LeanLab.ChenExplicit.DusartMertensFinite
open Finset Real
open scoped Classical

private theorem ceilDiv_real_upper (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ ((a ⌈/⌉ b : ℕ) : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).mpr
  have h : a ≤ b * (a ⌈/⌉ b) := le_smul_ceilDiv hb
  rw [mul_comm] at h
  exact_mod_cast h

/-- A fixed-point upper bound for the natural log, in units of one millionth. -/
private def logCap (n : ℕ) : ℕ :=
  let e := n.log2
  let a := 2^e
  let b := ((n-a)*1000000) ⌈/⌉ (n+a)
  e*693150 + 2*b + (2*b^3 ⌈/⌉ (3*1000000^2)) +
    (2*b^5 ⌈/⌉ (5*1000000^4)) + (4*b^7 ⌈/⌉ (1000000^6))

private theorem log_le_logCap {n : ℕ} (hn : 0 < n) :
    log (n : ℝ) ≤ (logCap n : ℝ)/1000000 := by
  let e := n.log2
  let a : ℕ := 2^e
  let b : ℕ := ((n-a)*1000000) ⌈/⌉ (n+a)
  let y : ℝ := ((n : ℝ)-a)/(n+a)
  let t : ℝ := (b : ℝ)/1000000
  have ha : 0 < a := by dsimp [a]; positivity
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hle : a ≤ n := (Nat.le_log2 hn.ne').mp (le_rfl : n.log2 ≤ n.log2)
  have hu : (n : ℝ) < 2*(a : ℝ) := by
    have h := (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self n.log2)
    rw [pow_succ] at h
    exact_mod_cast (show n < 2*a by simpa [a, e, Nat.mul_comm] using h)
  have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)) (by positivity)
  have hy3 : y ≤ 1/3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hy1 : y < 1 := by linarith
  have hyt : y ≤ t := by
    have h := ceilDiv_real_upper ((n-a)*1000000) (n+a) (by omega)
    push_cast [Nat.cast_sub hle] at h
    apply (le_div_iff₀ (by norm_num : (0 : ℝ)<1000000)).mpr
    dsimp [y, b]
    rw [div_mul_eq_mul_div]
    exact h
  have hiden : (1+y)/(1-y) = (n : ℝ)/a := by
    have hny : ((n : ℝ) + a) ≠ 0 := by positivity
    have hyy : 1-y ≠ 0 := by linarith
    dsimp [y] at *
    field_simp [haR.ne', hny, hyy]
    ring
  have hy := log_div_le_sum_range_add hy0 hy1 3
  rw [hiden, log_div hn0.ne' haR.ne'] at hy
  norm_num [sum_range_succ] at hy
  have haLog : log (a : ℝ) = e * log 2 := by dsimp [a]; push_cast; rw [log_pow]
  have he : (e : ℝ)*log 2 ≤ e*(693150/1000000) := mul_le_mul_of_nonneg_left
    (by linarith [log_two_lt_d9]) (by positivity)
  have htail : y^7/(1-y^2) ≤ 2*y^7 := by
    have hh := pow_le_pow_left₀ hy0 hy3 2
    have hp : (1 : ℝ)/2 ≤ 1-y^2 := by linarith
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ)<1/2) hp).trans_eq (by ring)
  have h3 := ceilDiv_real_upper (2*b^3) (3*1000000^2) (by norm_num)
  have h5 := ceilDiv_real_upper (2*b^5) (5*1000000^4) (by norm_num)
  have h7 := ceilDiv_real_upper (4*b^7) (1000000^6) (by norm_num)
  have hc3 : 2 * (t^3/3) ≤ ↑(2*b^3 ⌈/⌉ (3*1000000^2) : ℕ)/1000000 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ)<1000000)).mpr
    convert h3 using 1 <;> push_cast <;> dsimp [t] <;> ring
  have hc5 : 2 * (t^5/5) ≤ ↑(2*b^5 ⌈/⌉ (5*1000000^4) : ℕ)/1000000 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ)<1000000)).mpr
    convert h5 using 1 <;> push_cast <;> dsimp [t] <;> ring
  have hc7 : 4 * t^7 ≤ ↑(4*b^7 ⌈/⌉ (1000000^6) : ℕ)/1000000 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ)<1000000)).mpr
    convert h7 using 1 <;> push_cast <;> dsimp [t] <;> ring
  have hy3' := pow_le_pow_left₀ hy0 hyt 3
  have hy5' := pow_le_pow_left₀ hy0 hyt 5
  have hy7' := pow_le_pow_left₀ hy0 hyt 7
  change log (n : ℝ) ≤
    (((e*693150 + 2*b + (2*b^3 ⌈/⌉ (3*1000000^2)) +
      (2*b^5 ⌈/⌉ (5*1000000^4)) + (4*b^7 ⌈/⌉ (1000000^6)) : ℕ) : ℝ) / 1000000)
  push_cast
  rw [haLog] at hy
  dsimp [t] at *
  linarith only [he, hy, htail, hyt, hc3, hc5, hc7, hy3', hy5', hy7']

/-- Clear the rational denominators in the checked short-range inequality. -/
private def checkedBound (w L : ℕ) : Bool :=
  decide (w * 100000 * L * (5*L^2) ≤ (10^9 : ℕ) * 56145 * 1000000 * (5*L^2 + 1000000^2))

private theorem checkedBound_sound {w L : ℕ} (hL : 0 < L) (h : checkedBound w L = true) :
    (w : ℝ)/10^9 ≤ (56145/100000 : ℝ) / (L / 1000000 : ℝ) *
      (1+1/(5*(L / 1000000 : ℝ)^2)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  simp only [checkedBound, decide_eq_true_eq] at h
  have hR : (w : ℝ) * 100000 * L * (5*(L:ℝ)^2) ≤
      (10^9 : ℝ) * 56145 * 1000000 * (5*(L:ℝ)^2+1000000^2) := by exact_mod_cast h
  field_simp
  linarith only [hR]

private def advance : List ℕ → ℕ → ℕ → ℕ → Option ℕ
  | [], _, _, w => some w
  | p :: ps, start, stop, w =>
    if start < p ∧ p ≤ stop ∧ 2 ≤ p ∧ p.minFac = p then
      advance ps p stop ((w * (p-1)) ⌈/⌉ p)
    else none

private def verify (finish : ℕ) : List (ℕ × List ℕ) → ℕ → ℕ → Option ℕ
  | [], start, w => if start = finish then some w else none
  | (stop, ps) :: rest, start, w =>
    if start < stop ∧ checkedBound w (logCap stop) = true then
      (advance ps start stop w).bind (verify finish rest stop)
    else none



private noncomputable def productAt (n : ℕ) : ℝ :=
  ∏ p ∈ (range (n+1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

private theorem prime_factor_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ 1 - 1 / (p : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hu := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp1
  linarith

private theorem productAt_antitone : Antitone productAt := by
  intro a b hab
  unfold productAt
  apply prod_le_prod_of_subset_of_le_one₀
  · intro p hp
    obtain ⟨hr, hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨range_mono (by omega : a+1 ≤ b+1) hr, hprime⟩
  · intro p hp
    exact prime_factor_nonneg (mem_filter.mp hp).2
  · intro p _ _
    have : 0 ≤ (1 : ℝ) / p := by positivity
    linarith

private theorem productAt_succ_of_prime {n : ℕ} (hn : (n+1).Prime) :
    productAt (n+1) = productAt n * (1 - 1 / ((n+1 : ℕ) : ℝ)) := by
  simp only [productAt, prod_filter, prod_range_succ, hn, ite_true]

private theorem advance_sound {ps : List ℕ} {start stop w w' : ℕ}
    (hxs : start ≤ stop) (hw : productAt start ≤ (w : ℝ)/10^9)
    (h : advance ps start stop w = some w') : productAt stop ≤ (w' : ℝ)/10^9 := by
  induction ps generalizing start w with
  | nil =>
      simp only [advance, Option.some.injEq] at h
      subst w'
      exact (productAt_antitone hxs).trans hw
  | cons p ps ih =>
      by_cases hp : start < p ∧ p ≤ stop ∧ 2 ≤ p ∧ p.minFac = p
      · simp only [advance, ite_eq_left hp] at h
        have hpP : p.Prime := Nat.prime_def_minFac.mpr hp.2.2
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpP.ne_zero
        have hs : productAt k ≤ (w : ℝ)/10^9 := (productAt_antitone (by omega)).trans hw
        have hf := prime_factor_nonneg hpP
        refine ih hp.2.1 ?_ h
        rw [Nat.succ_eq_add_one, productAt_succ_of_prime hpP]
        refine (mul_le_mul_of_nonneg_right hs hf).trans ?_
        have hround := ceilDiv_real_upper (w*k) (k+1) (by omega)
        have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        push_cast at hround ⊢
        calc
          _ = (((w : ℝ)*k)/((k : ℝ)+1))/(10^9 : ℝ) := by
            field_simp [hk0.ne']
            ring
          _ ≤ _ := div_le_div_of_nonneg_right hround (by norm_num)
      · simp [advance, hp] at h

private theorem verify_sound {finish : ℕ} {bands : List (ℕ × List ℕ)}
    {start w w' : ℕ} (hw : productAt start ≤ (w : ℝ)/10^9)
    (h : verify finish bands start w = some w') :
    productAt finish ≤ (w' : ℝ)/10^9 ∧
      ∀ n : ℕ, start ≤ n → n < finish → ∃ stop : ℕ, n < stop ∧
        ∃ bound : ℕ, productAt n ≤ (bound : ℝ)/10^9 ∧ checkedBound bound (logCap stop) = true := by
  induction bands generalizing start w with
  | nil =>
      by_cases he : start = finish
      · simp only [verify, ite_eq_left he, Option.some.injEq] at h
        subst w'
        subst start
        exact ⟨hw, fun _ hn hn' => (not_lt_of_ge hn hn').elim⟩
      · simp [verify, he] at h
  | cons b bands ih =>
      obtain ⟨stop, ps⟩ := b
      by_cases hc : start < stop ∧ checkedBound w (logCap stop) = true
      · simp only [verify, ite_eq_left hc] at h
        cases ha : advance ps start stop w with
        | none => simp [ha] at h
        | some v =>
          change (advance ps start stop w).bind (verify finish bands stop) = some w' at h
          rw [ha] at h
          change verify finish bands stop v = some w' at h
          obtain ⟨hfinish, hinterval⟩ := ih (advance_sound hc.1.le hw ha) h
          refine ⟨hfinish, fun n hstart hstop => ?_⟩
          by_cases hn : n < stop
          · exact ⟨stop, hn, w, (productAt_antitone hstart).trans hw, hc.2⟩
          · exact hinterval n (by omega) hstop
      · simp [verify, hc] at h

private theorem productAt_two : productAt 2 ≤ (500000000 : ℝ)/10^9 := by
  norm_num [productAt, prod_filter, prod_range_succ]

private theorem productAt_upper_of_bracket {x : ℝ} (hx : 1 < x)
    (hγ : (56145 / 100000 : ℝ) ≤ exp (-eulerMascheroniConstant))
    {stop w : ℕ} (hs : ⌊x⌋₊ < stop)
    (hw : productAt ⌊x⌋₊ ≤ (w : ℝ)/10^9) (hc : checkedBound w (logCap stop) = true) :
    productAt ⌊x⌋₊ ≤ exp (-eulerMascheroniConstant) / log x * (1 + 1 / (5 * log x ^ 2)) := by
  have hr : 0 < log x := log_pos hx
  have hxs : x ≤ (stop : ℝ) := (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast hs)
  have hl := (log_le_log (by linarith : 0 < x) hxs).trans (log_le_logCap (by omega : 0 < stop))
  have hL : 0 < logCap stop := by
    by_contra! h
    have hz : logCap stop = 0 := by omega
    rw [hz, Nat.cast_zero, zero_div] at hl
    linarith
  refine hw.trans ((checkedBound_sound hL hc).trans ?_)
  gcongr

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem cert0 :
    verify 32
      [(3, [3]),
       (5, [5]),
       (8, [7]),
       (12, [11]),
       (15, [13]),
       (19, [17, 19]),
       (28, [23]),
       (32, [29, 31])]
      2 500000000 = some 152852156 := by
  decide +kernel

private theorem cert1 :
    verify 121
      [(41, [37, 41]),
       (50, [43, 47]),
       (60, [53, 59]),
       (69, [61, 67]),
       (79, [71, 73, 79]),
       (95, [83, 89]),
       (105, [97, 101, 103]),
       (121, [107, 109, 113])]
      32 152852156 = some 114770053 := by
  decide +kernel

private theorem cert2 :
    verify 278
      [(138, [127, 131, 137]),
       (155, [139, 149, 151]),
       (172, [157, 163, 167]),
       (189, [173, 179, 181]),
       (206, [191, 193, 197, 199]),
       (230, [211, 223, 227, 229]),
       (253, [233, 239, 241, 251]),
       (278, [257, 263, 269, 271, 277])]
      121 114770053 = some 98489613 := by
  decide +kernel

private theorem cert3 :
    verify 456
      [(309, [281, 283, 293, 307]),
       (334, [311, 313, 317, 331]),
       (360, [337, 347, 349, 353, 359]),
       (391, [367, 373, 379, 383, 389]),
       (423, [397, 401, 409, 419, 421]),
       (456, [431, 433, 439, 443, 449])]
      278 98489613 = some 91133223 := by
  decide +kernel

private theorem cert4 :
    verify 644
      [(488, [457, 461, 463, 467, 479, 487]),
       (529, [491, 499, 503, 509, 521, 523]),
       (570, [541, 547, 557, 563, 569]),
       (603, [571, 577, 587, 593, 599, 601]),
       (644, [607, 613, 617, 619, 631, 641, 643])]
      456 91133223 = some 86247294 := by
  decide +kernel

private theorem cert5 :
    verify 847
      [(692, [647, 653, 659, 661, 673, 677, 683, 691]),
       (748, [701, 709, 719, 727, 733, 739, 743]),
       (797, [751, 757, 761, 769, 773, 787, 797]),
       (847, [809, 811, 821, 823, 827, 829, 839])]
      644 86247294 = some 82925968 := by
  decide +kernel

private theorem cert6 :
    verify 1011
      [(897, [853, 857, 859, 863, 877, 881, 883, 887]),
       (954, [907, 911, 919, 929, 937, 941, 947, 953]),
       (1011, [967, 971, 977, 983, 991, 997, 1009])]
      847 82925968 = some 80885092 := by
  decide +kernel

private theorem cert7 :
    verify 1212
      [(1064, [1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063]),
       (1137, [1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129]),
       (1212, [1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201])]
      1011 80885092 = some 78845745 := by
  decide +kernel

private theorem cert8 :
    verify 1423
      [(1272, [1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259]),
       (1332, [1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327]),
       (1423, [1361, 1367, 1373, 1381, 1399, 1409, 1423])]
      1212 78845745 = some 77224031 := by
  decide +kernel

private theorem cert9 :
    verify 1545
      [(1476, [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471]),
       (1545, [1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543])]
      1423 77224031 = some 76235651 := by
  decide +kernel

private theorem cert10 :
    verify 1730
      [(1622, [1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621]),
       (1730, [1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723])]
      1545 76235651 = some 75027913 := by
  decide +kernel

private theorem cert11 :
    verify 1918
      [(1824, [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823]),
       (1918, [1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913])]
      1730 75027913 = some 74046958 := by
  decide +kernel

private theorem cert12 :
    verify 2110
      [(2012, [1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011]),
       (2110, [2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099])]
      1918 74046958 = some 73170966 := by
  decide +kernel

private theorem cert13 :
    verify 2294
      [(2206, [2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203]),
       (2294, [2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293])]
      2110 73170966 = some 72377553 := by
  decide +kernel

private theorem cert14 :
    verify 2528
      [(2399, [2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399]),
       (2528, [2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521])]
      2294 72377553 = some 71536812 := by
  decide +kernel

private theorem cert15 :
    verify 2725
      [(2627, [2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621]),
       (2725, [2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719])]
      2528 71536812 = some 70780228 := by
  decide +kernel

private theorem cert16 :
    verify 2997
      [(2856, [2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851]),
       (2997, [2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971])]
      2725 70780228 = some 69989277 := by
  decide +kernel

private theorem cert17 :
    verify 3256
      [(3123, [2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121]),
       (3256, [3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253])]
      2997 69989277 = some 69319616 := by
  decide +kernel

private theorem cert18 :
    verify 3515
      [(3373, [3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373]),
       (3515, [3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511])]
      3256 69319616 = some 68686275 := by
  decide +kernel

private theorem cert19 :
    verify 3633
      [(3633, [3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631])]
      3515 68686275 = some 68340801 := by
  decide +kernel

private theorem cert20 :
    verify 3785
      [(3785, [3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779])]
      3633 68340801 = some 68009812 := by
  decide +kernel

private theorem cert21 :
    verify 3937
      [(3937, [3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931])]
      3785 68009812 = some 67659019 := by
  decide +kernel

private theorem cert22 :
    verify 4114
      [(4114, [3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111])]
      3937 67659019 = some 67324159 := by
  decide +kernel

private theorem cert23 :
    verify 4286
      [(4286, [4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283])]
      4114 67324159 = some 66972978 := by
  decide +kernel

private theorem cert24 :
    verify 4477
      [(4477, [4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463])]
      4286 66972978 = some 66683405 := by
  decide +kernel

private theorem cert25 :
    verify 4643
      [(4643, [4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643])]
      4477 66683405 = some 66391431 := by
  decide +kernel

private theorem cert26 :
    verify 4818
      [(4818, [4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817])]
      4643 66391431 = some 66083593 := by
  decide +kernel

private theorem cert27 :
    verify 5010
      [(5010, [4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009])]
      4818 66083593 = some 65789716 := by
  decide +kernel

private theorem cert28 :
    verify 5202
      [(5202, [5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197])]
      5010 65789716 = some 65519554 := by
  decide +kernel

private theorem cert29 :
    verify 5390
      [(5390, [5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387])]
      5202 65519554 = some 65297057 := by
  decide +kernel

private theorem cert30 :
    verify 5549
      [(5549, [5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531])]
      5390 65297057 = some 65034559 := by
  decide +kernel

private theorem cert31 :
    verify 5741
      [(5741, [5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741])]
      5549 65034559 = some 64770306 := by
  decide +kernel

private theorem cert32 :
    verify 5933
      [(5933, [5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927])]
      5741 64770306 = some 64504644 := by
  decide +kernel

private theorem cert33 :
    verify 6125
      [(6125, [5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121])]
      5933 64504644 = some 64302135 := by
  decide +kernel

private theorem cert34 :
    verify 6317
      [(6317, [6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317])]
      6125 64302135 = some 64054789 := by
  decide +kernel

private theorem cert35 :
    verify 6509
      [(6509, [6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491])]
      6317 64054789 = some 63854866 := by
  decide +kernel

private theorem cert36 :
    verify 6701
      [(6701, [6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701])]
      6509 63854866 = some 63642686 := by
  decide +kernel

private theorem cert37 :
    verify 6893
      [(6893, [6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883])]
      6701 63642686 = some 63437052 := by
  decide +kernel

private theorem cert38 :
    verify 7085
      [(7085, [6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079])]
      6893 63437052 = some 63228531 := by
  decide +kernel

private theorem cert39 :
    verify 7277
      [(7277, [7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253])]
      7085 63228531 = some 63061542 := by
  decide +kernel

private theorem cert40 :
    verify 7469
      [(7469, [7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459])]
      7277 63061542 = some 62916216 := by
  decide +kernel

private theorem cert41 :
    verify 7661
      [(7661, [7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649])]
      7469 62916216 = some 62700107 := by
  decide +kernel

private theorem cert42 :
    verify 7853
      [(7853, [7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853])]
      7661 62700107 = some 62530403 := by
  decide +kernel

private theorem cert43 :
    verify 8045
      [(8045, [7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039])]
      7853 62530403 = some 62380917 := by
  decide +kernel

private theorem cert44 :
    verify 8237
      [(8237, [8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237])]
      8045 62380917 = some 62205016 := by
  decide +kernel

private theorem cert45 :
    verify 8429
      [(8429, [8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429])]
      8237 62205016 = some 62055909 := by
  decide +kernel

private theorem cert46 :
    verify 8621
      [(8621, [8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609])]
      8429 62055909 = some 61925019 := by
  decide +kernel

private theorem cert47 :
    verify 8813
      [(8813, [8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807])]
      8621 61925019 = some 61747504 := by
  decide +kernel

private theorem cert48 :
    verify 9005
      [(9005, [8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001])]
      8813 61747504 = some 61602011 := by
  decide +kernel

private theorem cert49 :
    verify 9197
      [(9197, [9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187])]
      9005 61602011 = some 61459960 := by
  decide +kernel

private theorem cert50 :
    verify 9389
      [(9389, [9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377])]
      9197 61459960 = some 61321120 := by
  decide +kernel

private theorem cert51 :
    verify 9581
      [(9581, [9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551])]
      9389 61321120 = some 61172307 := by
  decide +kernel

private theorem cert52 :
    verify 9773
      [(9773, [9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769])]
      9581 61172307 = some 61033423 := by
  decide +kernel

private theorem cert53 :
    verify 9965
      [(9965, [9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949])]
      9773 61033423 = some 60897434 := by
  decide +kernel

private theorem cert54 :
    verify 10157
      [(10157, [9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151])]
      9965 60897434 = some 60782667 := by
  decide +kernel

private theorem cert55 :
    verify 10373
      [(10349, [10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343]),
       (10373, [10357, 10369])]
      10157 60782667 = some 60628902 := by
  decide +kernel

/-- The checked brackets cover every floor in the short range of Dusart 2010
page 11 Theorem 6.12. -/
private theorem brackets {n : ℕ} (hn : 2 ≤ n) (hEnd : n < 10373) :
    ∃ stop : ℕ, n < stop ∧
      ∃ bound : ℕ, productAt n ≤ (bound : ℝ)/10^9 ∧ checkedBound bound (logCap stop) = true := by
  have h0 := verify_sound productAt_two cert0
  have h1 := verify_sound h0.1 cert1
  have h2 := verify_sound h1.1 cert2
  have h3 := verify_sound h2.1 cert3
  have h4 := verify_sound h3.1 cert4
  have h5 := verify_sound h4.1 cert5
  have h6 := verify_sound h5.1 cert6
  have h7 := verify_sound h6.1 cert7
  have h8 := verify_sound h7.1 cert8
  have h9 := verify_sound h8.1 cert9
  have h10 := verify_sound h9.1 cert10
  have h11 := verify_sound h10.1 cert11
  have h12 := verify_sound h11.1 cert12
  have h13 := verify_sound h12.1 cert13
  have h14 := verify_sound h13.1 cert14
  have h15 := verify_sound h14.1 cert15
  have h16 := verify_sound h15.1 cert16
  have h17 := verify_sound h16.1 cert17
  have h18 := verify_sound h17.1 cert18
  have h19 := verify_sound h18.1 cert19
  have h20 := verify_sound h19.1 cert20
  have h21 := verify_sound h20.1 cert21
  have h22 := verify_sound h21.1 cert22
  have h23 := verify_sound h22.1 cert23
  have h24 := verify_sound h23.1 cert24
  have h25 := verify_sound h24.1 cert25
  have h26 := verify_sound h25.1 cert26
  have h27 := verify_sound h26.1 cert27
  have h28 := verify_sound h27.1 cert28
  have h29 := verify_sound h28.1 cert29
  have h30 := verify_sound h29.1 cert30
  have h31 := verify_sound h30.1 cert31
  have h32 := verify_sound h31.1 cert32
  have h33 := verify_sound h32.1 cert33
  have h34 := verify_sound h33.1 cert34
  have h35 := verify_sound h34.1 cert35
  have h36 := verify_sound h35.1 cert36
  have h37 := verify_sound h36.1 cert37
  have h38 := verify_sound h37.1 cert38
  have h39 := verify_sound h38.1 cert39
  have h40 := verify_sound h39.1 cert40
  have h41 := verify_sound h40.1 cert41
  have h42 := verify_sound h41.1 cert42
  have h43 := verify_sound h42.1 cert43
  have h44 := verify_sound h43.1 cert44
  have h45 := verify_sound h44.1 cert45
  have h46 := verify_sound h45.1 cert46
  have h47 := verify_sound h46.1 cert47
  have h48 := verify_sound h47.1 cert48
  have h49 := verify_sound h48.1 cert49
  have h50 := verify_sound h49.1 cert50
  have h51 := verify_sound h50.1 cert51
  have h52 := verify_sound h51.1 cert52
  have h53 := verify_sound h52.1 cert53
  have h54 := verify_sound h53.1 cert54
  have h55 := verify_sound h54.1 cert55
  by_cases h0_55 : n < 5010
  · by_cases h0_27 : n < 2294
    · by_cases h0_13 : n < 1011
      · by_cases h0_6 : n < 456
        · by_cases h0_3 : n < 121
          · by_cases h0_1 : n < 32
            · exact h0.2 n (by omega) (by omega)
            · exact h1.2 n (by omega) (by omega)
          · by_cases h2_3 : n < 278
            · exact h2.2 n (by omega) (by omega)
            · exact h3.2 n (by omega) (by omega)
        · by_cases h4_6 : n < 847
          · by_cases h4_5 : n < 644
            · exact h4.2 n (by omega) (by omega)
            · exact h5.2 n (by omega) (by omega)
          · exact h6.2 n (by omega) (by omega)
      · by_cases h7_13 : n < 1730
        · by_cases h7_10 : n < 1423
          · by_cases h7_8 : n < 1212
            · exact h7.2 n (by omega) (by omega)
            · exact h8.2 n (by omega) (by omega)
          · by_cases h9_10 : n < 1545
            · exact h9.2 n (by omega) (by omega)
            · exact h10.2 n (by omega) (by omega)
        · by_cases h11_13 : n < 2110
          · by_cases h11_12 : n < 1918
            · exact h11.2 n (by omega) (by omega)
            · exact h12.2 n (by omega) (by omega)
          · exact h13.2 n (by omega) (by omega)
    · by_cases h14_27 : n < 3785
      · by_cases h14_20 : n < 3256
        · by_cases h14_17 : n < 2725
          · by_cases h14_15 : n < 2528
            · exact h14.2 n (by omega) (by omega)
            · exact h15.2 n (by omega) (by omega)
          · by_cases h16_17 : n < 2997
            · exact h16.2 n (by omega) (by omega)
            · exact h17.2 n (by omega) (by omega)
        · by_cases h18_20 : n < 3633
          · by_cases h18_19 : n < 3515
            · exact h18.2 n (by omega) (by omega)
            · exact h19.2 n (by omega) (by omega)
          · exact h20.2 n (by omega) (by omega)
      · by_cases h21_27 : n < 4477
        · by_cases h21_24 : n < 4114
          · by_cases h21_22 : n < 3937
            · exact h21.2 n (by omega) (by omega)
            · exact h22.2 n (by omega) (by omega)
          · by_cases h23_24 : n < 4286
            · exact h23.2 n (by omega) (by omega)
            · exact h24.2 n (by omega) (by omega)
        · by_cases h25_27 : n < 4818
          · by_cases h25_26 : n < 4643
            · exact h25.2 n (by omega) (by omega)
            · exact h26.2 n (by omega) (by omega)
          · exact h27.2 n (by omega) (by omega)
  · by_cases h28_55 : n < 7661
    · by_cases h28_41 : n < 6317
      · by_cases h28_34 : n < 5741
        · by_cases h28_31 : n < 5390
          · by_cases h28_29 : n < 5202
            · exact h28.2 n (by omega) (by omega)
            · exact h29.2 n (by omega) (by omega)
          · by_cases h30_31 : n < 5549
            · exact h30.2 n (by omega) (by omega)
            · exact h31.2 n (by omega) (by omega)
        · by_cases h32_34 : n < 6125
          · by_cases h32_33 : n < 5933
            · exact h32.2 n (by omega) (by omega)
            · exact h33.2 n (by omega) (by omega)
          · exact h34.2 n (by omega) (by omega)
      · by_cases h35_41 : n < 7085
        · by_cases h35_38 : n < 6701
          · by_cases h35_36 : n < 6509
            · exact h35.2 n (by omega) (by omega)
            · exact h36.2 n (by omega) (by omega)
          · by_cases h37_38 : n < 6893
            · exact h37.2 n (by omega) (by omega)
            · exact h38.2 n (by omega) (by omega)
        · by_cases h39_41 : n < 7469
          · by_cases h39_40 : n < 7277
            · exact h39.2 n (by omega) (by omega)
            · exact h40.2 n (by omega) (by omega)
          · exact h41.2 n (by omega) (by omega)
    · by_cases h42_55 : n < 9005
      · by_cases h42_48 : n < 8429
        · by_cases h42_45 : n < 8045
          · by_cases h42_43 : n < 7853
            · exact h42.2 n (by omega) (by omega)
            · exact h43.2 n (by omega) (by omega)
          · by_cases h44_45 : n < 8237
            · exact h44.2 n (by omega) (by omega)
            · exact h45.2 n (by omega) (by omega)
        · by_cases h46_48 : n < 8813
          · by_cases h46_47 : n < 8621
            · exact h46.2 n (by omega) (by omega)
            · exact h47.2 n (by omega) (by omega)
          · exact h48.2 n (by omega) (by omega)
      · by_cases h49_55 : n < 9773
        · by_cases h49_52 : n < 9389
          · by_cases h49_50 : n < 9197
            · exact h49.2 n (by omega) (by omega)
            · exact h50.2 n (by omega) (by omega)
          · by_cases h51_52 : n < 9581
            · exact h51.2 n (by omega) (by omega)
            · exact h52.2 n (by omega) (by omega)
        · by_cases h53_55 : n < 10157
          · by_cases h53_54 : n < 9965
            · exact h53.2 n (by omega) (by omega)
            · exact h54.2 n (by omega) (by omega)
          · exact h55.2 n (by omega) (by omega)

/-- Dusart 2010 page 11 Theorem 6.12 for real x from two through 10372. -/
theorem small_mertens_product {x : ℝ} (hx : 2 ≤ x) (hxU : x ≤ 10372) :
    (∏ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
      exp (-eulerMascheroniConstant) / log x * (1 + 1 / (5 * log x ^ 2)) := by
  have hγ : (56145 / 100000 : ℝ) ≤ exp (-eulerMascheroniConstant) := by
    rw [exp_neg, ← one_div]
    exact (by norm_num : (56145 / 100000 : ℝ) ≤ 1 / 1.7810725).trans
      (one_div_le_one_div_of_le (exp_pos _) LeanLab.Helfgott2013.GammaFine.exp_gamma_lt.le)
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hu : ⌊x⌋₊ < 10373 := by
    have h := Nat.floor_le_of_le (n := 10372) hxU
    omega
  obtain ⟨stop, hs, w, hw, hc⟩ := brackets hn hu
  exact productAt_upper_of_bracket (by linarith) hγ hs hw hc

end LeanLab.ChenExplicit.DusartMertensFinite
