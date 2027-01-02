import LeanLab.RamareSaouter2003.Decomp290a
import LeanLab.LiuWang2002.Decomp352a

/-!
Split of `schoenfeld_upper`.

The upper bound for `psi Z - theta Z` is obtained in two stages. First the
prime-power decomposition bounds `psi Z - theta Z` by the three sums
`psi (sqrt Z)`, `psi (Z ^ (1/3))` and `psi (Z ^ (1/5))`. Then the range of `Z`
is divided into three intervals and on each interval a leaf bounds the sum of
those three terms by the target right hand side. The sealed statement in
`Decomp290a` is neither used nor assumed. No new definition, structure,
instance or notation is introduced.
-/

namespace LeanLab.RamareSaouter2003.Decomp290a

open Real Chebyshev Smooth Thm4Parts Thm4Literal Thm4Assembly L3Zeta L3Zeros Decomp290c

private lemma rpow_ge_of_pow_le_z8r4 {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) {n : ℕ}
    (hn : n ≠ 0) (h : c ^ n ≤ x) : c ≤ x ^ ((1 : ℝ) / n) := by
  have h' := Real.rpow_le_rpow (pow_nonneg hc n) h (by positivity : (0 : ℝ) ≤ 1 / n)
  have hc' : (c ^ n) ^ ((1 : ℝ) / n) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [show (n : ℝ) * (1 / n) = 1 by field_simp, Real.rpow_one]
  rwa [hc'] at h'

private lemma psi_le_1041_le100_z8r4 {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 100) :
    Chebyshev.psi r ≤ 1.041 * r := by
  have hlist : ((List.range 101).all (fun n => decide
      (Nat.lcmUpto n * 100 ^ n ≤ 283 ^ n))) = true := by
    decide +kernel
  have hrow : ∀ n, n ≤ 100 → Nat.lcmUpto n * 100 ^ n ≤ 283 ^ n := by
    intro n hn
    have hmem : n ∈ List.range 101 := List.mem_range.mpr (by omega)
    have hb := List.all_eq_true.mp hlist n hmem
    exact of_decide_eq_true hb
  have hlogbound : Real.log ((283 : ℝ) / 100) ≤ 1.041 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 283 / 100)]
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : (1.0418 : ℝ) ≤ Real.exp (0.041 : ℝ) := by
      have hs := Real.sum_le_exp_of_nonneg (x := (0.041 : ℝ)) (by norm_num : (0 : ℝ) ≤ 0.041) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
      norm_num at hs ⊢
      linarith
    have h3 : Real.exp (1.041 : ℝ) = Real.exp 1 * Real.exp (0.041 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [h3]
    have hp1 : (2.7182818283 : ℝ) * 1.0418 ≤ Real.exp 1 * 1.0418 :=
      mul_le_mul_of_nonneg_right h1.le (by norm_num)
    have hp2 : Real.exp 1 * 1.0418 ≤ Real.exp 1 * Real.exp (0.041 : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
    have hnum : (2.83 : ℝ) < 2.7182818283 * 1.0418 := by norm_num
    linarith [hp1, hp2, hnum]
  rw [Chebyshev.psi_eq_psi_coe_floor]
  set n := ⌊r⌋₊ with hn
  have hfl : n ≤ 100 := Nat.floor_le_of_le hr
  have hfr : (n : ℝ) ≤ r := Nat.floor_le hr0
  have hineq := hrow n hfl
  have hbound : (Nat.lcmUpto n : ℝ) ≤ ((283 : ℝ) / 100) ^ n := by
    have h' : (Nat.lcmUpto n : ℝ) * (100 : ℝ) ^ n ≤ (283 : ℝ) ^ n := by
      exact_mod_cast hineq
    rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (100 : ℝ) ^ n)]
    exact h'
  have hpos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  rw [Chebyshev.psi_eq_log_lcmUpto]
  have hlog := Real.log_le_log hpos hbound
  rw [Real.log_pow] at hlog
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : Real.log ((283 : ℝ) / 100) * (n : ℝ) ≤ 1.041 * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hlogbound hn0
  have h2 : (1.041 : ℝ) * (n : ℝ) ≤ 1.041 * r :=
    mul_le_mul_of_nonneg_left hfr (by norm_num)
  linarith

private lemma psi_le_theta_roots_z8r4 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : 100 ≤ y)
    (hy2 : y ≤ 10 ^ 4) :
    Chebyshev.psi y ≤ 1.001093 * y + 1.041 * (√y + y ^ (1 / 3 : ℝ) + y ^ (1 / 5 : ℝ)) := by
  have hCP := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi y
  have e2 : y ^ (2 : ℝ)⁻¹ = √y := by rw [Real.sqrt_eq_rpow]; norm_num
  have e3 : y ^ (3 : ℝ)⁻¹ = y ^ (1 / 3 : ℝ) := by norm_num
  have e5 : y ^ (5 : ℝ)⁻¹ = y ^ (1 / 5 : ℝ) := by norm_num
  rw [e2, e3, e5] at hCP
  have hypos : 0 < y := by linarith
  have hy4 : y ≤ 10000 := by norm_num at hy2 ⊢; exact hy2
  have hθ := LeanLab.LiuWang2002.Task352.theta_small y hypos (by norm_num at hy2 ⊢; linarith)
  set a := √y with ha
  set b := y ^ (1 / 3 : ℝ) with hb
  set c := y ^ (1 / 5 : ℝ) with hc
  have ha0 : 0 ≤ a := Real.sqrt_nonneg y
  have hb0 : 0 ≤ b := Real.rpow_nonneg hy0 _
  have hc0 : 0 ≤ c := Real.rpow_nonneg hy0 _
  have ha100 : a ≤ 100 := by
    rw [ha, Real.sqrt_le_left (by norm_num)]
    norm_num at hy4 ⊢; linarith
  have hb3 : b ^ 3 = y := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
  have hb100 : b ≤ 100 :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num : (0 : ℝ) ≤ 100)
      (by rw [hb3]; norm_num at hy4 ⊢; linarith)
  have hc5 : c ^ 5 = y := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
  have hc100 : c ≤ 100 :=
    le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num : (0 : ℝ) ≤ 100)
      (by rw [hc5]; norm_num at hy4 ⊢; linarith)
  have pa := psi_le_1041_le100_z8r4 ha0 ha100
  have pb := psi_le_1041_le100_z8r4 hb0 hb100
  have pc := psi_le_1041_le100_z8r4 hc0 hc100
  linarith [hCP, hθ, pa, pb, pc]

private lemma rpow_quarter_le_thirds_half_z8r4 {Z : ℝ} (hZ : 10 ^ 4 ≤ Z) :
    Z ^ (1 / 4 : ℝ) ≤ Z ^ (1 / 3 : ℝ) / 2 := by
  have hZ0 : 0 ≤ Z := by norm_num at hZ ⊢; linarith
  have hZpos : 0 < Z := by linarith
  have hroot : (2 : ℝ) ≤ Z ^ (1 / 12 : ℝ) :=
    rpow_ge_of_pow_le_z8r4 hZ0 (by norm_num) (n := 12) (by norm_num)
      (by norm_num at hZ ⊢; linarith)
  have hprod : Z ^ (1 / 3 : ℝ) = Z ^ (1 / 4 : ℝ) * Z ^ (1 / 12 : ℝ) := by
    rw [← Real.rpow_add hZpos]; norm_num
  have hq0 : 0 ≤ Z ^ (1 / 4 : ℝ) := Real.rpow_nonneg hZ0 _
  have hm := mul_le_mul_of_nonneg_left hroot hq0
  nlinarith [hm, hprod, hq0]

private lemma rpow_sixth_le_thirds_quarter_z8r4 {Z : ℝ} (hZ : 10 ^ 4 ≤ Z) :
    Z ^ (1 / 6 : ℝ) ≤ Z ^ (1 / 3 : ℝ) / 4 := by
  have hZ0 : 0 ≤ Z := by norm_num at hZ ⊢; linarith
  have hZpos : 0 < Z := by linarith
  have hroot : (4 : ℝ) ≤ Z ^ (1 / 6 : ℝ) :=
    rpow_ge_of_pow_le_z8r4 hZ0 (by norm_num) (n := 6) (by norm_num)
      (by norm_num at hZ ⊢; linarith)
  have hprod : Z ^ (1 / 3 : ℝ) = Z ^ (1 / 6 : ℝ) * Z ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hZpos]; norm_num
  have hq0 : 0 ≤ Z ^ (1 / 6 : ℝ) := Real.rpow_nonneg hZ0 _
  have hm := mul_le_mul_of_nonneg_left hroot hq0
  nlinarith [hm, hprod, hq0]

private lemma rpow_tenth_le_thirds_quarter_z8r4 {Z : ℝ} (hZ : 10 ^ 4 ≤ Z) :
    Z ^ (1 / 10 : ℝ) ≤ Z ^ (1 / 3 : ℝ) / 4 := by
  have hZ0 : 0 ≤ Z := by norm_num at hZ ⊢; linarith
  have hZpos : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by norm_num at hZ ⊢; linarith
  have hroot6 : (4 : ℝ) ≤ Z ^ (1 / 6 : ℝ) :=
    rpow_ge_of_pow_le_z8r4 hZ0 (by norm_num) (n := 6) (by norm_num)
      (by norm_num at hZ ⊢; linarith)
  have hroot : (4 : ℝ) ≤ Z ^ (7 / 30 : ℝ) := by
    have hmono := Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num : (1 / 6 : ℝ) ≤ 7 / 30)
    linarith
  have hprod : Z ^ (1 / 3 : ℝ) = Z ^ (1 / 10 : ℝ) * Z ^ (7 / 30 : ℝ) := by
    rw [← Real.rpow_add hZpos]; norm_num
  have hq0 : 0 ≤ Z ^ (1 / 10 : ℝ) := Real.rpow_nonneg hZ0 _
  have hm := mul_le_mul_of_nonneg_left hroot hq0
  nlinarith [hm, hprod, hq0]

private lemma rpow_fifth_le_thirds_half_z8r4 {Z : ℝ} (hZ : 10 ^ 4 ≤ Z) :
    Z ^ (1 / 5 : ℝ) ≤ Z ^ (1 / 3 : ℝ) / 2 := by
  have hZ0 : 0 ≤ Z := by norm_num at hZ ⊢; linarith
  have hZpos : 0 < Z := by linarith
  have hZsq : (32768 : ℝ) ≤ Z ^ 2 := by
    have h := mul_le_mul hZ hZ (by norm_num : (0 : ℝ) ≤ 10 ^ 4) (by norm_num at hZ ⊢; linarith)
    norm_num at h ⊢; linarith
  have hroot : (2 : ℝ) ≤ Z ^ (2 / 15 : ℝ) := by
    have hs : (2 : ℝ) ≤ (Z ^ 2) ^ (1 / 15 : ℝ) :=
      rpow_ge_of_pow_le_z8r4 (by positivity) (by norm_num) (n := 15) (by norm_num)
        (by norm_num at hZsq ⊢; linarith)
    have heq : (Z ^ 2) ^ (1 / 15 : ℝ) = Z ^ (2 / 15 : ℝ) := by
      rw [← Real.rpow_natCast Z 2, ← Real.rpow_mul hZ0]; norm_num
    linarith [hs, heq]
  have hprod : Z ^ (1 / 3 : ℝ) = Z ^ (1 / 5 : ℝ) * Z ^ (2 / 15 : ℝ) := by
    rw [← Real.rpow_add hZpos]; norm_num
  have hq0 : 0 ≤ Z ^ (1 / 5 : ℝ) := Real.rpow_nonneg hZ0 _
  have hm := mul_le_mul_of_nonneg_left hroot hq0
  nlinarith [hm, hprod, hq0]

private lemma rpow_half_le_tenth_z8r4 {t : ℝ} (ht : 100 ≤ t) :
    t ^ (1 / 2 : ℝ) ≤ t / 10 := by
  have ht0 : 0 ≤ t := by linarith
  have hrt : (10 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
    rpow_ge_of_pow_le_z8r4 ht0 (by norm_num) (n := 2) (by norm_num)
      (by norm_num at ht ⊢; linarith)
  have hsq : (t ^ (1 / 2 : ℝ)) ^ 2 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
  have hh0 : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht0 _
  nlinarith [mul_le_mul_of_nonneg_left hrt hh0, hsq]

private lemma rpow_third_le_sixteenth_z8r4 {t : ℝ} (ht : 64 ≤ t) :
    t ^ (1 / 3 : ℝ) ≤ t / 16 := by
  have ht0 : 0 ≤ t := by linarith
  have hrt : (4 : ℝ) ≤ t ^ (1 / 3 : ℝ) :=
    rpow_ge_of_pow_le_z8r4 ht0 (by norm_num) (n := 3) (by norm_num)
      (by norm_num at ht ⊢; linarith)
  have hcube : (t ^ (1 / 3 : ℝ)) ^ 3 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
  have hh0 : 0 ≤ t ^ (1 / 3 : ℝ) := Real.rpow_nonneg ht0 _
  have hsq : (16 : ℝ) ≤ (t ^ (1 / 3 : ℝ)) ^ 2 := by nlinarith [hrt, hh0]
  have hm := mul_le_mul_of_nonneg_right hsq hh0
  nlinarith [hm, hcube]

private lemma rpow_fifth_le_sixteenth_z8r4 {t : ℝ} (ht : 32 ≤ t) :
    t ^ (1 / 5 : ℝ) ≤ t / 16 := by
  have ht0 : 0 ≤ t := by linarith
  have hrt : (2 : ℝ) ≤ t ^ (1 / 5 : ℝ) :=
    rpow_ge_of_pow_le_z8r4 ht0 (by norm_num) (n := 5) (by norm_num)
      (by norm_num at ht ⊢; linarith)
  have hpow5 : (t ^ (1 / 5 : ℝ)) ^ 5 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
  have hh0 : 0 ≤ t ^ (1 / 5 : ℝ) := Real.rpow_nonneg ht0 _
  have h4 : (16 : ℝ) ≤ (t ^ (1 / 5 : ℝ)) ^ 4 := by
    have hm := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hrt 4
    norm_num at hm ⊢; linarith
  have hm := mul_le_mul_of_nonneg_right h4 hh0
  nlinarith [hm, hpow5]

/-- LEAF. Step one for the small interval: for `1 <= Z` with `Z <= 10^4`,
the sum of the three prime-power root sums is bounded by the target right hand
side. This is a bounded-range sum estimate and contains no `psi Z - theta Z`
difference. -/
theorem psi_roots_sum_le_small (Z : ℝ) (hZ : 1 ≤ Z) (hZb : Z ≤ 10 ^ 4) :
    ψ (√Z) + ψ (Z ^ (1 / 3 : ℝ)) + ψ (Z ^ (1 / 5 : ℝ)) ≤
      1.001093 * √Z + 3 * Z ^ (1 / 3 : ℝ) := by
  have hZpos : 0 < Z := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  set a := √Z with ha
  set b := Z ^ (1 / 3 : ℝ) with hb
  set c := Z ^ (1 / 5 : ℝ) with hc
  have ha0 : 0 ≤ a := Real.sqrt_nonneg Z
  have hb0 : 0 ≤ b := Real.rpow_nonneg hZ0 _
  have hc0 : 0 ≤ c := Real.rpow_nonneg hZ0 _
  have ha100 : a ≤ 100 := by
    rw [ha, Real.sqrt_le_left (by norm_num)]
    norm_num at hZb ⊢; linarith
  have hb3 : b ^ 3 = Z := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hZ0]; norm_num
  have hb100 : b ≤ 100 :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num : (0 : ℝ) ≤ 100)
      (by rw [hb3]; norm_num at hZb ⊢; linarith)
  have hc5 : c ^ 5 = Z := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hZ0]; norm_num
  have hc100 : c ≤ 100 :=
    le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num : (0 : ℝ) ≤ 100)
      (by rw [hc5]; norm_num at hZb ⊢; linarith)
  have pa := psi_le_1041_le100_z8r4 ha0 ha100
  have pb := psi_le_1041_le100_z8r4 hb0 hb100
  have pc := psi_le_1041_le100_z8r4 hc0 hc100
  have hcb : c ≤ b := by
    rw [hb, hc]
    exact Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)
  have hroot6 : Z ^ (1 / 6 : ℝ) ≤ 5 := by
    have hpow : Z ≤ (5 : ℝ) ^ 6 := by norm_num at hZb ⊢; linarith
    have h' := Real.rpow_le_rpow hZ0 hpow (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have h5 : (((5 : ℝ) ^ 6) ^ (1 / 6 : ℝ)) = 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    rwa [h5] at h'
  have hsplit : Z ^ (1 / 2 : ℝ) = Z ^ (1 / 3 : ℝ) * Z ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hZpos]; norm_num
  have ha_le : a ≤ 5 * b := by
    rw [ha, Real.sqrt_eq_rpow, hb, hsplit]
    have hm := mul_le_mul_of_nonneg_left hroot6 hb0
    linarith
  have hstep : 1.041 * (a + b + c) ≤ 1.001093 * a + 3 * b := by
    have h1 : 0.039907 * a ≤ 0.039907 * (5 * b) :=
      mul_le_mul_of_nonneg_left ha_le (by norm_num)
    have h2 : 1.041 * c ≤ 1.041 * b :=
      mul_le_mul_of_nonneg_left hcb (by norm_num)
    nlinarith [h1, h2, hb0]
  have hsum : ψ a + ψ b + ψ c ≤ 1.041 * (a + b + c) := by linarith
  have hgoal : ψ a + ψ b + ψ c ≤ 1.001093 * a + 3 * b := le_trans hsum hstep
  simpa [ha, hb, hc] using hgoal

/-- LEAF. Step two for the middle interval: for `10^4 <= Z` with
`Z <= 10^8`, the sum of the three prime-power root sums is bounded by the
target right hand side. This is a bounded-range sum estimate and contains no
`psi Z - theta Z` difference. -/
theorem psi_roots_sum_le_mid (Z : ℝ) (hZ : 10 ^ 4 ≤ Z) (hZb : Z ≤ 10 ^ 8) :
    ψ (√Z) + ψ (Z ^ (1 / 3 : ℝ)) + ψ (Z ^ (1 / 5 : ℝ)) ≤
      1.001093 * √Z + 3 * Z ^ (1 / 3 : ℝ) := by
  have hZpos : 0 < Z := by norm_num at hZ ⊢; linarith
  have hZ0 : 0 ≤ Z := by linarith
  set a := √Z with ha
  set b := Z ^ (1 / 3 : ℝ) with hb
  set c := Z ^ (1 / 5 : ℝ) with hc
  have ha0 : 0 ≤ a := Real.sqrt_nonneg Z
  have hb0 : 0 ≤ b := Real.rpow_nonneg hZ0 _
  have hc0 : 0 ≤ c := Real.rpow_nonneg hZ0 _
  have ha100 : 100 ≤ a := by
    rw [ha, show (100 : ℝ) = √(10000 : ℝ) by
      rw [show (10000 : ℝ) = (100 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    norm_num at hZ ⊢; linarith
  have hb3 : b ^ 3 = Z := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hZ0]; norm_num
  have hc5 : c ^ 5 = Z := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hZ0]; norm_num
  have hsqrt_a : √a = Z ^ (1 / 4 : ℝ) := by
    rw [ha, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hZ0]; norm_num
  have hcube_a : a ^ (1 / 3 : ℝ) = Z ^ (1 / 6 : ℝ) := by
    rw [ha, Real.sqrt_eq_rpow, ← Real.rpow_mul hZ0]; norm_num
  have hfifth_a : a ^ (1 / 5 : ℝ) = Z ^ (1 / 10 : ℝ) := by
    rw [ha, Real.sqrt_eq_rpow, ← Real.rpow_mul hZ0]; norm_num
  by_cases hmid : Z ≤ 10 ^ 6
  · have ha4 : a ≤ 10 ^ 4 := by
      rw [ha, Real.sqrt_le_left (by norm_num)]
      norm_num at hmid ⊢; linarith
    have hb100 : b ≤ 100 := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num : (0 : ℝ) ≤ 100)
      rw [hb3]; norm_num at hmid ⊢; linarith
    have hc100 : c ≤ 100 := by
      apply le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num : (0 : ℝ) ≤ 100)
      rw [hc5]; norm_num at hZb ⊢; linarith
    have hpa := psi_le_theta_roots_z8r4 ha0 ha100 ha4
    have hpb := psi_le_1041_le100_z8r4 hb0 hb100
    have hpc := psi_le_1041_le100_z8r4 hc0 hc100
    have h1 : √a ≤ b / 2 := by
      rw [hsqrt_a, hb]
      exact rpow_quarter_le_thirds_half_z8r4 hZ
    have h2 : a ^ (1 / 3 : ℝ) ≤ b / 4 := by
      rw [hcube_a, hb]
      exact rpow_sixth_le_thirds_quarter_z8r4 hZ
    have h3 : a ^ (1 / 5 : ℝ) ≤ b / 4 := by
      rw [hfifth_a, hb]
      exact rpow_tenth_le_thirds_quarter_z8r4 hZ
    have h4 : c ≤ b / 2 := by
      rw [hc, hb]
      exact rpow_fifth_le_thirds_half_z8r4 hZ
    have hsumroot : 1.041 * (√a + a ^ (1 / 3 : ℝ) + a ^ (1 / 5 : ℝ) + b + c) ≤ 3 * b := by
      have hm1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1.041)
      have hm2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1.041)
      have hm3 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1.041)
      have hm4 := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 1.041)
      nlinarith [hm1, hm2, hm3, hm4, hb0]
    have hgoal : ψ a + ψ b + ψ c ≤ 1.001093 * a + 3 * b := by
      linarith [hpa, hpb, hpc, hsumroot]
    simpa [ha, hb, hc] using hgoal
  · have hZ6 : 10 ^ 6 < Z := lt_of_not_ge hmid
    have ha4 : a ≤ 10 ^ 4 := by
      rw [ha, Real.sqrt_le_left (by norm_num)]
      norm_num at hZb ⊢; linarith
    have hb100 : 100 ≤ b := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hb0
      rw [show (100 : ℝ) ^ 3 = 10 ^ 6 by norm_num]
      rw [hb3]; linarith
    have hb4 : b ≤ 10 ^ 4 := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num : (0 : ℝ) ≤ 10 ^ 4)
      rw [hb3]; norm_num at hZb ⊢; linarith
    have hc100 : c ≤ 100 := by
      apply le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num : (0 : ℝ) ≤ 100)
      rw [hc5]; norm_num at hZb ⊢; linarith
    have hpa := psi_le_theta_roots_z8r4 ha0 ha100 ha4
    have hpb := psi_le_theta_roots_z8r4 hb0 hb100 hb4
    have hpc := psi_le_1041_le100_z8r4 hc0 hc100
    have h1 : √a ≤ b / 2 := by
      rw [hsqrt_a, hb]
      exact rpow_quarter_le_thirds_half_z8r4 hZ
    have h2 : a ^ (1 / 3 : ℝ) ≤ b / 4 := by
      rw [hcube_a, hb]
      exact rpow_sixth_le_thirds_quarter_z8r4 hZ
    have h3 : a ^ (1 / 5 : ℝ) ≤ b / 4 := by
      rw [hfifth_a, hb]
      exact rpow_tenth_le_thirds_quarter_z8r4 hZ
    have h4 : √b ≤ b / 10 := by
      rw [Real.sqrt_eq_rpow]
      exact rpow_half_le_tenth_z8r4 (by linarith)
    have h5 : b ^ (1 / 3 : ℝ) ≤ b / 16 :=
      rpow_third_le_sixteenth_z8r4 (by linarith)
    have h6 : b ^ (1 / 5 : ℝ) ≤ b / 16 :=
      rpow_fifth_le_sixteenth_z8r4 (by linarith)
    have h7 : c ≤ b / 2 := by
      rw [hc, hb]
      exact rpow_fifth_le_thirds_half_z8r4 hZ
    have hsumroot :
        1.041 * (√a + a ^ (1 / 3 : ℝ) + a ^ (1 / 5 : ℝ) + √b + b ^ (1 / 3 : ℝ) +
          b ^ (1 / 5 : ℝ) + c) ≤ 1.998907 * b := by
      have hm1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1.041)
      have hm2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1.041)
      have hm3 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1.041)
      have hm4 := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 1.041)
      have hm5 := mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 1.041)
      have hm6 := mul_le_mul_of_nonneg_left h6 (by norm_num : (0 : ℝ) ≤ 1.041)
      have hm7 := mul_le_mul_of_nonneg_left h7 (by norm_num : (0 : ℝ) ≤ 1.041)
      nlinarith [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hb0]
    have hgoal : ψ a + ψ b + ψ c ≤ 1.001093 * a + 3 * b := by
      linarith [hpa, hpb, hpc, hsumroot]
    simpa [ha, hb, hc] using hgoal

/-- LEAF. Step three for the large interval: for `10^8 <= Z`, the sum of the
three prime-power root sums is bounded by the target right hand side. This is
the large-argument sum estimate and contains no `psi Z - theta Z`
difference. -/
theorem psi_roots_sum_le_large (Z : ℝ) (hZ : 10 ^ 8 ≤ Z) :
    ψ (√Z) + ψ (Z ^ (1 / 3 : ℝ)) + ψ (Z ^ (1 / 5 : ℝ)) ≤
      1.001093 * √Z + 3 * Z ^ (1 / 3 : ℝ) := by
  sorry

/-- The sealed upper bound assembled from the three range leaves and the
prime-power decomposition. -/
theorem schoenfeld_upper_split (Z : ℝ) (hZ : 0 < Z) :
    ψ Z - θ Z ≤ 1.001093 * √Z + 3 * Z ^ (1 / 3 : ℝ) := by
  by_cases h1 : Z ≤ 1
  · rw [psi_eq_zero_of_le_one h1, theta_eq_zero_of_le_one h1, sub_self]
    have hsqrt : 0 ≤ √Z := Real.sqrt_nonneg Z
    have hrpow : 0 ≤ Z ^ (1 / 3 : ℝ) := Real.rpow_nonneg hZ.le _
    have hA : 0 ≤ 1.001093 * √Z := mul_nonneg (by norm_num) hsqrt
    have hB : 0 ≤ 3 * Z ^ (1 / 3 : ℝ) := mul_nonneg (by norm_num) hrpow
    linarith
  · have h1' : 1 ≤ Z := le_of_not_ge h1
    have hdecomp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi Z
    have e2 : Z ^ (2 : ℝ)⁻¹ = √Z := by rw [Real.sqrt_eq_rpow]; norm_num
    have e3 : Z ^ (3 : ℝ)⁻¹ = Z ^ (1 / 3 : ℝ) := by norm_num
    have e5 : Z ^ (5 : ℝ)⁻¹ = Z ^ (1 / 5 : ℝ) := by norm_num
    rw [e2, e3, e5] at hdecomp
    by_cases h2 : Z ≤ 10 ^ 4
    · exact le_trans hdecomp (psi_roots_sum_le_small Z h1' h2)
    · have h2' : 10 ^ 4 ≤ Z := le_of_not_ge h2
      by_cases h3 : Z ≤ 10 ^ 8
      · exact le_trans hdecomp (psi_roots_sum_le_mid Z h2' h3)
      · exact le_trans hdecomp (psi_roots_sum_le_large Z (le_of_not_ge h3))

end LeanLab.RamareSaouter2003.Decomp290a
