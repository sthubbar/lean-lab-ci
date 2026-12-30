/-
Split of prime_counting_bounds into its two explicit inequalities: a lower
bound for the prime count and an upper bound for the prime count. The target
statement is unchanged and is assembled from the two leaf statements below.
-/

import Mathlib
import LeanLab.LiuWang2002.RSMertens1122

open Real Finset Chebyshev MeasureTheory

namespace LeanLab.ChenExplicit.Decomp94

private theorem counting_integral_sandwich
    (hD : ∀ t : ℝ, 7713133853 ≤ t → |θ t-t| ≤ 0.01*t/log t^2)
    {y x : ℝ} (hy : 7713133853 ≤ y) (hyx : y ≤ x) (hly : 20000 ≤ log y) :
    let f := fun t : ℝ => t/log t^2
    0.98*(f x-f y) ≤ ∫ t in y..x, θ t/(t*log t^2) ∧
      (∫ t in y..x, θ t/(t*log t^2)) ≤ 1.02*(f x-f y) := by
  let f := fun t : ℝ => t/log t^2
  let g := fun t : ℝ => 1/log t^2 - 2/log t^3
  have hgC : ContinuousOn g (Set.uIcc y x) := by
    rw [Set.uIcc_of_le hyx]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    have h2 : log t ^ 2 ≠ 0 := pow_ne_zero _ hlog0
    have h3 : log t ^ 3 ≠ 0 := pow_ne_zero _ hlog0
    exact (show ContinuousAt g t by dsimp [g]; fun_prop).continuousWithinAt
  have hg : IntervalIntegrable g volume y x := hgC.intervalIntegrable
  have hθ : IntervalIntegrable (fun t : ℝ => θ t/(t*log t^2)) volume y x := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hyx]
    exact (integrableOn_theta_div_id_mul_log_sq x).mono_set
      (fun _ ht => ⟨by linarith [ht.1], ht.2⟩)
  have hI : ∫ t in y..x, g t = f x-f y := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hg
    intro t ht
    rw [Set.uIcc_of_le hyx] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlog0 : 0 < log t := log_pos (by linarith [ht.1])
    have hd := (hasDerivAt_id t).div ((hasDerivAt_log ht0.ne').pow 2)
      (pow_ne_zero 2 hlog0.ne')
    change HasDerivAt (id / log ^ 2) (g t) t
    convert hd using 1 <;> simp [g, id] <;>
      field_simp [ht0.ne', hlog0.ne'] <;> ring
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc y x) :
      0.98*g t ≤ θ t/(t*log t^2) ∧ θ t/(t*log t^2) ≤ 1.02*g t := by
    have ht0 : 0 < t := by linarith [ht.1]
    have hl := hly.trans (log_le_log (by linarith : 0 < y) ht.1)
    have hl0 : 0 < log t := by linarith
    have hθt := abs_le.mp (hD t (hy.trans ht.1))
    have h1 : 0.01*t/log t^2 ≤ 0.01*t := div_le_self (by positivity) (one_le_pow₀ (by linarith))
    have hθL : 0.99*t ≤ θ t := by linarith [hθt.1]
    have hθU : θ t ≤ 1.01*t := by linarith [hθt.2]
    have hf0 : 0 ≤ 1/log t^2 := by positivity
    have hgL : 0.999 * (1/log t^2) ≤ g t := by
      dsimp [g]
      have htwo : 2/log t ≤ 0.001 := (div_le_iff₀ hl0).mpr (by linarith)
      have h := mul_le_mul_of_nonneg_right htwo hf0
      have e : 2/log t^3 = (2/log t)*(1/log t^2) := by field_simp [hl0.ne']
      linarith
    have hgU : g t ≤ 1/log t^2 := by dsimp [g]; linarith [show 0 ≤ (2:ℝ)/log t^3 by positivity]
    constructor
    · calc
        _ ≤ 0.98*(1/log t^2) := mul_le_mul_of_nonneg_left hgU (by norm_num)
        _ ≤ 0.99*(1/log t^2) := mul_le_mul_of_nonneg_right (by norm_num) hf0
        _ = (0.99*t)/(t*log t^2) := by field_simp [ht0.ne',hl0.ne']
        _ ≤ _ := div_le_div_of_nonneg_right hθL (by positivity)
    · calc
        _ ≤ (1.01*t)/(t*log t^2) := div_le_div_of_nonneg_right hθU (by positivity)
        _ = 1.01*(1/log t^2) := by field_simp [ht0.ne',hl0.ne']
        _ ≤ 1.02*(0.999*(1/log t^2)) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hgL (by norm_num)
  have hIlo := intervalIntegral.integral_mono_on hyx (hg.const_mul (0.98 : ℝ)) hθ
    (fun t ht => (hpoint t ht).1)
  have hIhi := intervalIntegral.integral_mono_on hyx hθ (hg.const_mul (1.02 : ℝ))
    (fun t ht => (hpoint t ht).2)
  rw [intervalIntegral.integral_const_mul, hI] at hIlo hIhi
  exact ⟨hIlo, hIhi⟩

/-- For log x at least 40000, the Dusart theta estimate gives the
two-term prime counting bounds needed in BJS 2025 page 40 Lemma 42.
CONDITIONAL on Dusart 2010 page 6 Theorem 5.2 with k equal to two. -/
theorem prime_counting_of_dusart (hD : ∀ t : ℝ, 7713133853 ≤ t → |θ t-t| ≤ 0.01*t/log t^2)
    {x : ℝ} (hx : 0 < x) (hlog : 40000 ≤ log x) :
    x/log x + 0.9*x/log x^2 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x/log x + 1.1*x/log x^2 := by
  let L := log x
  let y := √x
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL : 40000 ≤ L := hlog
  have hx1 : 1 ≤ x := by rw [← exp_zero, ← exp_log hx]; exact exp_le_exp.mpr hL0.le
  have hypos : 0 < y := sqrt_pos_of_pos hx
  have hyl : log y = L/2 := log_sqrt hx.le
  have hyx : y ≤ x := (sqrt_le_left hx.le).mpr (by nlinarith)
  have hLy : (20000 : ℝ) ≤ log y := by rw [hyl]; linarith
  have hyE : exp 20000 ≤ y := (le_log_iff_exp_le hypos).mp hLy
  have hy : (7713133853 : ℝ) ≤ y := by
    have h := pow_div_factorial_le_exp (20000 : ℝ) (by norm_num) 3
    norm_num at h
    linarith
  have hy2 : 2 ≤ y := by linarith
  have hx2 : 2 ≤ x := hy2.trans hyx
  obtain ⟨hIlo, hIhi⟩ := counting_integral_sandwich hD hy hyx hLy
  let A := x/L^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hyA : y ≤ 0.01*A := by
    have h := pow_div_factorial_le_exp (L/2) (by positivity) 3
    have he : 100*L^2 ≤ exp (L/2) := by
      norm_num at h
      have hp := mul_le_mul_of_nonneg_right hL (sq_nonneg L)
      nlinarith
    have hye : y = exp (L/2) := by rw [← hyl, exp_log hypos]
    rw [← hye] at he
    dsimp only [A]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < L^2)).mpr
    have hc := mul_le_mul_of_nonneg_right he hypos.le
    have hs : y^2 = x := sq_sqrt hx.le
    nlinarith only [hc, hs]
  have hbase : y/log y^2 ≤ y := div_le_self hypos.le (one_le_pow₀ (by linarith))
  have hiX := primeCounting_eq_theta_div_log_add_integral hx2
  have hiY := primeCounting_eq_theta_div_log_add_integral hy2
  have hI {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t : ℝ => θ t/(t*log t^2)) volume a b := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hab]
    exact (integrableOn_theta_div_id_mul_log_sq b).mono_set
      (fun _ ht => ⟨ha.trans ht.1.le, ht.2⟩)
  have hjoin := intervalIntegral.integral_add_adjacent_intervals (hI le_rfl hy2) (hI hy2 hyx)
  have hpc : (Nat.primeCounting ⌊x⌋₊ : ℝ) = (Nat.primeCounting ⌊y⌋₊ : ℝ) +
      θ x/L - θ y/log y + ∫ t in y..x, θ t/(t*log t^2) := by
    dsimp [L]
    linarith only [hiX, hiY, hjoin]
  have hpx := abs_le.mp (hD x (hy.trans hyx))
  have hpy := abs_le.mp (hD y hy)
  have hp0 : 0 ≤ θ y/log y := div_nonneg (theta_nonneg _) (by linarith)
  have hpy2 : θ y/log y ≤ 2*y := by
    have h : (0.01*y)/log y^2 ≤ 0.01*y :=
      div_le_self (by positivity) (one_le_pow₀ (by linarith : 1 ≤ log y))
    have hi : θ y ≤ 1.01*y := by linarith [hpy.2]
    exact (div_le_div_of_nonneg_right hi (by linarith)).trans
      (div_le_self (by positivity) (by linarith) |>.trans (by linarith))
  have hequiv : 0.01*x/L^2 = 0.01*A := by dsimp [A]; ring
  change -(0.01*x/L^2) ≤ θ x-x ∧ θ x-x ≤ 0.01*x/L^2 at hpx
  rw [hequiv] at hpx
  have hprod := mul_le_mul_of_nonneg_left (show 1 ≤ L by linarith) (show 0 ≤ 0.01*A by positivity)
  have hpXlo : x/L-0.01*A ≤ θ x/L := by
    apply (le_div_iff₀ hL0).mpr
    rw [sub_mul, div_mul_cancel₀ _ hL0.ne']
    linarith [hpx.1]
  have hpXhi : θ x/L ≤ x/L+0.01*A := by
    apply (div_le_iff₀ hL0).mpr
    rw [add_mul, div_mul_cancel₀ _ hL0.ne']
    linarith [hpx.2]
  have hNy0 : 0 ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := Nat.cast_nonneg _
  have hNy : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ 2*y := by
    have hc : Nat.primeCounting ⌊y⌋₊ ≤ ⌊y⌋₊+1 := Nat.count_le Nat.Prime
    have hcR : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (⌊y⌋₊ : ℝ)+1 := by exact_mod_cast hc
    linarith [Nat.floor_le hypos.le]
  change 0.98*(A-y/log y^2) ≤ _ at hIlo
  change (∫ t in y..x, θ t/(t*log t^2)) ≤ 1.02*(A-y/log y^2) at hIhi
  constructor
  · change x/L+0.9*x/L^2 ≤ _
    rw [mul_div_assoc]
    change x/L+0.9*A ≤ _
    linarith only [hpc, hIlo, hbase, hpy2, hpXlo, hNy0, hyA, hA]
  · change _ ≤ x/L+1.1*x/L^2
    rw [mul_div_assoc]
    change _ ≤ x/L+1.1*A
    linarith only [hpc, hIhi, hp0, hpXhi, hNy, hyA, hA, show 0 ≤ y/log y^2 by positivity]

/-- The two-term lower comparison used for Rosser and Schoenfeld 1962 page 69 Theorem 2. -/
private theorem lower_from_two_terms {x L : ℝ} (hx : 0 < x) (hL : 40000 ≤ L) :
    x/(L-1/2) < x/L+0.9*x/L^2 := by
  have hL0 : 0 < L := by linarith
  rw [show x/L+0.9*x/L^2 = x*((L+0.9)/L^2) by field_simp]
  rw [div_eq_mul_one_div]
  apply mul_lt_mul_of_pos_left _ hx
  apply (div_lt_div_iff₀ (by linarith) (pow_pos hL0 2)).mpr
  nlinarith

/-- The two-term upper comparison used for Rosser and Schoenfeld 1962 page 69 Theorem 2. -/
private theorem upper_from_two_terms {x L : ℝ} (hx : 0 < x) (hL : 40000 ≤ L) :
    x/L+1.1*x/L^2 < x/(L-3/2) := by
  have hL0 : 0 < L := by linarith
  rw [show x/L+1.1*x/L^2 = x*((L+1.1)/L^2) by field_simp]
  rw [show x/(L-3/2) = x*(1/(L-3/2)) by ring]
  apply mul_lt_mul_of_pos_left _ hx
  apply (div_lt_div_iff₀ (pow_pos hL0 2) (by linarith)).mpr
  nlinarith

private theorem pos_of_prime_counting_scale {N : ℕ} (hL : (40000 : ℝ) ≤ log N) :
    (0 : ℝ) < N := by
  by_contra! h
  have hzero : N = 0 := by exact_mod_cast (le_antisymm h (Nat.cast_nonneg N))
  norm_num [hzero] at hL

/-- Rosser and Schoenfeld 1962 Theorem 2 lower bound at the BJS scale.
CONDITIONAL on Dusart 2010 page 6 Theorem 5.2 with k equal to two. -/
theorem prime_counting_bounds_lower (N : ℕ) (hL : (40000 : ℝ) ≤ log N) :
    (N : ℝ) / (log N - 1 / 2) < Nat.primeCounting N := by
  have hx := pos_of_prime_counting_scale hL
  have hp := prime_counting_of_dusart LeanLab.LiuWang2002.RSMertens1122.dusart_thm52_k2 hx hL
  rw [Nat.floor_natCast] at hp
  exact (lower_from_two_terms hx hL).trans_le hp.1

/-- Rosser and Schoenfeld 1962 Theorem 2 upper bound at the BJS scale.
CONDITIONAL on Dusart 2010 page 6 Theorem 5.2 with k equal to two. -/
theorem prime_counting_bounds_upper (N : ℕ) (hL : (40000 : ℝ) ≤ log N) :
    (Nat.primeCounting N : ℝ) < N / (log N - 3 / 2) := by
  have hx := pos_of_prime_counting_scale hL
  have hp := prime_counting_of_dusart LeanLab.LiuWang2002.RSMertens1122.dusart_thm52_k2 hx hL
  rw [Nat.floor_natCast] at hp
  exact hp.2.trans_lt (upper_from_two_terms hx hL)

/-- Assembly of the two inequalities into the exact target statement.
CONDITIONAL on the cited Dusart theta estimate. -/
theorem prime_counting_bounds_split (N : ℕ) (hL : (40000 : ℝ) ≤ log N) : (N : ℝ) / (log N - 1 / 2) < Nat.primeCounting N ∧ (Nat.primeCounting N : ℝ) < N / (log N - 3 / 2) := by
  exact ⟨prime_counting_bounds_lower N hL, prime_counting_bounds_upper N hL⟩

end LeanLab.ChenExplicit.Decomp94
