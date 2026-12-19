import Mathlib
import LeanLab.HelfgottMajor.SPLIT_logDeriv_zeta_left_short_le

/-!
Split of `SqShortLeftLeaves.logDeriv_zeta_left_short_main_le` in
`LeanLab.HelfgottMajor.SPLIT_logDeriv_zeta_left_short_le`.

We reduce `|t| ≤ 2` to `0 ≤ t ≤ 2` by complex conjugation symmetry, bound the Lipschitz
constants of the von Mangoldt Dirichlet series by `5` and the elementary expression by `6`
on `[0, 2]`, and evaluate the full expression on a 275-point midpoint grid of `[0, 2]`
with half-step `1/275`, giving `1.702 + 11 * (1/275) = 1.742 ≤ 1.78 - 1/27`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp457b
namespace SqShortLeftLeaves
open Complex
open scoped Real

private lemma cpow_nat_conj_F6104 (n : ℕ) (hn : n ≠ 0) (z : ℂ) :
    starRingEnd ℂ ((n : ℂ) ^ z) = (n : ℂ) ^ (starRingEnd ℂ z) := by
  have hre : 0 < ((n : ℂ)).re := by
    simp [Nat.pos_of_ne_zero hn]
  have harg : ((n : ℂ)).arg ≠ Real.pi := by
    have := Complex.arg_ofReal_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by norm_cast, this]
    exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ harg, Complex.conj_natCast]

private lemma lseries_vonMangoldt_conj_F6104 (z : ℂ) :
    starRingEnd ℂ (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z) =
    LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (starRingEnd ℂ z) := by
  unfold LSeries
  rw [Complex.conj_tsum]
  congr 1
  ext n
  unfold LSeries.term
  split_ifs with hn
  · simp
  · rw [map_div₀, Complex.conj_ofReal, cpow_nat_conj_F6104 n hn z]

private lemma tan_conj_F6104 (w : ℂ) :
    starRingEnd ℂ (Complex.tan w) = Complex.tan (starRingEnd ℂ w) := by
  rw [Complex.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos, map_div₀,
    Complex.sin_conj, Complex.cos_conj]

/-- LEAF: symmetry of the main expression under `t ↦ -t`, since complex conjugation preserves
the norm and maps `3/2 - t*I` to `3/2 + t*I`. -/
theorem logDeriv_zeta_left_short_main_neg_F6104 (t : ℝ) :
    ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - (-t : ℝ) * I)
      + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - (-t : ℝ) * I)
      + 1 / (2 * ((3 / 2 : ℂ) - (-t : ℝ) * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (-t : ℝ) * I) / 2)‖ =
    ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - t * I)
      + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t * I)
      + 1 / (2 * ((3 / 2 : ℂ) - t * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2)‖ := by
  set z : ℂ := (3 / 2 : ℂ) - t * I with hz_def
  have hz_conj : starRingEnd ℂ z = (3 / 2 : ℂ) - (-t : ℝ) * I := by
    rw [hz_def, map_sub, map_div₀, map_ofNat, map_ofNat, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring
  have harg_z : z.arg ≠ Real.pi := by
    have hre : 0 < z.re := by rw [hz_def]; simp
    intro h
    have hlt := Complex.arg_lt_pi_iff.mpr (Or.inl hre.le)
    linarith
  have harg_2pi : (2 * (π : ℂ)).arg ≠ Real.pi := by
    have hre : 0 < (2 * (π : ℂ)).re := by simp [Real.pi_pos]
    intro h
    have hlt := Complex.arg_lt_pi_iff.mpr (Or.inl hre.le)
    linarith
  have hconj_eq :
      starRingEnd ℂ
        (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z
          + Complex.log (2 * (π : ℂ)) - Complex.log z
          + 1 / (2 * z)
          + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * z / 2)) =
      LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - (-t : ℝ) * I)
        + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - (-t : ℝ) * I)
        + 1 / (2 * ((3 / 2 : ℂ) - (-t : ℝ) * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (-t : ℝ) * I) / 2) := by
    rw [map_add, map_add, map_sub, map_add, lseries_vonMangoldt_conj_F6104,
      ← Complex.log_conj _ harg_2pi, ← Complex.log_conj _ harg_z]
    simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal, tan_conj_F6104,
      hz_conj]
  rw [← hconj_eq, Complex.norm_conj]

private lemma vonMangoldt_abscissa_le_one_F6104 :
    LSeries.abscissaOfAbsConv
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ≤ (1 : ℝ) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  exact ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy)

private lemma vonMangoldt_vertical_hasDerivAt_F6104 (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => LSeries
        (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
        ((3 / 2 : ℂ) - u * I))
      (I * LSeries (LSeries.logMul
        (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)))
        ((3 / 2 : ℂ) - t * I)) t := by
  have hconv : LSeries.abscissaOfAbsConv
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
      < ((3 / 2 : ℂ) - t * I).re := by
    apply lt_of_le_of_lt vonMangoldt_abscissa_le_one_F6104
    exact_mod_cast (show (1 : ℝ) < ((3 / 2 : ℂ) - t * I).re by norm_num)
  have hz : HasDerivAt (fun u : ℝ => (3 / 2 : ℂ) - u * I) (-I) t := by
    have hreal : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t :=
      Complex.ofRealCLM.hasDerivAt
    convert (hreal.mul_const I).const_sub (3 / 2 : ℂ) using 1
    simp
  have h := (LSeries_hasDerivAt hconv).scomp t hz
  simpa only [Function.comp_def, smul_eq_mul, neg_mul_neg] using h

private lemma vonMangoldt_log_term_norm_F6104 (n : ℕ) (t : ℝ) :
    ‖LSeries.term (LSeries.logMul
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)))
      ((3 / 2 : ℂ) - t * I) n‖ =
      ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [hn, ↓reduceIte, LSeries.logMul, norm_mul, ← Complex.natCast_log,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n),
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    congr 1
    · ring
    · simp

private lemma vonMangoldt_log_summable_F6104 :
    Summable (fun n : ℕ =>
      ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hconv : LSeries.abscissaOfAbsConv
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
      < ((3 / 2 : ℂ) - (0 : ℝ) * I).re := by
    apply lt_of_le_of_lt vonMangoldt_abscissa_le_one_F6104
    exact_mod_cast (show (1 : ℝ) < ((3 / 2 : ℂ) - (0 : ℝ) * I).re by norm_num)
  have hs := (LSeriesSummable_logMul_of_lt_re hconv).norm
  simpa only [vonMangoldt_log_term_norm_F6104] using hs

private lemma vonMangoldt_vertical_deriv_norm_le_F6104 (t : ℝ) :
    ‖I * LSeries (LSeries.logMul
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)))
      ((3 / 2 : ℂ) - t * I)‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n /
        (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [norm_mul, Complex.norm_I, one_mul]
  have hs : Summable (fun n : ℕ => ‖LSeries.term (LSeries.logMul
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)))
      ((3 / 2 : ℂ) - t * I) n‖) := by
    simpa only [vonMangoldt_log_term_norm_F6104] using vonMangoldt_log_summable_F6104
  simpa only [LSeries, vonMangoldt_log_term_norm_F6104] using norm_tsum_le_tsum_norm hs

private lemma LSeries_ofReal_eq_ofReal_tsum (f : ℕ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    LSeries (fun n : ℕ => (f n : ℂ)) (r : ℂ) =
      Complex.ofReal (∑' n : ℕ, f n / (n : ℝ) ^ r) := by
  rw [Complex.ofReal_tsum]
  unfold LSeries
  congr 1
  ext n
  by_cases hn : n = 0
  · subst n
    simp [Real.zero_rpow hr]
  · simp only [LSeries.term_of_ne_zero hn, Complex.ofReal_div]
    rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    norm_cast

private lemma sum_ge_partial_add_integral
    (f : ℝ → ℝ) (m : ℕ)
    (anti : AntitoneOn f (Set.Ici (m : ℝ)))
    (integrable : MeasureTheory.IntegrableOn f (Set.Ioi (m : ℝ)))
    (nonneg : ∀ t ∈ Set.Ioi (m : ℝ), 0 ≤ f t) :
    (∑ n ∈ Finset.range m, f n) + (∫ x in Set.Ioi (m : ℝ), f x) ≤ ∑' n : ℕ, f n := by
  have hsumm : Summable (fun n : ℕ => f n) :=
    anti.summable_of_integrableOn_Ioi integrable nonneg
  have h := anti.integral_le_tsum_comp_add m hsumm nonneg
  have hsplit := hsumm.sum_add_tsum_nat_add m
  linarith

private lemma sum_le_partial_add_integral
    (f : ℝ → ℝ) (m : ℕ)
    (anti : AntitoneOn f (Set.Ici (m : ℝ)))
    (integrable : MeasureTheory.IntegrableOn f (Set.Ioi (m : ℝ)))
    (nonneg : ∀ t ∈ Set.Ioi (m : ℝ), 0 ≤ f t) :
    (∑' n : ℕ, f n) ≤ (∑ n ∈ Finset.range (m + 1), f n) + (∫ x in Set.Ioi (m : ℝ), f x) := by
  have hsumm : Summable (fun n : ℕ => f n) :=
    anti.summable_of_integrableOn_Ioi integrable nonneg
  have h := anti.tsum_comp_add_le_integral m integrable nonneg
  have hsplit := hsumm.sum_add_tsum_nat_add (m + 1)
  have h' : (∑' n : ℕ, f (n + (m + 1 : ℕ) : ℕ)) ≤ ∫ x in Set.Ioi (m : ℝ), f x := by
    simpa [Nat.add_assoc] using h
  linarith

private lemma hasDerivAt_F0 (x : ℝ) (hx : (4 : ℝ) ≤ x) :
    HasDerivAt (fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ))) (x ^ (-(3 / 2 : ℝ))) x := by
  have hx0 : x ≠ 0 := by linarith
  have hrw : (-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) = x ^ (-(3 / 2 : ℝ)) := by
    have h1 : x ^ (-(1 / 2 : ℝ) - 1) = x ^ (-(3 / 2 : ℝ)) := by
      congr 1
      norm_num
    rw [h1]
    ring
  have h := (Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2 : ℝ)) (Or.inl hx0)).const_mul (-2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)))
      ((-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1))) x := by
    simpa using h
  rwa [hrw] at h2



private lemma antitoneOn_f0 :
    AntitoneOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Set.Ici (4 : ℝ)) := by
  have h := Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (r := -(3 / 2 : ℝ)) (by norm_num : (-(3 / 2 : ℝ)) ≤ 0)
  refine h.mono ?_
  intro x hx
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hx

private lemma tendsto_F0 :
    Filter.Tendsto (fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds (0 : ℝ)) := by
  have h : Filter.Tendsto (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds (0 : ℝ)) := by
    have h0 := tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)
    simpa using h0
  have h1 := h.const_mul (-2 : ℝ)
  simpa [mul_comm] using h1

private lemma integral_f0 :
    ∫ x in Set.Ioi (4 : ℝ), x ^ (-(3 / 2 : ℝ)) = 1 := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)))
    (g' := fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (a := 4) (l := 0)
    (fun x hx => hasDerivAt_F0 x hx)
    (fun x hx => by
      have hxpos : 0 < x := by
        have := Set.mem_Ioi.mp hx
        linarith
      exact Real.rpow_nonneg hxpos.le _)
    tendsto_F0
  rw [h]
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow]
    norm_num
  rw [h4]
  norm_num

private lemma integrable_f0 :
    MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Set.Ioi (4 : ℝ)) := by
  exact integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2 : ℝ)) < -1) (by norm_num : (0 : ℝ) < 4)

private lemma nonneg_f0 : ∀ t ∈ Set.Ioi (4 : ℝ), 0 ≤ t ^ (-(3 / 2 : ℝ)) := by
  intro t ht
  have ht0 : 0 ≤ t := by
    have := Set.mem_Ioi.mp ht
    linarith
  exact Real.rpow_nonneg ht0 _

private lemma sqrt2_bounds : (1.41 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.42 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.42)]
    exact Real.sqrt_le_sqrt (by norm_num)

private lemma sqrt3_bounds : (1.73 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.74 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.73)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.74)]
    exact Real.sqrt_le_sqrt (by norm_num)

private lemma f0_two_bounds :
    (0.35 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) ∧ (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 0.36 := by
  have hs := sqrt2_bounds
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heq : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (2 * Real.sqrt 2) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have h : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h]
    rw [one_div]
  rw [heq]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [hs.2, hs0]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [hs.1, hs0]

private lemma f0_three_bounds :
    (0.19 : ℝ) ≤ (3 : ℝ) ^ (-(3 / 2 : ℝ)) ∧ (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 0.20 := by
  have hs := sqrt3_bounds
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have heq : (3 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (3 * Real.sqrt 3) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    have h : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h]
    rw [one_div]
  rw [heq]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [hs.2, hs0]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [hs.1, hs0]

private lemma Z0_lower :
    (2.54 : ℝ) ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
  have h := sum_ge_partial_add_integral (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) 4
    antitoneOn_f0 integrable_f0 nonneg_f0
  rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num] at h
  rw [integral_f0] at h
  have htsum : (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) =
      ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp [Real.zero_rpow]
    · have hnpos : (0 : ℝ) < n := by positivity
      rw [Real.rpow_neg hnpos.le, one_div]
  rw [htsum] at h
  have hpart : (∑ n ∈ Finset.range 4, (n : ℝ) ^ (-(3 / 2 : ℝ))) =
      1 + (2 : ℝ) ^ (-(3 / 2 : ℝ)) + (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    simp [Finset.sum_range_succ]
  rw [hpart] at h
  have h2 := f0_two_bounds.1
  have h3 := f0_three_bounds.1
  linarith

private lemma Z0_upper :
    (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 2.7 := by
  have h := sum_le_partial_add_integral (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) 4
    antitoneOn_f0 integrable_f0 nonneg_f0
  rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num] at h
  rw [integral_f0] at h
  have htsum : (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) =
      ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp [Real.zero_rpow]
    · have hnpos : (0 : ℝ) < n := by positivity
      rw [Real.rpow_neg hnpos.le, one_div]
  rw [htsum] at h
  have hpart : (∑ n ∈ Finset.range 5, (n : ℝ) ^ (-(3 / 2 : ℝ))) =
      1 + (2 : ℝ) ^ (-(3 / 2 : ℝ)) + (3 : ℝ) ^ (-(3 / 2 : ℝ)) + (4 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    simp [Finset.sum_range_succ]
  rw [hpart] at h
  have h2 := f0_two_bounds.2
  have h3 := f0_three_bounds.2
  have h4 : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    have hsq : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow]
      norm_num
    have h : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 4),
        Real.rpow_one, hsq]
      norm_num
    rw [h]
    norm_num
  rw [h4] at h
  linarith


private lemma hasDerivAt_f1 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log y * y ^ (-(3 / 2 : ℝ)))
      (x ^ (-(5 / 2 : ℝ)) * (1 - (3 / 2 : ℝ) * Real.log x)) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hlog := Real.hasDerivAt_log hx0
  have hrpow := Real.hasDerivAt_rpow_const (x := x) (p := -(3 / 2 : ℝ)) (Or.inl hx0)
  have hmul : HasDerivAt (fun y : ℝ => Real.log y * y ^ (-(3 / 2 : ℝ)))
      (x⁻¹ * x ^ (-(3 / 2 : ℝ)) + Real.log x * (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1))) x :=
    hlog.mul hrpow
  have hpow1 : x ^ (-(5 / 2 : ℝ)) = x⁻¹ * x ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(5 / 2 : ℝ)) = (-1) + (-(3 / 2 : ℝ)) by norm_num,
      Real.rpow_add hx, Real.rpow_neg_one]
  have hpow2 : x ^ (-(3 / 2 : ℝ) - 1) = x ^ (-(5 / 2 : ℝ)) := by
    congr 1
    norm_num
  have hd : x ^ (-(5 / 2 : ℝ)) * (1 - (3 / 2 : ℝ) * Real.log x) =
      x⁻¹ * x ^ (-(3 / 2 : ℝ)) + Real.log x * (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1)) := by
    rw [hpow1, hpow2, hpow1]
    ring
  rw [hd]
  exact hmul

private lemma antitoneOn_f1 :
    AntitoneOn (fun x : ℝ => Real.log x * x ^ (-(3 / 2 : ℝ))) (Set.Ici (4 : ℝ)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f := fun x : ℝ => Real.log x * x ^ (-(3 / 2 : ℝ)))
    (f' := fun x : ℝ => x ^ (-(5 / 2 : ℝ)) * (1 - (3 / 2 : ℝ) * Real.log x))
    (convex_Ici (4 : ℝ)) ?_ ?_ ?_
  · refine ContinuousOn.mul ?_ ?_
    · refine Real.continuousOn_log.mono ?_
      intro x hx
      have hx4 : (4 : ℝ) ≤ x := Set.mem_Ici.mp hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · refine ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl ?_)
      have hx4 : (4 : ℝ) ≤ x := Set.mem_Ici.mp hx
      exact ne_of_gt (by linarith)
  · intro x hx
    rw [interior_Ici] at hx
    have hxlt : (4 : ℝ) < x := hx
    exact (hasDerivAt_f1 x (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxlt : (4 : ℝ) < x := hx
    have hx4 : (4 : ℝ) ≤ x := le_of_lt hxlt
    have hlogx : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx4
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hxnonneg : 0 ≤ x ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hfac : 1 - (3 / 2 : ℝ) * Real.log x ≤ 0 := by
      rw [hlog4] at hlogx
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hxnonneg hfac

private lemma hasDerivAt_F1 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)) * (Real.log y + 2))
      (Real.log x * x ^ (-(3 / 2 : ℝ))) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hrpow := Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2 : ℝ)) (Or.inl hx0)
  have hlog := Real.hasDerivAt_log hx0
  have hsum := hlog.add_const (2 : ℝ)
  have hmul : HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)) * (Real.log y + 2))
      ((-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) * (Real.log x + 2) +
        (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * x⁻¹) x :=
    (hrpow.const_mul (-2 : ℝ)).mul hsum
  have hunit : (-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) = x ^ (-(3 / 2 : ℝ)) := by
    have h1 : x ^ (-(1 / 2 : ℝ) - 1) = x ^ (-(3 / 2 : ℝ)) := by
      congr 1
      norm_num
    rw [h1]
    ring
  have hsec : (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * x⁻¹ = -2 * x ^ (-(3 / 2 : ℝ)) := by
    have h1 : x ^ (-(1 / 2 : ℝ)) * x⁻¹ = x ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
      congr 1
      norm_num
    calc (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * x⁻¹ = -2 * (x ^ (-(1 / 2 : ℝ)) * x⁻¹) := by ring
      _ = -2 * x ^ (-(3 / 2 : ℝ)) := by rw [h1]
  have hd : Real.log x * x ^ (-(3 / 2 : ℝ)) =
      (-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) * (Real.log x + 2) +
        (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * x⁻¹ := by
    rw [hunit, hsec]
    ring
  rw [hd]
  exact hmul

private lemma tendsto_F1 :
    Filter.Tendsto (fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * (Real.log x + 2))
      Filter.atTop (nhds (0 : ℝ)) := by
  have hlog_div : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ))
      Filter.atTop (nhds (0 : ℝ)) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hq : Filter.Tendsto (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds (0 : ℝ)) := by
    have h := tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)
    simpa using h
  have hcomb : Filter.Tendsto
      (fun x : ℝ => (-2 : ℝ) * (Real.log x / x ^ (1 / 2 : ℝ)) + (-4 : ℝ) * x ^ (-(1 / 2 : ℝ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    have h := (hlog_div.const_mul (-2 : ℝ)).add (hq.const_mul (-4 : ℝ))
    simpa using h
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_neg hx.le (1 / 2)]
  field_simp
  ring

private lemma integral_f1 :
    ∫ x in Set.Ioi (4 : ℝ), Real.log x * x ^ (-(3 / 2 : ℝ)) = Real.log 4 + 2 := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * (Real.log x + 2))
    (g' := fun x : ℝ => Real.log x * x ^ (-(3 / 2 : ℝ)))
    (a := 4) (l := 0)
    (fun x hx => by
      have hx4 : (4 : ℝ) ≤ x := hx
      exact hasDerivAt_F1 x (by linarith))
    (fun x hx => by
      have hx4 : (4 : ℝ) < x := Set.mem_Ioi.mp hx
      exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _))
    tendsto_F1
  rw [h]
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow]
    norm_num
  rw [h4]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog4]
  ring

private lemma integrable_f1 :
    MeasureTheory.IntegrableOn (fun x : ℝ => Real.log x * x ^ (-(3 / 2 : ℝ))) (Set.Ioi (4 : ℝ)) := by
  have hderiv : ∀ x ∈ Set.Ici (4 : ℝ),
      HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)) * (Real.log y + 2))
        (Real.log x * x ^ (-(3 / 2 : ℝ))) x := by
    intro x hx
    have hx4 : (4 : ℝ) ≤ x := hx
    exact hasDerivAt_F1 x (by linarith)
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun x hx => by
      have hx4 : (4 : ℝ) < x := Set.mem_Ioi.mp hx
      exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _))
    tendsto_F1

private lemma nonneg_f1 : ∀ t ∈ Set.Ioi (4 : ℝ), 0 ≤ Real.log t * t ^ (-(3 / 2 : ℝ)) := by
  intro t ht
  have ht4 : (4 : ℝ) < t := Set.mem_Ioi.mp ht
  exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _)

private lemma log_two_bounds : (0.69 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.70 := by
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

private lemma log_three_bounds : (1.02 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.20 := by
  have hlog3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    calc Real.log 3 = Real.log (2 * (3 / 2)) := by
          rw [show (2 : ℝ) * (3 / 2) = 3 by norm_num]
      _ = Real.log 2 + Real.log (3 / 2) := Real.log_mul (by norm_num) (by norm_num)
  have hlo : (1 : ℝ) - (3 / 2)⁻¹ ≤ Real.log (3 / 2) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hhi : Real.log (3 / 2) ≤ (3 / 2 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hl2 := log_two_bounds
  rw [hlog3]
  constructor <;> linarith

private lemma Z1_partial :
    (1.02 : ℝ) * 0.19 ≤ Real.log 3 * (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hl := log_three_bounds.1
  have hf := f0_three_bounds.1
  exact mul_le_mul hl hf (by norm_num) (by linarith)

private lemma Z1_lower :
    (3.81 : ℝ) ≤ ∑' n : ℕ, Real.log n / (n : ℝ) ^ (3 / 2 : ℝ) := by
  have h := sum_ge_partial_add_integral (fun x : ℝ => Real.log x * x ^ (-(3 / 2 : ℝ))) 4
    antitoneOn_f1 integrable_f1 nonneg_f1
  rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num] at h
  rw [integral_f1] at h
  have htsum : (∑' n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) =
      ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    · have hnpos : (0 : ℝ) < n := by positivity
      rw [Real.rpow_neg hnpos.le]
      conv_rhs => rw [div_eq_mul_inv]
  rw [htsum] at h
  have hpart : (∑ n ∈ Finset.range 4, Real.log (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) =
      Real.log 2 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) + Real.log 3 * (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    simp [Finset.sum_range_succ]
  rw [hpart] at h
  have hlog2 := log_two_bounds.1
  have hf2 := f0_two_bounds.1
  have ht2 : (0.69 : ℝ) * 0.35 ≤ Real.log 2 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
    mul_le_mul hlog2 hf2 (by norm_num) (by linarith)
  have ht3 := Z1_partial
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog4] at h
  linarith


private lemma f0_four : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
  have hsq : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    norm_num
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
  have h : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 4),
      Real.rpow_one, hsq]
    norm_num
  rw [h]
  norm_num

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

private lemma hasDerivAt_f2 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (Real.log y) ^ 2 * y ^ (-(3 / 2 : ℝ)))
      (x ^ (-(5 / 2 : ℝ)) * (Real.log x * (2 - (3 / 2 : ℝ) * Real.log x))) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hlog := Real.hasDerivAt_log hx0
  have hlog2 : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2) (2 * Real.log x * x⁻¹) x := by
    have h := hlog.pow 2
    convert h using 1
    ring
  have hrpow := Real.hasDerivAt_rpow_const (x := x) (p := -(3 / 2 : ℝ)) (Or.inl hx0)
  have hmul : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2 * y ^ (-(3 / 2 : ℝ)))
      (2 * Real.log x * x⁻¹ * x ^ (-(3 / 2 : ℝ)) +
        (Real.log x) ^ 2 * (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1))) x :=
    hlog2.mul hrpow
  have hpow1 : x ^ (-(5 / 2 : ℝ)) = x⁻¹ * x ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(5 / 2 : ℝ)) = (-1) + (-(3 / 2 : ℝ)) by norm_num,
      Real.rpow_add hx, Real.rpow_neg_one]
  have hpow2 : x ^ (-(3 / 2 : ℝ) - 1) = x ^ (-(5 / 2 : ℝ)) := by
    congr 1
    norm_num
  have hd : x ^ (-(5 / 2 : ℝ)) * (Real.log x * (2 - (3 / 2 : ℝ) * Real.log x)) =
      2 * Real.log x * x⁻¹ * x ^ (-(3 / 2 : ℝ)) +
        (Real.log x) ^ 2 * (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ) - 1)) := by
    rw [hpow1, hpow2, hpow1]
    ring
  rw [hd]
  exact hmul

private lemma antitoneOn_f2 :
    AntitoneOn (fun x : ℝ => (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ))) (Set.Ici (4 : ℝ)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f := fun x : ℝ => (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ)))
    (f' := fun x : ℝ => x ^ (-(5 / 2 : ℝ)) * (Real.log x * (2 - (3 / 2 : ℝ) * Real.log x)))
    (convex_Ici (4 : ℝ)) ?_ ?_ ?_
  · refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.pow ?_ 2
      refine Real.continuousOn_log.mono ?_
      intro x hx
      have hx4 : (4 : ℝ) ≤ x := Set.mem_Ici.mp hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · refine ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl ?_)
      have hx4 : (4 : ℝ) ≤ x := Set.mem_Ici.mp hx
      exact ne_of_gt (by linarith)
  · intro x hx
    rw [interior_Ici] at hx
    have hxlt : (4 : ℝ) < x := hx
    exact (hasDerivAt_f2 x (by linarith)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxlt : (4 : ℝ) < x := hx
    have hx4 : (4 : ℝ) ≤ x := le_of_lt hxlt
    have hlogx : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx4
    have hlog4 : Real.log 4 = 2 * Real.log 2 := log_four_eq
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hxnonneg : 0 ≤ x ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hlogx_nonneg : 0 ≤ Real.log x := by
      rw [hlog4] at hlogx
      linarith
    have hfac : 2 - (3 / 2 : ℝ) * Real.log x ≤ 0 := by
      rw [hlog4] at hlogx
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hxnonneg (mul_nonpos_of_nonneg_of_nonpos hlogx_nonneg hfac)

private lemma hasDerivAt_F2 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)) * ((Real.log y) ^ 2 + 4 * Real.log y + 8))
      ((Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ))) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hrpow := Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 2 : ℝ)) (Or.inl hx0)
  have hlog := Real.hasDerivAt_log hx0
  have hQ : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2 + 4 * Real.log y + 8)
      (2 * Real.log x * x⁻¹ + 4 * x⁻¹) x := by
    have h1 : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2) (2 * Real.log x * x⁻¹) x := by
      have h := hlog.pow 2
      convert h using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ => 4 * Real.log y) (4 * x⁻¹) x := hlog.const_mul 4
    have h3 := (h1.add h2).add_const (8 : ℝ)
    convert h3 using 1
  have hmul : HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)) * ((Real.log y) ^ 2 + 4 * Real.log y + 8))
      ((-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) * ((Real.log x) ^ 2 + 4 * Real.log x + 8) +
        (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * (2 * Real.log x * x⁻¹ + 4 * x⁻¹)) x :=
    (hrpow.const_mul (-2 : ℝ)).mul hQ
  have hunit : (-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) = x ^ (-(3 / 2 : ℝ)) := by
    have h1 : x ^ (-(1 / 2 : ℝ) - 1) = x ^ (-(3 / 2 : ℝ)) := by
      congr 1
      norm_num
    rw [h1]
    ring
  have hpow : x ^ (-(1 / 2 : ℝ)) * x⁻¹ = x ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
    congr 1
    norm_num
  have hd : (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ)) =
      (-2 : ℝ) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) * ((Real.log x) ^ 2 + 4 * Real.log x + 8) +
        (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * (2 * Real.log x * x⁻¹ + 4 * x⁻¹) := by
    rw [hunit]
    have hsec : x ^ (-(1 / 2 : ℝ)) * (2 * Real.log x * x⁻¹ + 4 * x⁻¹) =
        x ^ (-(3 / 2 : ℝ)) * (2 * Real.log x + 4) := by
      have hsplit : x ^ (-(1 / 2 : ℝ)) * (2 * Real.log x * x⁻¹ + 4 * x⁻¹) =
          (x ^ (-(1 / 2 : ℝ)) * x⁻¹) * (2 * Real.log x + 4) := by ring
      rw [hsplit, hpow]
    rw [show (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * (2 * Real.log x * x⁻¹ + 4 * x⁻¹) =
      -2 * (x ^ (-(1 / 2 : ℝ)) * (2 * Real.log x * x⁻¹ + 4 * x⁻¹)) by ring]
    rw [hsec]
    ring
  rw [hd]
  exact hmul

private lemma tendsto_F2 :
    Filter.Tendsto (fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * ((Real.log x) ^ 2 + 4 * Real.log x + 8))
      Filter.atTop (nhds (0 : ℝ)) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) Filter.atTop (nhds (0 : ℝ)) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have h2 : Filter.Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using h1.pow 2
  have h3 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) Filter.atTop (nhds (0 : ℝ)) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h4 : Filter.Tendsto (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds (0 : ℝ)) := by
    have h := tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)
    simpa using h
  have hsum : Filter.Tendsto
      (fun x : ℝ => (-2 : ℝ) * (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2 +
        (-8 : ℝ) * (Real.log x / x ^ (1 / 2 : ℝ)) + (-16 : ℝ) * x ^ (-(1 / 2 : ℝ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    have h := ((h2.const_mul (-2 : ℝ)).add (h3.const_mul (-8 : ℝ))).add (h4.const_mul (-16 : ℝ))
    simpa using h
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hx4 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have hx4sq : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
    norm_num
  have hinv : x ^ (-(1 / 2 : ℝ)) = (x ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hx.le (1 / 2)
  rw [hinv]
  field_simp [hx4.ne', (Real.rpow_pos_of_pos hx (1 / 2 : ℝ)).ne']
  rw [← hx4sq]
  ring

private lemma integral_f2 :
    ∫ x in Set.Ioi (4 : ℝ), (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ)) =
      (Real.log 4) ^ 2 + 4 * Real.log 4 + 8 := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun x : ℝ => (-2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * ((Real.log x) ^ 2 + 4 * Real.log x + 8))
    (g' := fun x : ℝ => (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ)))
    (a := 4) (l := 0)
    (fun x hx => by
      have hx4 : (4 : ℝ) ≤ x := hx
      exact hasDerivAt_F2 x (by linarith))
    (fun x hx => by
      have hx4 : (4 : ℝ) < x := Set.mem_Ioi.mp hx
      have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      exact mul_nonneg (pow_nonneg hlogx 2) (Real.rpow_nonneg (by linarith) _))
    tendsto_F2
  rw [h]
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow]
    norm_num
  rw [h4]
  ring

private lemma integrable_f2 :
    MeasureTheory.IntegrableOn (fun x : ℝ => (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ))) (Set.Ioi (4 : ℝ)) := by
  have hderiv : ∀ x ∈ Set.Ici (4 : ℝ),
      HasDerivAt (fun y : ℝ => (-2 : ℝ) * y ^ (-(1 / 2 : ℝ)) * ((Real.log y) ^ 2 + 4 * Real.log y + 8))
        ((Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ))) x := by
    intro x hx
    have hx4 : (4 : ℝ) ≤ x := hx
    exact hasDerivAt_F2 x (by linarith)
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun x hx => by
      have hx4 : (4 : ℝ) < x := Set.mem_Ioi.mp hx
      have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      exact mul_nonneg (pow_nonneg hlogx 2) (Real.rpow_nonneg (by linarith) _))
    tendsto_F2

private lemma nonneg_f2 : ∀ t ∈ Set.Ioi (4 : ℝ), 0 ≤ (Real.log t) ^ 2 * t ^ (-(3 / 2 : ℝ)) := by
  intro t ht
  have ht4 : (4 : ℝ) < t := Set.mem_Ioi.mp ht
  have hlogt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  exact mul_nonneg (pow_nonneg hlogt 2) (Real.rpow_nonneg (by linarith) _)

private lemma Z2_upper :
    (∑' n : ℕ, (Real.log n) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 16.3 := by
  have h := sum_le_partial_add_integral (fun x : ℝ => (Real.log x) ^ 2 * x ^ (-(3 / 2 : ℝ))) 4
    antitoneOn_f2 integrable_f2 nonneg_f2
  rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num] at h
  rw [integral_f2] at h
  have htsum : (∑' n : ℕ, (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) =
      ∑' n : ℕ, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) := by
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    · have hnpos : (0 : ℝ) < n := by positivity
      rw [Real.rpow_neg hnpos.le]
      conv_rhs => rw [div_eq_mul_inv]
  rw [htsum] at h
  have hpart : (∑ n ∈ Finset.range 5, (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ))) =
      (Real.log 2) ^ 2 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) +
        (Real.log 3) ^ 2 * (3 : ℝ) ^ (-(3 / 2 : ℝ)) +
        (Real.log 4) ^ 2 * (4 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    simp [Finset.sum_range_succ]
  rw [hpart] at h
  have hl2 := log_two_bounds
  have hl3 := log_three_bounds
  have hf2 := f0_two_bounds.2
  have hf3 := f0_three_bounds.2
  have hf4 := f0_four
  have hl4 : Real.log 4 ≤ 1.40 := by
    rw [log_four_eq]
    linarith [hl2.2]
  have hl4_nonneg : 0 ≤ Real.log 4 := by
    have := hl2.1
    rw [log_four_eq]
    linarith
  have hl2_nonneg : 0 ≤ Real.log 2 := by linarith [hl2.1]
  have hl3_nonneg : 0 ≤ Real.log 3 := by linarith [hl3.1]
  have hsq2 : (Real.log 2) ^ 2 ≤ 0.49 := by nlinarith [hl2.1, hl2.2]
  have hsq3 : (Real.log 3) ^ 2 ≤ 1.44 := by nlinarith [hl3.1, hl3.2]
  have hsq4 : (Real.log 4) ^ 2 ≤ 1.96 := by nlinarith [hl4_nonneg, hl4]
  have ht2 : (Real.log 2) ^ 2 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 0.49 * 0.36 :=
    mul_le_mul hsq2 hf2 (Real.rpow_nonneg (by norm_num) _) (by norm_num)
  have ht3 : (Real.log 3) ^ 2 * (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1.44 * 0.20 :=
    mul_le_mul hsq3 hf3 (Real.rpow_nonneg (by norm_num) _) (by norm_num)
  have ht4 : (Real.log 4) ^ 2 * (4 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1.96 * (1 / 8) := by
    rw [hf4]
    exact mul_le_mul hsq4 (le_refl (1 / 8)) (by norm_num) (by norm_num)
  have hint : (Real.log 4) ^ 2 + 4 * Real.log 4 + 8 ≤ 1.96 + 4 * 1.40 + 8 := by
    nlinarith [hsq4, hl4]
  linarith


private lemma LSeries_one_eq_Z0_F6104 :
    LSeries (1 : ℕ → ℂ) ((3 / 2 : ℝ) : ℂ) =
      Complex.ofReal (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have h := LSeries_ofReal_eq_ofReal_tsum (f := fun _ : ℕ => (1 : ℝ)) (r := (3 / 2 : ℝ)) (by norm_num)
  have h' : LSeries (fun n : ℕ => ((1 : ℝ) : ℂ)) ((3 / 2 : ℝ) : ℂ) =
      LSeries (1 : ℕ → ℂ) ((3 / 2 : ℝ) : ℂ) := by
    apply LSeries_congr
    intro n hn
    simp
  rw [← h']
  exact h

private lemma LSeries_logMul_one_eq_Z1_F6104 :
    LSeries (LSeries.logMul (1 : ℕ → ℂ)) ((3 / 2 : ℝ) : ℂ) =
      Complex.ofReal (∑' n : ℕ, Real.log n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hcongr : LSeries (LSeries.logMul (1 : ℕ → ℂ)) ((3 / 2 : ℝ) : ℂ) =
      LSeries (fun n : ℕ => ((Real.log n : ℝ) : ℂ)) ((3 / 2 : ℝ) : ℂ) := by
    apply LSeries_congr
    intro n hn
    simp only [LSeries.logMul, Pi.one_apply, mul_one]
    exact (Complex.natCast_log (n := n)).symm
  rw [hcongr]
  exact LSeries_ofReal_eq_ofReal_tsum (f := fun n : ℕ => Real.log n) (r := (3 / 2 : ℝ)) (by norm_num)

private lemma LSeries_logMul_logMul_one_eq_Z2_F6104 :
    LSeries (LSeries.logMul (LSeries.logMul (1 : ℕ → ℂ))) ((3 / 2 : ℝ) : ℂ) =
      Complex.ofReal (∑' n : ℕ, (Real.log n) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hcongr : LSeries (LSeries.logMul (LSeries.logMul (1 : ℕ → ℂ))) ((3 / 2 : ℝ) : ℂ) =
      LSeries (fun n : ℕ => (((Real.log n) ^ 2 : ℝ) : ℂ)) ((3 / 2 : ℝ) : ℂ) := by
    apply LSeries_congr
    intro n hn
    simp only [LSeries.logMul, Pi.one_apply, mul_one]
    rw [← Complex.natCast_log (n := n)]
    push_cast
    ring
  rw [hcongr]
  exact LSeries_ofReal_eq_ofReal_tsum (f := fun n : ℕ => (Real.log n) ^ 2) (r := (3 / 2 : ℝ)) (by norm_num)

private lemma LSeries_logMul_vonMangoldt_eq_T_F6104 :
    LSeries (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) ((3 / 2 : ℝ) : ℂ) =
      Complex.ofReal (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hcongr : LSeries (LSeries.logMul (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))) ((3 / 2 : ℝ) : ℂ) =
      LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n * Real.log n : ℝ) : ℂ)) ((3 / 2 : ℝ) : ℂ) := by
    apply LSeries_congr
    intro n hn
    simp only [LSeries.logMul]
    rw [← Complex.natCast_log (n := n)]
    push_cast
    ring
  rw [hcongr]
  exact LSeries_ofReal_eq_ofReal_tsum (f := fun n : ℕ => ArithmeticFunction.vonMangoldt n * Real.log n)
    (r := (3 / 2 : ℝ)) (by norm_num)


private lemma lipschitz_T_formula_F6104 :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ)) =
      (((∑' n : ℕ, (Real.log n) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ)) *
          (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) -
        (∑' n : ℕ, Real.log n / (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2) /
        (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2) := by
  set Z0 : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) with hZ0_def
  set Z1 : ℝ := ∑' n : ℕ, Real.log n / (n : ℝ) ^ (3 / 2 : ℝ) with hZ1_def
  set Z2 : ℝ := ∑' n : ℕ, (Real.log n) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) with hZ2_def
  set T : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ) with hT_def
  set s : ℂ := ((3 / 2 : ℝ) : ℂ) with hs_def
  have hs_re : s.re = 3 / 2 := by simp [s]
  have h1 : (1 : ℝ) < s.re := by rw [hs_re]; norm_num
  let u : ℕ → ℂ := 1
  let lam : ℕ → ℂ := fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  have hZ0c : LSeries u s = (Z0 : ℂ) := by
    simpa [u, s, hZ0_def] using LSeries_one_eq_Z0_F6104
  have hZ1c : LSeries (LSeries.logMul u) s = (Z1 : ℂ) := by
    simpa [u, s, hZ1_def] using LSeries_logMul_one_eq_Z1_F6104
  have hZ2c : LSeries (LSeries.logMul (LSeries.logMul u)) s = (Z2 : ℂ) := by
    simpa [u, s, hZ2_def] using LSeries_logMul_logMul_one_eq_Z2_F6104
  have hTc : LSeries (LSeries.logMul lam) s = (T : ℂ) := by
    simpa [lam, s, hT_def] using LSeries_logMul_vonMangoldt_eq_T_F6104
  have hU_open : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const continuous_re
  have hsU : s ∈ {z : ℂ | (1 : ℝ) < z.re} := h1
  have hζ_eq : riemannZeta =ᶠ[nhds s] LSeries u := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hsU) ?_
    intro z hz
    exact (LSeries_one_eq_riemannZeta hz).symm
  have hconv_u : LSeries.abscissaOfAbsConv u < s.re := by
    rw [show u = 1 from rfl, LSeries.abscissaOfAbsConv_one]
    exact_mod_cast h1
  have hζ_hasDeriv : HasDerivAt riemannZeta (- LSeries (LSeries.logMul u) s) s :=
    (LSeries_hasDerivAt hconv_u).congr_of_eventuallyEq hζ_eq
  have hζ_hasDeriv_Z : HasDerivAt riemannZeta (-(Z1 : ℂ)) s := by
    simpa [hZ1c] using hζ_hasDeriv
  have hζderiv : deriv riemannZeta s = -(Z1 : ℂ) := hζ_hasDeriv_Z.deriv
  have hζ_val : riemannZeta s = (Z0 : ℂ) := by
    rw [← LSeries_one_eq_riemannZeta h1]
    exact hZ0c
  have hconv_lu : LSeries.abscissaOfAbsConv (LSeries.logMul u) < s.re := by
    rw [LSeries.abscissaOfAbsConv_logMul, show u = 1 from rfl, LSeries.abscissaOfAbsConv_one]
    exact_mod_cast h1
  have hLlogu_deriv : HasDerivAt (LSeries (LSeries.logMul u))
      (- LSeries (LSeries.logMul (LSeries.logMul u)) s) s :=
    LSeries_hasDerivAt hconv_lu
  have hneg_deriv : HasDerivAt (fun z : ℂ => - LSeries (LSeries.logMul u) z)
      (LSeries (LSeries.logMul (LSeries.logMul u)) s) s := by
    have h : HasDerivAt (fun z : ℂ => - LSeries (LSeries.logMul u) z)
        (-(- LSeries (LSeries.logMul (LSeries.logMul u)) s)) s := hLlogu_deriv.neg
    simpa using h
  have hderivζ_eq : deriv riemannZeta =ᶠ[nhds s] fun z : ℂ => - LSeries (LSeries.logMul u) z := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hsU) ?_
    intro z hz
    have hzf : riemannZeta =ᶠ[nhds z] LSeries u := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds hz) ?_
      intro w hw
      exact (LSeries_one_eq_riemannZeta hw).symm
    rw [hzf.deriv_eq]
    have hconv_z : LSeries.abscissaOfAbsConv u < z.re := by
      rw [show u = 1 from rfl, LSeries.abscissaOfAbsConv_one]
      exact_mod_cast hz
    exact LSeries_deriv hconv_z
  have hderivζ_hasDeriv : HasDerivAt (deriv riemannZeta)
      (LSeries (LSeries.logMul (LSeries.logMul u)) s) s :=
    hneg_deriv.congr_of_eventuallyEq hderivζ_eq
  have hderivζ_hasDeriv_Z : HasDerivAt (deriv riemannZeta) (Z2 : ℂ) s := by
    simpa [hZ2c] using hderivζ_hasDeriv
  have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h1
  have hqdiv := (hderivζ_hasDeriv_Z.neg).div hζ_hasDeriv_Z hζne
  have hq_hasDeriv : HasDerivAt (fun z : ℂ => - deriv riemannZeta z / riemannZeta z)
      ((-(Z2 : ℂ) * (Z0 : ℂ) - (Z1 : ℂ) * (-(Z1 : ℂ))) / (Z0 : ℂ) ^ 2) s := by
    convert hqdiv using 1
    simp only [Pi.neg_apply]
    rw [hζ_val, hζderiv]
    ring
  have hlam_eq : LSeries lam =ᶠ[nhds s] fun z : ℂ => - deriv riemannZeta z / riemannZeta z := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hsU) ?_
    intro z hz
    exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz
  have hconv_lam : LSeries.abscissaOfAbsConv lam < s.re := by
    change LSeries.abscissaOfAbsConv (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) < s.re
    apply lt_of_le_of_lt vonMangoldt_abscissa_le_one_F6104
    exact_mod_cast (show (1 : ℝ) < s.re by rw [hs_re]; norm_num)
  have hLlam_deriv : deriv (LSeries lam) s = - LSeries (LSeries.logMul lam) s :=
    LSeries_deriv hconv_lam
  have hTcomplex : LSeries (LSeries.logMul lam) s =
      ((Z2 : ℂ) * (Z0 : ℂ) - (Z1 : ℂ) ^ 2) / (Z0 : ℂ) ^ 2 := by
    have hlin : - LSeries (LSeries.logMul lam) s =
        ((-(Z2 : ℂ) * (Z0 : ℂ) - (Z1 : ℂ) * (-(Z1 : ℂ))) / (Z0 : ℂ) ^ 2) := by
      rw [← hLlam_deriv, hlam_eq.deriv_eq, hq_hasDeriv.deriv]
    have h2 : (-(Z2 : ℂ) * (Z0 : ℂ) - (Z1 : ℂ) * (-(Z1 : ℂ))) = -(Z2 * Z0 - Z1 ^ 2 : ℝ) := by
      push_cast
      ring
    rw [h2] at hlin
    have h3 : - LSeries (LSeries.logMul lam) s = -(((Z2 * Z0 - Z1 ^ 2 : ℝ) : ℂ) / (Z0 : ℂ) ^ 2) := by
      rw [hlin, neg_div]
    rw [← neg_neg (LSeries (LSeries.logMul lam) s)]
    rw [h3]
    push_cast
    ring
  have hZ0pos : 0 < Z0 := lt_of_lt_of_le (by norm_num) Z0_lower
  have hZ0ne : Z0 ≠ 0 := ne_of_gt hZ0pos
  have hTreal : T = (Z2 * Z0 - Z1 ^ 2) / Z0 ^ 2 := by
    have h := hTc.symm.trans hTcomplex
    have hRHS : ((Z2 : ℂ) * (Z0 : ℂ) - (Z1 : ℂ) ^ 2) / (Z0 : ℂ) ^ 2 =
        (((Z2 * Z0 - Z1 ^ 2) / Z0 ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp [hZ0ne]
    rw [hRHS] at h
    exact Complex.ofReal_inj.mp h
  exact hTreal


private lemma Z2_nonneg_F6104 :
    0 ≤ ∑' n : ℕ, (Real.log n) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  apply tsum_nonneg
  intro n
  exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma T_le_five_F6104 :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n / (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 5 := by
  rw [lipschitz_T_formula_F6104]
  set Z0 : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) with hZ0_def
  set Z1 : ℝ := ∑' n : ℕ, Real.log n / (n : ℝ) ^ (3 / 2 : ℝ) with hZ1_def
  set Z2 : ℝ := ∑' n : ℕ, (Real.log n) ^ 2 / (n : ℝ) ^ (3 / 2 : ℝ) with hZ2_def
  have h0l : (2.54 : ℝ) ≤ Z0 := by simpa [hZ0_def] using Z0_lower
  have h0u : Z0 ≤ 2.7 := by simpa [hZ0_def] using Z0_upper
  have h1l : (3.81 : ℝ) ≤ Z1 := by simpa [hZ1_def] using Z1_lower
  have h2u : Z2 ≤ 16.3 := by simpa [hZ2_def] using Z2_upper
  have h2nn : 0 ≤ Z2 := by simpa [hZ2_def] using Z2_nonneg_F6104
  have hZ0pos : 0 < Z0 := by linarith
  have hZ0ne : Z0 ≠ 0 := ne_of_gt hZ0pos
  have h2div : Z2 / Z0 ≤ 16.3 / 2.54 :=
    div_le_div₀ (by norm_num) h2u (by norm_num) h0l
  have h1div : (3.81 / 2.7 : ℝ) ≤ Z1 / Z0 :=
    div_le_div₀ (by linarith) h1l hZ0pos h0u
  have h1nonneg : (0 : ℝ) ≤ 3.81 / 2.7 := by norm_num
  have hsq : (3.81 / 2.7 : ℝ) ^ 2 ≤ (Z1 / Z0) ^ 2 := pow_le_pow_left₀ h1nonneg h1div 2
  have hrewrite : (Z2 * Z0 - Z1 ^ 2) / Z0 ^ 2 = Z2 / Z0 - (Z1 / Z0) ^ 2 := by
    field_simp [hZ0ne]
  rw [hrewrite]
  have hnum : (16.3 / 2.54 : ℝ) - (3.81 / 2.7) ^ 2 ≤ 5 := by norm_num
  linarith

/-- LEAF: Lipschitz bound with constant `5` for the von Mangoldt Dirichlet series along the
vertical line `Re z = 3/2`, from the convergent derivative bound
`∑ Λ(n) log(n) n^(-3/2) < 4 < 5`. -/
theorem logDeriv_zeta_left_short_L_lipschitz_F6104 (t₁ t₂ : ℝ) :
    ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - t₁ * I)
      - LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - t₂ * I)‖
      ≤ 5 * |t₁ - t₂| := by
  let f : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  have hb : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.log n /
      (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 5 := by
    exact T_le_five_F6104
  have hnorm : ∀ t : ℝ,
      ‖I * LSeries (LSeries.logMul f) ((3 / 2 : ℂ) - t * I)‖ ≤ 5 := by
    intro t
    exact (vonMangoldt_vertical_deriv_norm_le_F6104 t).trans hb
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => LSeries f ((3 / 2 : ℂ) - t * I))
    (f' := fun t => I * LSeries (LSeries.logMul f) ((3 / 2 : ℂ) - t * I))
    (s := Set.univ) (C := 5)
    (fun t _ => (vonMangoldt_vertical_hasDerivAt_F6104 t).hasDerivWithinAt)
    (fun t _ => hnorm t)
    convex_univ (Set.mem_univ t₂) (Set.mem_univ t₁)
  simpa [f, Real.norm_eq_abs] using h

private lemma norm_z_ge_F6104 (t : ℝ) : (3 / 2 : ℝ) ≤ ‖(3 / 2 : ℂ) - t * I‖ := by
  have h := Complex.abs_re_le_norm ((3 / 2 : ℂ) - t * I)
  have hre : ((3 / 2 : ℂ) - t * I).re = 3 / 2 := by simp
  rw [hre, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h
  exact h

private lemma norm_cos_sq_ge_half_F6104 (t : ℝ) :
    (1 / 2 : ℝ) ≤ ‖Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2)‖ ^ 2 := by
  have harg : (π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2 =
      ((3 * π / 4 : ℝ) : ℂ) + ((- (π * t / 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [harg]
  have hre : (Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I)).re =
      Real.cos (3 * π / 4) * Real.cosh (-(π * t / 2)) := by
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, zero_mul, sub_self]
  have hcos : Real.cos (3 * π / 4) = -(Real.sqrt 2 / 2) := by
    have h1 : (3 * π / 4 : ℝ) = π - π / 4 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hcosh : 1 ≤ Real.cosh (-(π * t / 2)) := Real.one_le_cosh _
  have habs : Real.sqrt 2 / 2 ≤ ‖Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I)‖ := by
    calc Real.sqrt 2 / 2
        = (Real.sqrt 2 / 2) * 1 := (mul_one _).symm
      _ ≤ (Real.sqrt 2 / 2) * Real.cosh (-(π * t / 2)) := by
          gcongr
      _ = |Real.cos (3 * π / 4) * Real.cosh (-(π * t / 2))| := by
          rw [hcos, abs_mul, abs_neg, abs_of_nonneg (by positivity),
            abs_of_nonneg (by linarith)]
      _ = |(Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I)).re| := by
          rw [hre]
      _ ≤ ‖Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I)‖ :=
          Complex.abs_re_le_norm _
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2, norm_nonneg (Complex.cos (((3 * π / 4 : ℝ) : ℂ) + ((-(π * t / 2) : ℝ) : ℂ) * I))]

/-- LEAF: Lipschitz bound with constant `6` for the elementary part
`log(2π) - log(z) + 1/(2z) + (π/2) tan(π z / 2)` at `z = 3/2 - t*I`, from the uniform
derivative bound `2/3 + 2/9 + π^2 / 2 ≤ 6`. -/
theorem logDeriv_zeta_left_short_elem_lipschitz_F6104 (t₁ t₂ : ℝ) :
    ‖(Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t₁ * I)
        + 1 / (2 * ((3 / 2 : ℂ) - t₁ * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t₁ * I) / 2))
      - (Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t₂ * I)
        + 1 / (2 * ((3 / 2 : ℂ) - t₂ * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t₂ * I) / 2))‖
      ≤ 6 * |t₁ - t₂| := by
  let g : ℝ → ℂ := fun t =>
    Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t * I)
      + 1 / (2 * ((3 / 2 : ℂ) - t * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g
      (I / ((3 / 2 : ℂ) - t * I)
        + I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2)
        - (π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2) t := by
    intro t
    set z : ℂ := (3 / 2 : ℂ) - t * I with hz_def
    have hz_ne : z ≠ 0 := by
      intro h0
      have hge := norm_z_ge_F6104 t
      rw [← hz_def, h0, norm_zero] at hge
      norm_num at hge
    have hz_slit : z ∈ Complex.slitPlane := by
      left
      rw [hz_def]
      simp
    have hcos_ne : Complex.cos ((π : ℂ) * z / 2) ≠ 0 := by
      intro h0
      have hge := norm_cos_sq_ge_half_F6104 t
      rw [← hz_def, h0, norm_zero] at hge
      norm_num at hge
    have hz_d : HasDerivAt (fun s : ℝ => (3 / 2 : ℂ) - (s : ℂ) * I) (-I) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) (1 * I) t := h1.mul_const I
      have h3 : HasDerivAt (fun s : ℝ => (3 / 2 : ℂ) - (s : ℂ) * I) (0 - 1 * I) t :=
        (hasDerivAt_const t (3 / 2 : ℂ)).sub h2
      convert h3 using 1
      ring
    have hlog_d : HasDerivAt (fun s : ℝ => Complex.log ((3 / 2 : ℂ) - (s : ℂ) * I))
        ((-I) / z) t := by
      have h : HasDerivAt (fun s : ℝ => Complex.log ((3 / 2 : ℂ) - (s : ℂ) * I))
          ((-I) • z⁻¹) t := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_log hz_slit).scomp t hz_d
      convert h using 1
      rw [smul_eq_mul]
      ring
    have hinv_d : HasDerivAt (fun s : ℝ => (1 : ℂ) / (2 * ((3 / 2 : ℂ) - (s : ℂ) * I)))
        (I / (2 * z ^ 2)) t := by
      have h2z : HasDerivAt (fun s : ℝ => 2 * ((3 / 2 : ℂ) - (s : ℂ) * I)) (2 * (-I)) t :=
        hz_d.const_mul 2
      have h2z_ne : 2 * z ≠ 0 := mul_ne_zero (by norm_num) hz_ne
      have h := h2z.inv h2z_ne
      have heq : (fun s : ℝ => (1 : ℂ) / (2 * ((3 / 2 : ℂ) - (s : ℂ) * I))) =
          (fun s : ℝ => (2 * ((3 / 2 : ℂ) - (s : ℂ) * I))⁻¹) := by
        ext s; simp [one_div]
      rw [heq]
      convert h using 1
      rw [← hz_def]
      field_simp [hz_ne]
    have htan_d : HasDerivAt (fun s : ℝ => (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2))
        (-((π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * z / 2) ^ 2)) t := by
      have harg_d : HasDerivAt (fun s : ℝ => (π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2)
          ((π : ℂ) * (-I) / 2) t :=
        (hz_d.const_mul (π : ℂ)).div_const 2
      have hsin_d : HasDerivAt (fun s : ℝ => Complex.sin ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2))
          (((π : ℂ) * (-I) / 2) • Complex.cos ((π : ℂ) * z / 2)) t := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_sin ((π : ℂ) * z / 2)).scomp t harg_d
      have hcos_d : HasDerivAt (fun s : ℝ => Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2))
          (((π : ℂ) * (-I) / 2) • -Complex.sin ((π : ℂ) * z / 2)) t := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_cos ((π : ℂ) * z / 2)).scomp t harg_d
      have hdiv_d := hsin_d.div hcos_d hcos_ne
      have hmul_d := hdiv_d.const_mul ((π : ℂ) / 2)
      have heq : (fun s : ℝ => (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2)) =
          (fun s : ℝ => (π : ℂ) / 2 * (Complex.sin ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2) /
            Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - (s : ℂ) * I) / 2))) := by
        ext s; rw [Complex.tan_eq_sin_div_cos]
      rw [heq]
      convert hmul_d using 1
      rw [← hz_def]
      simp only [smul_eq_mul]
      have hsc := Complex.cos_sq_add_sin_sq ((π : ℂ) * z / 2)
      field_simp [hcos_ne]
      linear_combination (4 : ℂ) * hsc
    have hcomb := (((hasDerivAt_const t (Complex.log (2 * (π : ℂ)))).sub hlog_d).add hinv_d).add htan_d
    convert hcomb using 1
    ring
  have hnorm_deriv : ∀ t : ℝ,
      ‖I / ((3 / 2 : ℂ) - t * I)
        + I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2)
        - (π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2‖ ≤ 6 := by
    intro t
    have hz := norm_z_ge_F6104 t
    have hcos := norm_cos_sq_ge_half_F6104 t
    have h1 : ‖I / ((3 / 2 : ℂ) - t * I)‖ ≤ 2 / 3 := by
      rw [norm_div, Complex.norm_I]
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h2 : ‖I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2)‖ ≤ 2 / 9 := by
      rw [norm_div, Complex.norm_I, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h3 : ‖(π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2‖ ≤ 5 := by
      rw [norm_div, norm_mul, norm_div, norm_pow, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, show ‖(4 : ℂ)‖ = 4 by norm_num, mul_one,
        norm_pow]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.pi_pos]
    have htri1 := norm_sub_le
      (I / ((3 / 2 : ℂ) - t * I) + I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2))
      ((π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2)
    have htri2 := norm_add_le
      (I / ((3 / 2 : ℂ) - t * I))
      (I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2))
    linarith
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
    (f' := fun t => I / ((3 / 2 : ℂ) - t * I)
      + I / (2 * ((3 / 2 : ℂ) - t * I) ^ 2)
      - (π : ℂ) ^ 2 / 4 * I / Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) ^ 2)
    (s := Set.univ) (C := 6)
    (fun t _ => (hderiv t).hasDerivWithinAt)
    (fun t _ => hnorm_deriv t)
    convex_univ (Set.mem_univ t₂) (Set.mem_univ t₁)
  simpa [g, Real.norm_eq_abs] using hlip

private lemma tan_three_halves_F6104 (t : ℝ) :
    Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) =
      (-1 - (Real.sinh (π * t) : ℂ) * I) / (Real.cosh (π * t) : ℂ) := by
  let v : ℝ := π * t / 2
  let a : ℂ := (Real.sqrt 2 / 2 : ℝ)
  let c : ℂ := Real.cosh v
  let s : ℂ := Real.sinh v
  have harg : (π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2 =
      ((3 * π / 4 : ℝ) : ℂ) - (v : ℂ) * I := by
    dsimp [v]
    push_cast
    ring
  have hcosx : Real.cos (3 * π / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hsinx : Real.sin (3 * π / 4) = Real.sqrt 2 / 2 := by
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hsin : Complex.sin ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) =
      a * c + a * s * I := by
    rw [harg, Complex.sin_sub, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, hcosx, hsinx]
    dsimp [a, c, s]
    push_cast
    ring
  have hcos : Complex.cos ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2) =
      -a * c + a * s * I := by
    rw [harg, Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, hcosx, hsinx]
    dsimp [a, c, s]
    push_cast
    ring
  have hcne : -a * c + a * s * I ≠ 0 := by
    rw [← hcos]
    intro hzero
    have h := norm_cos_sq_ge_half_F6104 t
    rw [hzero, norm_zero] at h
    norm_num at h
  have htwo : π * t = 2 * v := by dsimp [v]; ring
  have hc : (Real.cosh (π * t) : ℂ) = c ^ 2 + s ^ 2 := by
    rw [htwo, Real.cosh_two_mul]
    simp [c, s]
  have hs : (Real.sinh (π * t) : ℂ) = 2 * s * c := by
    rw [htwo, Real.sinh_two_mul]
    simp [c, s]
  have hunit : c ^ 2 - s ^ 2 = 1 := by
    dsimp [c, s]
    exact_mod_cast Real.cosh_sq_sub_sinh_sq v
  have hden : c ^ 2 + s ^ 2 ≠ 0 := by
    rw [← hc]
    exact_mod_cast (Real.cosh_pos (π * t)).ne'
  rw [Complex.tan_eq_sin_div_cos, hsin, hcos, hc, hs]
  apply (div_eq_div_iff hcne hden).2
  linear_combination (a * c - a * s * I) * hunit +
    (2 * a * c * s ^ 2) * Complex.I_sq

/-- LEAF: finite midpoint grid evaluation on `[0, 2]`, bounding the norm of the main expression
at each of the 275 grid midpoints `(2k + 1) / 275` by `1.702`. -/
theorem logDeriv_zeta_left_short_grid_F6104 (k : Fin 275) :
    ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
        ((3 / 2 : ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I)
      + Complex.log (2 * (π : ℂ))
      - Complex.log ((3 / 2 : ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I)
      + 1 / (2 * ((3 / 2 : ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I) / 2)‖
      ≤ 1.702 := by
  have hs : 1 < ((3 / 2 : ℂ) -
      (((2 * (k : ℝ) + 1) / 275 : ℝ) : ℂ) * I).re := by
    norm_num
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  rw [tan_three_halves_F6104]
  sorry

private lemma exists_grid_point_F6104 (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    ∃ k : Fin 275, |t - (2 * (k : ℝ) + 1) / 275| ≤ 1 / 275 := by
  by_cases htop : t = 2
  · refine ⟨⟨274, by norm_num⟩, ?_⟩
    rw [htop]
    norm_num
  · have hlt : t < 2 := lt_of_le_of_ne ht2 htop
    have hnn : 0 ≤ (275 / 2 : ℝ) * t := by linarith
    have hlt275 : (275 / 2 : ℝ) * t < 275 := by linarith
    set m : ℕ := Nat.floor ((275 / 2 : ℝ) * t)
    have hm_lt : m < 275 := by
      exact (Nat.floor_lt hnn).mpr (by exact_mod_cast hlt275)
    have hm_le : (m : ℝ) ≤ (275 / 2 : ℝ) * t := Nat.floor_le hnn
    have hm_gt : (275 / 2 : ℝ) * t < (m : ℝ) + 1 := Nat.lt_floor_add_one ((275 / 2 : ℝ) * t)
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    rw [abs_le]
    constructor <;> dsimp <;> linarith

/-- Assembly of `logDeriv_zeta_left_short_main_le` from the four leaves, with no sorry. -/
theorem logDeriv_zeta_left_short_main_le_F6104 (t : ℝ) (ht : |t| ≤ 2) :
    ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - t * I) + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - t * I) + 1 / (2 * ((3 / 2 : ℂ) - t * I)) + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - t * I) / 2)‖ ≤ 1.78 - 1 / 27 := by
  suffices hnonneg : ∀ s : ℝ, 0 ≤ s → s ≤ 2 →
      ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I)
        + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - s * I)
        + 1 / (2 * ((3 / 2 : ℂ) - s * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - s * I) / 2)‖ ≤ 1.78 - 1 / 27 by
    by_cases ht0 : 0 ≤ t
    · exact hnonneg t ht0 (le_trans (le_abs_self t) ht)
    · have hneg0 : 0 ≤ -t := by linarith
      have hneg2 : -t ≤ 2 := le_trans (neg_le_abs t) ht
      have hsym := logDeriv_zeta_left_short_main_neg_F6104 t
      rw [← hsym]
      exact hnonneg (-t) hneg0 hneg2
  intro s hs0 hs2
  obtain ⟨k, hk⟩ := exists_grid_point_F6104 s hs0 hs2
  set tk : ℝ := (2 * (k : ℝ) + 1) / 275 with htk_def
  have hL := logDeriv_zeta_left_short_L_lipschitz_F6104 s tk
  have hE := logDeriv_zeta_left_short_elem_lipschitz_F6104 s tk
  have hG := logDeriv_zeta_left_short_grid_F6104 k
  have hsplit :
      (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I)
        + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - s * I)
        + 1 / (2 * ((3 / 2 : ℂ) - s * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - s * I) / 2)) =
      (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I)
        + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I)
        + 1 / (2 * ((3 / 2 : ℂ) - tk * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2))
      + (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I)
        - LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I))
      + ((Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - s * I)
          + 1 / (2 * ((3 / 2 : ℂ) - s * I))
          + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - s * I) / 2))
        - (Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I)
          + 1 / (2 * ((3 / 2 : ℂ) - tk * I))
          + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2))) := by
    ring
  rw [hsplit]
  have htri1 := norm_add_le
    ((LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I)
        + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I)
        + 1 / (2 * ((3 / 2 : ℂ) - tk * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2))
      + (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I)
        - LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I)))
    ((Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - s * I)
        + 1 / (2 * ((3 / 2 : ℂ) - s * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - s * I) / 2))
      - (Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I)
        + 1 / (2 * ((3 / 2 : ℂ) - tk * I))
        + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2)))
  have htri2 := norm_add_le
    (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I)
      + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I)
      + 1 / (2 * ((3 / 2 : ℂ) - tk * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2))
    (LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - s * I)
      - LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I))
  have hG' : ‖LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) ((3 / 2 : ℂ) - tk * I)
      + Complex.log (2 * (π : ℂ)) - Complex.log ((3 / 2 : ℂ) - tk * I)
      + 1 / (2 * ((3 / 2 : ℂ) - tk * I))
      + (π : ℂ) / 2 * Complex.tan ((π : ℂ) * ((3 / 2 : ℂ) - tk * I) / 2)‖ ≤ 1.702 := by
    simpa [htk_def] using hG
  linarith

#print axioms vonMangoldt_abscissa_le_one_F6104
#print axioms vonMangoldt_vertical_hasDerivAt_F6104
#print axioms vonMangoldt_log_term_norm_F6104
#print axioms vonMangoldt_log_summable_F6104
#print axioms vonMangoldt_vertical_deriv_norm_le_F6104
#print axioms tan_three_halves_F6104

end SqShortLeftLeaves
end LeanLab.HelfgottMajor.Decomp457b
