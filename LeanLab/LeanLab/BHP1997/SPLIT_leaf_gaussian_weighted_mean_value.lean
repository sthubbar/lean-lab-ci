/-
Route burst burst-20261124, session S4, KEEP GOING after unit S4-28, BHP1997, split of
`S64LowExcCharNP.leaf_gaussian_weighted_mean_value` in SPLIT_leaf_plancherel_log_window.lean.

P0069 Baker Harman Pintz 1997, page 44, proof of Lemma 29, the variant of [8] Lemma 2 with
the Gaussian weight `w(u) = exp(-u^2/4)`. Gallagher's argument has two steps:
* `leaf_gaussian_expansion`: expanding `|F(u)|^2 = F(u) conj F(u)` and integrating in `u`
  first, the weighted mean value is the double integral of `h(t) conj h(s)` against the
  Fourier transform of `w`, which is `2 √π exp(-(t-s)^2)`. Fubini and the Gaussian integral.
* `leaf_gaussian_kernel_schur`, PROVED here by S4 KEEP GOING: the double integral is at most `2π ∫ |h|^2`, by
  `|h(t) h(s)| ≤ (|h(t)|^2 + |h(s)|^2)/2` and `∫_ℝ 2 √π exp(-x^2) dx = 2π`.
* `leaf_gaussian_weighted_mean_value_of_leaves`: PROVED from the two leaves with `K = 2π`.
`leaf_gaussian_weighted_mean_value_split_twin` checks the exact statement of the earlier leaf.

AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.SPLIT_leaf_plancherel_log_window
import LeanLab.BHP1997.Gaussian712

namespace LeanLab.BHP1997.S64LowExcCharNP
open Complex MeasureTheory

/-- Standard analysis, Fubini for a continuous function on a box. -/
theorem interval_integral_swap_of_continuous {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- Standard analysis. The Gaussian kernel `2 √π exp(-(t-s)^2)` integrates over any
interval in `s` to at most `2π`. -/
theorem gaussian_kernel_interval_le (t T : ℝ) (hT : 0 ≤ T) :
    ∫ s in (-T)..T, 2 * Real.sqrt Real.pi * Real.exp (-(t - s) ^ 2) ≤ 2 * Real.pi := by
  have h1 := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => 2 * Real.sqrt Real.pi * Real.exp (-x ^ 2)) t (a := -T) (b := T)
  rw [h1]
  have hint : Integrable (fun x : ℝ => 2 * Real.sqrt Real.pi * Real.exp (-x ^ 2)) := by
    have := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
      (2 * Real.sqrt Real.pi)
    simpa using this
  have hle : t - T ≤ t - -T := by linarith
  rw [intervalIntegral.integral_of_le hle]
  refine (setIntegral_le_integral hint (ae_of_all _ (fun x => ?_))).trans (le_of_eq ?_)
  · show (0 : ℝ) ≤ 2 * Real.sqrt Real.pi * Real.exp (-x ^ 2)
    positivity
  · rw [integral_const_mul]
    have hg := integral_gaussian 1
    simp only [neg_mul, one_mul, div_one] at hg
    rw [hg, mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]


/-- Page 44, proof of Lemma 29: the Gaussian weighted variant of [8] Lemma 2, PROVED from
`leaf_gaussian_expansion` and `leaf_gaussian_kernel_schur` with `K = 2π`: the weighted
mean value is a real number at most the modulus of the double integral. -/
theorem leaf_gaussian_weighted_mean_value_of_leaves :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 0 ≤ T → ∀ h : ℝ → ℂ, Continuous h →
      ∫ u : ℝ, Real.exp (-(1 / 4) * u ^ 2) *
          ‖∫ t in (-T)..T, h t * cexp ((u : ℂ) * ((t : ℂ) * I))‖ ^ 2 ≤
        K * ∫ t in (-T)..T, ‖h t‖ ^ 2 := by
  refine ⟨2 * Real.pi, by positivity, ?_⟩
  intro T hT h hh
  have hA := leaf_gaussian_expansion T hT h hh
  have hB := leaf_gaussian_kernel_schur T hT h hh
  rw [← hA, Complex.norm_real, Real.norm_eq_abs] at hB
  exact (le_abs_self _).trans hB

/-- The split closes exactly the statement of `leaf_gaussian_weighted_mean_value`. -/
theorem leaf_gaussian_weighted_mean_value_split_twin :
    type_of% @leaf_gaussian_weighted_mean_value :=
  leaf_gaussian_weighted_mean_value_of_leaves

end LeanLab.BHP1997.S64LowExcCharNP

#print axioms LeanLab.BHP1997.S64LowExcCharNP.leaf_gaussian_weighted_mean_value_of_leaves
#print axioms LeanLab.BHP1997.S64LowExcCharNP.leaf_gaussian_kernel_schur
#print axioms LeanLab.BHP1997.S64LowExcCharNP.interval_integral_swap_of_continuous
#print axioms LeanLab.BHP1997.S64LowExcCharNP.gaussian_kernel_interval_le
