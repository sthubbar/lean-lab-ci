import LeanLab.PNTPort.StrongPNT.ZetaBounds

/-! An integer cutoff bound for complex zeta. AI wrote the Lean code. -/

namespace LeanLab.ExceptionalSet.Task753

open Complex MeasureTheory Set

/-- The first order Euler Maclaurin estimate at a positive integer cutoff.
See Titchmarsh, section 2.1, display 2.1.5. -/
theorem karLemma5_euler_bound (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℂ) ^ s) -
        (N : ℂ) ^ (1 - s) / (s - 1)‖ ≤
      (1 / 2 + ‖s‖ / (2 * s.re)) * (N : ℝ) ^ (-s.re) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hsum : (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) =
      ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℂ) ^ s := by
    have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hr, Finset.sum_insert (by simp)]
    simp [Complex.zero_cpow hs0]
  let f (x : ℝ) := ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))
  have hf : IntegrableOn f (Ioi (N : ℝ)) := integrableOn_of_Zeta0_fun hN hs
  have hpower : -s.re - 1 < -1 := by linarith
  have hnorm : ∀ x ∈ Ioi (N : ℝ), ‖f x‖ ≤ (1 / 2 : ℝ) * x ^ (-s.re - 1) := by
    intro x hx
    have hx0 : 0 < x := hNr.trans hx
    have hcast : (⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ) = ((⌊x⌋ + 1 / 2 - x : ℝ) : ℂ) := by
      push_cast
      ring
    have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
    dsimp only [f]
    rw [hcast, norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre]
    exact mul_le_mul_of_nonneg_right (ZetaSum_aux1_3 x) (Real.rpow_nonneg hx0.le _)
  have hi : ‖∫ x in Ioi (N : ℝ), f x‖ ≤ (N : ℝ) ^ (-s.re) / (2 * s.re) := by
    calc
      _ ≤ ∫ x in Ioi (N : ℝ), ‖f x‖ := norm_integral_le_integral_norm f
      _ ≤ ∫ x in Ioi (N : ℝ), (1 / 2 : ℝ) * x ^ (-s.re - 1) :=
        integral_mono_ae hf.norm ((integrableOn_Ioi_rpow_of_lt hpower hNr).const_mul _)
          ((ae_restrict_mem measurableSet_Ioi).mono hnorm)
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hpower hNr]
        rw [show -s.re - 1 + 1 = -s.re by ring]
        ring
  have hmain : (- (N : ℂ) ^ (1 - s)) / (1 - s) = (N : ℂ) ^ (1 - s) / (s - 1) := by
    rw [show 1 - s = -(s - 1) by ring, neg_div_neg_eq]
  rw [← Zeta0EqZeta hN hs hs1, riemannZeta0_apply, hsum, hmain]
  change ‖_ + (_ + -(N : ℂ) ^ (-s) / 2 + s * ∫ x in Ioi (N : ℝ), f x) - _ - _‖ ≤ _
  rw [show (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℂ) ^ s) +
          ((N : ℂ) ^ (1 - s) / (s - 1) + -(N : ℂ) ^ (-s) / 2 + s * ∫ x in Ioi (N : ℝ), f x) -
          (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℂ) ^ s) - (N : ℂ) ^ (1 - s) / (s - 1) =
        -(N : ℂ) ^ (-s) / 2 + s * ∫ x in Ioi (N : ℝ), f x by ring]
  refine (norm_add_le _ _).trans ?_
  have hn : ‖(N : ℂ) ^ (-s)‖ = (N : ℝ) ^ (-s.re) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hNr (-s)
  rw [norm_mul, norm_div, norm_neg, hn, show ‖(2 : ℂ)‖ = 2 by norm_num]
  calc
    _ ≤ (N : ℝ) ^ (-s.re) / 2 + ‖s‖ * ((N : ℝ) ^ (-s.re) / (2 * s.re)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (norm_nonneg s))
    _ = _ := by ring

/-- Karacuba 1971, page 244, Lemma 5 at positive integer cutoffs and bounded height.
The constant is uniform over the half plane to the right of a fixed positive real part. -/
theorem karLemma5_bounded_height (N : ℕ) (hN : 1 ≤ N) {σ₀ T : ℝ} (hσ₀ : 0 < σ₀)
    (hT : 0 ≤ T) {s : ℂ} (hs : σ₀ ≤ s.re) (hsT : |s.im| ≤ T) (hs1 : s ≠ 1) :
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℂ) ^ s) -
        (N : ℂ) ^ (1 - s) / (s - 1)‖ ≤
      (1 + T / (2 * σ₀)) * (N : ℝ) ^ (-s.re) := by
  have hs0 : 0 < s.re := hσ₀.trans_le hs
  refine (karLemma5_euler_bound N hN hs0 hs1).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  have hnorm : ‖s‖ ≤ s.re + T := by
    simpa only [abs_of_pos hs0] using
      (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add le_rfl hsT)
  calc
    1 / 2 + ‖s‖ / (2 * s.re) ≤ 1 / 2 + (s.re + T) / (2 * s.re) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hnorm (by positivity))
    _ = 1 + T / (2 * s.re) := by field_simp; ring
    _ ≤ 1 + T / (2 * σ₀) := by gcongr

end LeanLab.ExceptionalSet.Task753

#print axioms LeanLab.ExceptionalSet.Task753.karLemma5_euler_bound
#print axioms LeanLab.ExceptionalSet.Task753.karLemma5_bounded_height
