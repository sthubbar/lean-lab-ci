/-
Helfgott https://arxiv.org/abs/1312.7748v2 pages 50, 59, 60 and 63.
Independent first moment split. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Decomp420e
import LeanLab.Helfgott2013.MellinL1
namespace LeanLab.Ternary.Task580
open MeasureTheory

/-- The eta star weight at the fixed scale 49.
Helfgott page 59 equation 7.15 and page 60 equation 7.20. -/
noncomputable def starWeight (t : ℝ) : ℝ :=
  LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2 (49 * t)

/-- The norm of the eta star Fourier sum.
Helfgott page 50 weighted triangle step. -/
noncomputable def starNorm (x α : ℝ) : ℝ :=
  ‖LeanLab.HelfgottArcs.S starWeight α x‖


/-- The compact eta two weight is nonnegative.
Helfgott page 25 equation 4.10 and the definition of eta two. -/
theorem eta2_nonneg (t : ℝ) : 0 ≤ LeanLab.HelfgottArcs.eta2 t := by
  unfold LeanLab.HelfgottArcs.eta2
  split_ifs <;> positivity

/-- The Gaussian phi weight is nonnegative.
Helfgott page 59 definition before equation 7.16. -/
theorem phi_nonneg (t : ℝ) : 0 ≤ LeanLab.HelfgottArcs.etaT2 t := by
  unfold LeanLab.HelfgottArcs.etaT2
  split_ifs <;> positivity

/-- The actual Mellin smoothing is nonnegative.
Helfgott page 60 equation 7.19 and the multiplicative convolution definition. -/
theorem etaStar_nonneg (t : ℝ) :
    0 ≤ LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2 t := by
  unfold LeanLab.HelfgottArcs.mconv
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact div_nonneg (mul_nonneg (eta2_nonneg y) (phi_nonneg _)) hy.le

/-- The absolute eta star Fourier sum is at most its nonnegative coefficient mass.
Helfgott page 50 first bound after the weighted triangle step. -/
theorem starNorm_le_mass {x : ℝ} (hx : 0 < x) (α : ℝ) :
    starNorm x α ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
      LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
        LeanLab.HelfgottArcs.etaT2 (49 * (n / x)) := by
  unfold starNorm starWeight
  rw [Task420.S_eq_charSeries]
  unfold Task420.charSeries
  have hcoeff (n : ℕ) :
      ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
            LeanLab.HelfgottArcs.etaT2 (49 * (n / x)) : ℂ) *
          LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ =
        (ArithmeticFunction.vonMangoldt n : ℝ) *
          LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
            LeanLab.HelfgottArcs.etaT2 (49 * (n / x)) := by
    rw [norm_mul, LeanLab.Ternary.MMS.norm_e, mul_one, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      abs_of_nonneg (etaStar_nonneg _)]
  have hs : Summable fun n : ℕ =>
      ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
            LeanLab.HelfgottArcs.etaT2 (49 * (n / x)) : ℂ) *
          LeanLab.Ternary.MMS.e ((n : ℝ) * α)‖ := by
    simpa only [norm_mul, LeanLab.Ternary.MMS.norm_e, mul_one] using
      Task420.etaStar_coefficients_summable hx
  simpa only [hcoeff] using norm_tsum_le_tsum_norm hs

/-- The mass of the fixed eta star smoothing.
Helfgott page 60 equation 7.20, from the Mellin convolution mass formula,
the eta two integral one and the Gaussian phi integral sqrt pi over two. -/
theorem starWeight_integral :
    (∫ t in Set.Ioi (0 : ℝ), starWeight t) =
      Real.sqrt (Real.pi / 2) / LeanLab.Helfgott2013.κ := by
  have heq : (∫ t in Set.Ioi (0 : ℝ), starWeight t) =
      ∫ t in Set.Ioi (0 : ℝ), LeanLab.Helfgott2013.MellinL2.mellin (49 * t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact Task420.etaStar_eq_mellin (mul_nonneg (by norm_num) (le_of_lt ht))
  rw [heq]
  have h := integral_comp_mul_left_Ioi LeanLab.Helfgott2013.MellinL2.mellin
    0 (by norm_num : (0 : ℝ) < 49)
  simpa [LeanLab.Helfgott2013.MellinL1.mellin_integral.2,
    LeanLab.Helfgott2013.κ, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

/-- LEAF. The arithmetic first moment differs from its integral main term
by the explicit error at the fixed scale 49.
Helfgott page 59 equation 7.16 and page 63 display before equation 7.27.
This statement estimates the error alone and does not evaluate the integral. -/
theorem star_mass_error (x : ℝ) (hx : 4.9e26 ≤ x) :
    |(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * starWeight (n / x)) -
      x * (∫ t in Set.Ioi (0 : ℝ), starWeight t)| ≤
      1.9075e-8 * x / LeanLab.Helfgott2013.κ := by
  have hκ : LeanLab.Helfgott2013.κ = 49 := rfl
  rw [hκ]
  have hInt : (∫ t in Set.Ioi (0 : ℝ), starWeight t) =
      Real.sqrt (Real.pi / 2) / LeanLab.Helfgott2013.κ := by
    exact starWeight_integral
  rw [hInt]
  -- Attempt: Abel-summation reduction.
  --   ∑' n, Λ n * starWeight (n / x) = -∫ t, Chebyshev.psi t * deriv starWeight (t / x) / x
  --   x * ∫ starWeight = -∫ t, t * deriv starWeight (t / x) / x
  -- so the mass error is ∫ t, (t - Chebyshev.psi t) * deriv starWeight (t / x) / x.
  -- Bounding this requires |Chebyshev.psi t - t| ≤ ε · t for t up to x × (derivative support),
  -- with ε ≲ 1.7e-9 (since ∫ u * |deriv starWeight u| du ≈ 0.23 and 1.9075e-8 / 49 ≈ 3.9e-10).
  -- No such unconditional linear bound is available:
  --   * Mathlib / the lab have no explicit |ψ(t) - t| ≤ εt bound with ε < 1.7e-9 out to
  --     t ~ 5e25 (PNT gives o(t) only, with no usable explicit constant).
  --   * The lab's psi_explicit_bklnw (Feed1122Decomp580b.lean) is itself SORRY; its
  --     SplitPsiExplicitBklnw components are unproved (BKLNW arXiv 2002.11068v2).
  --   * PsiOneRH.psi1_explicit_RH and DudekTrudgian.Zr_eq_Zreal require full RH.
  --   * Both plan routes (second-duet / chain-duet) reduce this leaf to the cited inputs
  --     RHUpTo (3·10^12, Platt-Trudgian) and TrudgianN70 gZ.
  --   * RHUpTo (RamareSaouter2003.Lemma3Zeta.lean:46) is a `def` with no proof; it occurs
  --     only as a hypothesis hRH : RHUpTo ... (never proved, not even to 3e12 or 3.3e9).
  --   * TrudgianN70 gZ (Dudek2014.SigmaTrudgian.lean:25) is a `def` with no proof; it occurs
  --     only as a hypothesis hN : TrudgianN70 ... (never proved anywhere in the repo).
  --   * A grep of the repo for proofs of `RHUpTo 3e12` or `TrudgianN70 gZ` returned none.
  -- Since the statement is sealed and these cited inputs are unproved, the sorry cannot be
  -- closed here without assuming them (forbidden). Left open so the file compiles.
  sorry

/-- The explicit first moment follows from the mass identity and error bound.
Helfgott page 63 display before equation 7.27.
CONDITIONAL ON star_mass_error. -/
theorem star_mass_upper (x : ℝ) (hx : 4.9e26 ≤ x) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
      LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
        LeanLab.HelfgottArcs.etaT2 (49 * (n / x))) ≤
      (Real.sqrt (Real.pi / 2) + 1.9075e-8) * x / LeanLab.Helfgott2013.κ := by
  have h := (abs_le.mp (star_mass_error x hx)).2
  rw [starWeight_integral] at h
  change (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * starWeight (n / x)) ≤ _
  calc
    _ ≤ x * (Real.sqrt (Real.pi / 2) / LeanLab.Helfgott2013.κ) +
        1.9075e-8 * x / LeanLab.Helfgott2013.κ := by linarith
    _ = _ := by ring

/-- The first moment bound supplies the required L infinity estimate.
Helfgott page 50 and page 63 before equation 7.27.
CONDITIONAL ON star_mass_upper. -/
theorem starNorm_uniform (x : ℝ) (hx : 4.9e26 ≤ x) (α : ℝ) :
    starNorm x α ≤ (Real.sqrt (Real.pi / 2) + 1.9075e-8) * x /
      LeanLab.Helfgott2013.κ := by
  exact (starNorm_le_mass (by linarith) α).trans (star_mass_upper x hx)

end LeanLab.Ternary.Task580
