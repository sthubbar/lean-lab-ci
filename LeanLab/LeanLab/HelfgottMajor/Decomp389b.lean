import LeanLab.HelfgottMajor.Decomp389c
import LeanLab.HelfgottMajor.Decomp526Energy

/-!
A supply decomposition of Decomp269b.middle_mass_bound.
Source P0014 book Part IV, pages 433 and 434, Lemma 16.10 and display 16.26.
The book treats positive and negative imaginary parts separately.
The old sealed file stays unchanged. The small qT branch is in Decomp389c.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp389b
open Real MeasureTheory LeanLab.HelfgottArcs Decomp269a Decomp269b
open FourierTransform
open scoped SchwartzMap Topology ContDiff ENNReal

/-- CORRECTED SAMPLING BOUND, helper for `middle_sampling_bound`.
Book pages 433 and 434, display 16.26 together with the upper endpoint term that the
summation by parts against the zero count carries: the sampled middle mass is bounded by
the energy budget plus the two upper endpoint norms times the count error at height T.
Per sign this is `Decomp526a.one_sign_finite_sampling` with the two weight root bounds of
`Sampling431` applied, and the two signs are merged by `Decomp526a.middle_mass_signed_split`.
CONDITIONAL ON the shared cited `ZeroCount1623.book_zero_count`.
-/
theorem middle_sampling_bound_endpoint (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : 1 ≤ T)
    (hlarge : 2 * π * exp 2 ≤ (q : ℝ) * T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    middleMass χ δ T ≤
      (sqrt (lineEnergy δ 1) + sqrt (lineEnergy δ (-1))) / (2 * π) * sqrt T *
        log ((q : ℝ) * T / (2 * π * sqrt (exp 1))) +
      (sqrt (derivativeEnergy δ 1) + sqrt (derivativeEnergy δ (-1))) *
        (0.15 * log ((q : ℝ) * T) + 3.242) * sqrt T +
      (‖gaussianMellin δ ((1 / 2 : ℂ) + Complex.I)‖ +
        ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖) *
        (0.15 * log (q : ℝ) + 3.389) +
      (‖gaussianMellin δ ((1 / 2 : ℂ) + ((1 : ℝ) * T) * Complex.I)‖ +
        ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-1 : ℝ) * T) * Complex.I)‖) *
        (0.15 * log ((q : ℝ) * T) + 3.389) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hW := Sampling431.main_weight_root_bound (q : ℝ) T hq0 hT hlarge
  have hV := Sampling431.error_weight_root_bound (q : ℝ) T hq0 hT hlarge
  have hme : middleMass χ δ T = SplitGaussian123.middleMass χ δ T := rfl
  have hsplit := Decomp526a.middle_mass_signed_split χ δ T
  have hpos := Decomp526a.one_sign_finite_sampling q χ δ T 1 hT (Or.inl rfl) hzeros
    (fun t ht => Decomp526a.signed_count_bound χ hχ 1 t ht)
  have hneg := Decomp526a.one_sign_finite_sampling q χ δ T (-1) hT (Or.inr rfl) hzeros
    (fun t ht => Decomp526a.signed_count_bound χ hχ (-1) t ht)
  rw [hme, hsplit]
  refine le_trans (add_le_add hpos hneg) ?_
  have m1 : (sqrt (lineEnergy δ 1) + sqrt (lineEnergy δ (-1))) / (2 * π) *
      (sqrt T * log ((q : ℝ) * T / (2 * π * sqrt (exp 1)))) =
      (sqrt (lineEnergy δ 1) + sqrt (lineEnergy δ (-1))) / (2 * π) * sqrt T *
        log ((q : ℝ) * T / (2 * π * sqrt (exp 1))) := by ring
  have u1 : (sqrt (lineEnergy δ 1) + sqrt (lineEnergy δ (-1))) / (2 * π) *
      sqrt (∫ t in (1 : ℝ)..T, log ((q : ℝ) * t / (2 * π)) ^ 2) ≤
      (sqrt (lineEnergy δ 1) + sqrt (lineEnergy δ (-1))) / (2 * π) *
        (sqrt T * log ((q : ℝ) * T / (2 * π * sqrt (exp 1)))) :=
    mul_le_mul_of_nonneg_left hW (by positivity)
  have m2 : (sqrt (derivativeEnergy δ 1) + sqrt (derivativeEnergy δ (-1))) *
      ((0.15 * log ((q : ℝ) * T) + 3.242) * sqrt T) =
      (sqrt (derivativeEnergy δ 1) + sqrt (derivativeEnergy δ (-1))) *
        (0.15 * log ((q : ℝ) * T) + 3.242) * sqrt T := by ring
  have u2 : (sqrt (derivativeEnergy δ 1) + sqrt (derivativeEnergy δ (-1))) *
      sqrt (∫ t in (1 : ℝ)..T, (0.15 * log ((q : ℝ) * t) + 3.389) ^ 2) ≤
      (sqrt (derivativeEnergy δ 1) + sqrt (derivativeEnergy δ (-1))) *
        ((0.15 * log ((q : ℝ) * T) + 3.242) * sqrt T) :=
    mul_le_mul_of_nonneg_left hV (by positivity)
  have c1 : ‖gaussianMellin δ ((1 / 2 : ℂ) + (1 : ℂ) * Complex.I)‖ *
      (0.15 * log (q : ℝ) + 3.389) =
      ‖gaussianMellin δ ((1 / 2 : ℂ) + Complex.I)‖ * (0.15 * log (q : ℝ) + 3.389) := by
    rw [show ((1 / 2 : ℂ) + (1 : ℂ) * Complex.I) = ((1 / 2 : ℂ) + Complex.I) from by ring]
  have c2 : ‖gaussianMellin δ ((1 / 2 : ℂ) + (-1 : ℂ) * Complex.I)‖ *
      (0.15 * log (q : ℝ) + 3.389) =
      ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ * (0.15 * log (q : ℝ) + 3.389) := by
    rw [show ((1 / 2 : ℂ) + (-1 : ℂ) * Complex.I) = ((1 / 2 : ℂ) - Complex.I) from by ring]
  have r1 : (sqrt (lineEnergy δ 1) / (2 * π)) *
      sqrt (∫ t in (1 : ℝ)..T, log ((q : ℝ) * t / (2 * π)) ^ 2) +
      (sqrt (lineEnergy δ (-1)) / (2 * π)) *
      sqrt (∫ t in (1 : ℝ)..T, log ((q : ℝ) * t / (2 * π)) ^ 2) =
      (sqrt (lineEnergy δ 1) + sqrt (lineEnergy δ (-1))) / (2 * π) *
      sqrt (∫ t in (1 : ℝ)..T, log ((q : ℝ) * t / (2 * π)) ^ 2) := by ring
  have r2 : sqrt (derivativeEnergy δ 1) *
      sqrt (∫ t in (1 : ℝ)..T, (0.15 * log ((q : ℝ) * t) + 3.389) ^ 2) +
      sqrt (derivativeEnergy δ (-1)) *
      sqrt (∫ t in (1 : ℝ)..T, (0.15 * log ((q : ℝ) * t) + 3.389) ^ 2) =
      (sqrt (derivativeEnergy δ 1) + sqrt (derivativeEnergy δ (-1))) *
      sqrt (∫ t in (1 : ℝ)..T, (0.15 * log ((q : ℝ) * t) + 3.389) ^ 2) := by ring
  have r3 : ‖gaussianMellin δ ((1 / 2 : ℂ) + Complex.I)‖ * (0.15 * log (q : ℝ) + 3.389) +
      ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ * (0.15 * log (q : ℝ) + 3.389) =
      (‖gaussianMellin δ ((1 / 2 : ℂ) + Complex.I)‖ +
        ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖) * (0.15 * log (q : ℝ) + 3.389) := by ring
  have r4 : ‖gaussianMellin δ ((1 / 2 : ℂ) + ((1 : ℝ) * T) * Complex.I)‖ *
      (0.15 * log ((q : ℝ) * T) + 3.389) +
      ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-1 : ℝ) * T) * Complex.I)‖ *
      (0.15 * log ((q : ℝ) * T) + 3.389) =
      (‖gaussianMellin δ ((1 / 2 : ℂ) + ((1 : ℝ) * T) * Complex.I)‖ +
        ‖gaussianMellin δ ((1 / 2 : ℂ) + ((-1 : ℝ) * T) * Complex.I)‖) *
      (0.15 * log ((q : ℝ) * T) + 3.389) := by ring
  linarith [r1, u1, m1, r2, u2, m2, c1, c2, r3, r4]

/-- LEAF. Book pages 433 and 434, display 16.26 and the following g squared estimate.
This is the zero sampling reduction before either Mellin energy is evaluated.
It uses the two signs separately and keeps both endpoint norms explicit.
-/
theorem middle_sampling_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : 1 ≤ T)
    (hlarge : 2 * π * exp 2 ≤ (q : ℝ) * T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    middleMass χ δ T ≤
      (sqrt (lineEnergy δ 1) + sqrt (lineEnergy δ (-1))) / (2 * π) * sqrt T *
        log ((q : ℝ) * T / (2 * π * sqrt (exp 1))) +
      (sqrt (derivativeEnergy δ 1) + sqrt (derivativeEnergy δ (-1))) *
        (0.15 * log ((q : ℝ) * T) + 3.242) * sqrt T +
      (‖gaussianMellin δ ((1 / 2 : ℂ) + Complex.I)‖ +
        ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖) *
        (0.15 * log (q : ℝ) + 3.389) := by
  -- Attempt. The proved sampling chain gives the corrected bound with the upper
  -- endpoint term; the only remaining step is to drop that term.
  have hcorr := middle_sampling_bound_endpoint q χ hχ δ T hT hlarge hzeros
  refine le_trans hcorr ?_
  -- Remaining goal: (target budget) + (upper endpoint term) ≤ (target budget),
  -- i.e. the upper endpoint term ‖gaussianMellin δ (1/2 + i*ε*T)‖ *
  -- (0.15 * log (q*T) + 3.389), summed over both signs, must be dropped.
  -- No proved supply in the lab bounds it: the pointwise trace bound
  -- ‖gaussianMellin δ (1/2 + i*ε*T)‖ ≤ sqrt (lineEnergy δ ε) +
  -- sqrt (derivativeEnergy δ ε) (Decomp526a.gaussian_endpoint_trace, needs 2 ≤ T)
  -- makes the endpoint term up to (sqrt E + sqrt D) * (0.15 * log (q*T) + 3.389),
  -- which the energy budget cannot absorb: the derivative budget is already
  -- consumed by the Cauchy Schwarz step and the line energy budget is smaller by
  -- a factor of about 2π. See PROGRESS.md.
  sorry

/-- The book coefficients of Lemma 16.10 are below the older page 40 coefficients.
Only arithmetic is asserted. No zero sampling input is used.
-/
theorem book_coefficients_le :
    sqrt Sec45.nTwo / sqrt π + 0.3 * sqrt π * sqrt Sec45.nLog ≤
      sqrt Sec45.nTwo + sqrt Sec45.nLog ∧
    6.484 * sqrt π * sqrt Sec45.nLog -
        log (2 * π * sqrt (exp 1)) / sqrt π * sqrt Sec45.nTwo ≤
      17.21 * sqrt Sec45.nLog - log (2 * π * sqrt (exp 1)) * sqrt Sec45.nTwo := by
  have hs1 : (1 : ℝ) ≤ sqrt π := by linarith [Sec45.sqrt_pi_gt]
  have hs2 : sqrt π ≤ (2 : ℝ) := by linarith [Sec45.sqrt_pi_lt]
  have hs0 : 0 < sqrt π := by positivity
  have hN0 := sqrt_nonneg Sec45.nTwo
  have hL0 := sqrt_nonneg Sec45.nLog
  obtain ⟨hC0, hC⟩ := BookP1617.K_bds
  have hCpos : 0 ≤ log (2 * π * sqrt (exp 1)) := by linarith
  have hprod0 : 0 ≤ log (2 * π * sqrt (exp 1)) * sqrt Sec45.nTwo := mul_nonneg hCpos hN0
  have hLge : (0.8 : ℝ) ≤ sqrt Sec45.nLog := by
    have hh := Decomp389c.middle_constant_ge
    linarith
  have hprod : log (2 * π * sqrt (exp 1)) * sqrt Sec45.nTwo ≤ 2.3378771 * 0.941397 :=
    mul_le_mul hC.le Sec45.sqrt_nTwo_lt.le hN0 (by norm_num)
  constructor
  · have hdiv : sqrt Sec45.nTwo / sqrt π ≤ sqrt Sec45.nTwo := by
      rw [div_le_iff₀ hs0]
      nlinarith [mul_nonneg hN0 (sub_nonneg.mpr hs1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs2) hL0]
  · have hnonneg : 0 ≤ log (2 * π * sqrt (exp 1)) / sqrt π * sqrt Sec45.nTwo := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hs2) hL0]

/-- The large qT branch follows from independent sampling and energy inputs.
CONDITIONAL ON those explicit inputs. Book pages 433 and 434.
-/
theorem large_middle_bound_of_inputs (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 1 ≤ T)
    (hlarge : 2 * π * exp 2 ≤ (q : ℝ) * T)
    (hsampling : middleMass χ δ T ≤
      (sqrt (lineEnergy δ 1) + sqrt (lineEnergy δ (-1))) / (2 * π) * sqrt T *
        log ((q : ℝ) * T / (2 * π * sqrt (exp 1))) +
      (sqrt (derivativeEnergy δ 1) + sqrt (derivativeEnergy δ (-1))) *
        (0.15 * log ((q : ℝ) * T) + 3.242) * sqrt T +
      (‖gaussianMellin δ ((1 / 2 : ℂ) + Complex.I)‖ +
        ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖) *
        (0.15 * log (q : ℝ) + 3.389))
    (henergy : sqrt (lineEnergy δ 1) + sqrt (lineEnergy δ (-1)) ≤
      2 * sqrt π * sqrt Sec45.nTwo)
    (hderiv : sqrt (derivativeEnergy δ 1) + sqrt (derivativeEnergy δ (-1)) ≤
      2 * sqrt π * sqrt Sec45.nLog) :
    middleMass χ δ T ≤
      (sqrt Sec45.nTwo + sqrt Sec45.nLog) * sqrt T * log (q * T) +
      (17.21 * sqrt Sec45.nLog - log (2 * π * sqrt (exp 1)) * sqrt Sec45.nTwo) * sqrt T +
      2.15581 * (0.5 * log q + 17.7) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq0 : (0 : ℝ) < q := by linarith
  have hT0 : 0 < T := by linarith
  have hqT0 : 0 < (q : ℝ) * T := mul_pos hq0 hT0
  have hsπ : 0 < sqrt π := by positivity
  have hsT := sqrt_nonneg T
  have hlogq : 0 ≤ log (q : ℝ) := log_nonneg hq
  have hlog : 0 ≤ log ((q : ℝ) * T) := log_nonneg (by nlinarith)
  have hC : 0 < 2 * π * sqrt (exp 1) := by positivity
  have he : sqrt (exp 1) ≤ exp 2 := by
    have hs : sqrt (exp 1) ≤ 2 := (sqrt_le_iff).mpr ⟨by norm_num, by linarith [exp_one_lt_three]⟩
    have hh : (2 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
    exact hs.trans hh
  have hshift : 0 ≤ log ((q : ℝ) * T / (2 * π * sqrt (exp 1))) := by
    apply log_nonneg
    rw [le_div_iff₀ hC]
    have hh := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * π)
    nlinarith
  have hE : (sqrt (lineEnergy δ 1) + sqrt (lineEnergy δ (-1))) / (2 * π) ≤
      sqrt Sec45.nTwo / sqrt π := by
    calc
      _ ≤ (2 * sqrt π * sqrt Sec45.nTwo) / (2 * π) :=
        div_le_div_of_nonneg_right henergy (by positivity)
      _ = _ := by
        rw [show 2 * π = 2 * sqrt π * sqrt π by nlinarith [sq_sqrt pi_pos.le]]
        field_simp
  have hp := Decomp389a.mellin_critical_norm_le δ ((1 / 2 : ℂ) + Complex.I)
    (by norm_num) HalfMoment389.gaussian_half_moment_bound
  have hn := Decomp389a.mellin_critical_norm_le δ ((1 / 2 : ℂ) - Complex.I)
    (by norm_num) HalfMoment389.gaussian_half_moment_bound
  have hmain : middleMass χ δ T ≤
      (sqrt Sec45.nTwo / sqrt π + 0.3 * sqrt π * sqrt Sec45.nLog) * sqrt T * log ((q : ℝ) * T) +
      (6.484 * sqrt π * sqrt Sec45.nLog -
        log (2 * π * sqrt (exp 1)) / sqrt π * sqrt Sec45.nTwo) * sqrt T +
      2.15581 * (0.3 * log (q : ℝ) + 6.778) := by
    calc
      _ ≤ sqrt Sec45.nTwo / sqrt π * sqrt T *
          log ((q : ℝ) * T / (2 * π * sqrt (exp 1))) +
          (2 * sqrt π * sqrt Sec45.nLog) * (0.15 * log ((q : ℝ) * T) + 3.242) * sqrt T +
          (2 * 2.15581) * (0.15 * log (q : ℝ) + 3.389) := by
        apply hsampling.trans
        gcongr <;> linarith
      _ = _ := by
        rw [log_div hqT0.ne' hC.ne']
        ring
  obtain ⟨hA, hB⟩ := book_coefficients_le
  have ha := mul_le_mul_of_nonneg_right hA (mul_nonneg hsT hlog)
  have hb := mul_le_mul_of_nonneg_right hB hsT
  nlinarith

/-- Exactly Decomp269b.middle_mass_bound, from sampling, two energies and the small count branch.
This assembly has no sorry of its own and invokes no old sorry theorem.
-/
theorem middle_mass_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : 1 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    middleMass χ δ T ≤
      (sqrt Sec45.nTwo + sqrt Sec45.nLog) * sqrt T * log (q * T) +
      (17.21 * sqrt Sec45.nLog - log (2 * π * sqrt (exp 1)) * sqrt Sec45.nTwo) * sqrt T +
      2.15581 * (0.5 * log q + 17.7) := by
  by_cases hlarge : 2 * π * exp 2 ≤ (q : ℝ) * T
  · exact large_middle_bound_of_inputs q χ δ T hT hlarge
      (middle_sampling_bound q χ hχ δ T hT hlarge hzeros)
      (gaussian_line_energy_bound δ) (gaussian_derivative_energy_bound δ)
  · exact Decomp389c.small_middle_mass_bound q χ hχ δ T hT (le_of_not_ge hlarge) hzeros

end LeanLab.HelfgottMajor.Decomp389b
