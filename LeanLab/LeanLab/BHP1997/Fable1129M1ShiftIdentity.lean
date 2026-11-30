/-
P0069 Baker Harman Pintz 1997, page 43 display 5.2. CLOUD S5, burst fable-20261129, step
m1-fartop, stacked on Fable1129M1CutFar.lean.

The SHIFT IDENTITY, the common first sub-step of the three LEAFs `leaf_far_top`,
`leaf_far_mid` and `leaf_cut_near_dyadic` under the lab truncation of display 5.2: a
Dirichlet polynomial with the multiplier `cutWeight U2 N m - cutWeight U1 N m` is an average
over shifts `U1 ≤ u ≤ U2` of the height of the unweighted polynomial,

  `∑ c(m) (W_{U2}(m) - W_{U1}(m)) χ(m) m^(-1/2 - it)
     = (1/(2πi)) ∫_{U1}^{U2} (N^(iu) G(t + u) - N^(-iu) G(t - u)) du/u`,

`G(s) = ∑ c(m) χ(m) m^(-1/2 - is)`. Titchmarsh, The Theory of the Riemann Zeta Function,
Lemma 3.12; Montgomery Vaughan, Multiplicative Number Theory I, Section 5.1.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1CutSteps

namespace LeanLab.BHP1997.Fable1129M1ShiftIdentity
open Complex Fable1129M1CutSteps
open scoped BigOperators
open MeasureTheory

/-- The difference of two truncated Dirichlet integrals is the integral over the range of
shifts between them: `cutWeight U2 N m - cutWeight U1 N m = (1/π) ∫_{U1}^{U2} sin(u log(N/m)) du/u`.
Montgomery Vaughan, Multiplicative Number Theory I, Section 5.1. -/
theorem cutWeight_diff_eq_integral {U1 U2 : ℝ} (hU1 : 0 < U1) (hU : U1 ≤ U2) (N : ℝ) (m : ℕ) :
    cutWeight U2 N m - cutWeight U1 N m =
      (1 / Real.pi) * ∫ u in U1..U2, Real.sin (u * Real.log (N / (m : ℝ))) / u := by
  have hU2 : 0 < U2 := lt_of_lt_of_le hU1 hU
  unfold cutWeight
  rw [sin_div_integral_eq hU2.le, sin_div_integral_eq hU1.le, ← mul_sub]
  congr 1
  unfold LeanLab.PNTPort.Perron.sineIntegral
  rw [intervalIntegral.integral_interval_sub_left
    (Real.continuous_sinc.intervalIntegrable _ _) (Real.continuous_sinc.intervalIntegrable _ _)]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := U1) (b := U2) Real.sinc
    (Real.log (N / (m : ℝ)))
  rw [smul_eq_mul] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun u hu => ?_)
  rw [Set.uIcc_of_le hU] at hu
  have hu0 : u ≠ 0 := (lt_of_lt_of_le hU1 hu.1).ne'
  symm
  show Real.sin (u * Real.log (N / (m : ℝ))) / u = _
  rw [div_eq_iff hu0, LeanLab.PNTPort.Perron.mul_sinc_mul_mul, mul_comm]

/-- One term of the shift identity: `sin(u log(N/m)) = ((N/m)^(iu) - (N/m)^(-iu))/(2i)` and
`(N/m)^(iu) m^(-1/2 - it) = N^(iu) m^(-1/2 - i(t + u))`. -/
theorem term_identity {N : ℝ} (hN : 0 < N) {m : ℕ} (hm : 0 < m) (t u : ℝ) (k : ℂ) :
    ((Real.sin (u * Real.log (N / (m : ℝ))) : ℝ) : ℂ) *
        (k / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      (1 / (2 * I)) *
        ((N : ℂ) ^ ((u : ℂ) * I) * (k / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t + u : ℝ) : ℂ) * I)) -
          (N : ℂ) ^ (-((u : ℂ) * I)) * (k / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t - u : ℝ) : ℂ) * I))) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hI : (1 : ℂ) / (2 * I) = -I / 2 := by
    rw [div_eq_div_iff (by simp) (by norm_num)]
    linear_combination (2 : ℂ) * I_sq
  have e1 : (m : ℂ) ^ ((1 / 2 : ℂ) + ((t + u : ℝ) : ℂ) * I) =
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) * (m : ℂ) ^ ((u : ℂ) * I) := by
    rw [← Complex.cpow_add _ _ hm0]; congr 1; push_cast; ring
  have e2 : (m : ℂ) ^ ((1 / 2 : ℂ) + ((t - u : ℝ) : ℂ) * I) =
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) * (m : ℂ) ^ (-((u : ℂ) * I)) := by
    rw [← Complex.cpow_add _ _ hm0]; congr 1; push_cast; ring
  have hA : (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hm0 h.1
  have hlogm : Complex.log (m : ℂ) = ((Real.log m : ℝ) : ℂ) := (Complex.natCast_log).symm
  have hlogN : Complex.log (N : ℂ) = ((Real.log N : ℝ) : ℂ) := (Complex.ofReal_log hN.le).symm
  have hPQ : ∀ (z w : ℂ), Complex.exp (z * -w) = (Complex.exp (z * w))⁻¹ := by
    intro z w; rw [mul_neg, Complex.exp_neg]
  rw [e1, e2, hI, Complex.cpow_def_of_ne_zero hm0 ((u : ℂ) * I),
    Complex.cpow_def_of_ne_zero hm0 (-((u : ℂ) * I)),
    Complex.cpow_def_of_ne_zero hN0 ((u : ℂ) * I), Complex.cpow_def_of_ne_zero hN0 (-((u : ℂ) * I)),
    hlogm, hlogN, hPQ, hPQ, Real.log_div hN.ne' hmr.ne', Complex.ofReal_sin, Complex.sin]
  have hs1 : Complex.exp (-((u * (Real.log N - Real.log m) : ℝ) : ℂ) * I) =
      (Complex.exp (((Real.log N : ℝ) : ℂ) * ((u : ℂ) * I)))⁻¹ *
        Complex.exp (((Real.log m : ℝ) : ℂ) * ((u : ℂ) * I)) := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
  have hs2 : Complex.exp (((u * (Real.log N - Real.log m) : ℝ) : ℂ) * I) =
      Complex.exp (((Real.log N : ℝ) : ℂ) * ((u : ℂ) * I)) *
        (Complex.exp (((Real.log m : ℝ) : ℂ) * ((u : ℂ) * I)))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hs1, hs2]
  have hP := Complex.exp_ne_zero (((Real.log N : ℝ) : ℂ) * ((u : ℂ) * I))
  have hQ := Complex.exp_ne_zero (((Real.log m : ℝ) : ℂ) * ((u : ℂ) * I))
  generalize Complex.exp (((Real.log N : ℝ) : ℂ) * ((u : ℂ) * I)) = P at hP ⊢
  generalize Complex.exp (((Real.log m : ℝ) : ℂ) * ((u : ℂ) * I)) = Q at hQ ⊢
  generalize (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = A at hA ⊢
  field_simp
  ring

/-- The SHIFT IDENTITY under display 5.2 of P0069 page 43: the Dirichlet polynomial with the
multiplier `cutWeight U2 N m - cutWeight U1 N m` is `1/(2πi)` times the integral over the
shifts `U1 ≤ u ≤ U2` of `(N^(iu) G(t + u) - N^(-iu) G(t - u))/u`, where
`G(s) = ∑ c(m) χ(m) m^(-1/2 - is)`. Titchmarsh, The Theory of the Riemann Zeta Function,
Lemma 3.12; Montgomery Vaughan, Multiplicative Number Theory I, Section 5.1. -/
theorem shift_identity {U1 U2 N : ℝ} (hU1 : 0 < U1) (hU : U1 ≤ U2) (hN : 0 < N)
    (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m) (c : ℕ → ℝ) (χ : ℕ → ℂ) (t : ℝ) :
    ∑ m ∈ S, (((c m * (cutWeight U2 N m - cutWeight U1 N m) : ℝ) : ℂ) * χ m) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      1 / (2 * (Real.pi : ℂ) * I) * ∫ u in U1..U2,
        ((N : ℂ) ^ ((u : ℂ) * I) *
            (∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t + u : ℝ) : ℂ) * I)) -
          (N : ℂ) ^ (-((u : ℂ) * I)) *
            (∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t - u : ℝ) : ℂ) * I))) /
          (u : ℂ) := by
  have h2I : (2 * I) * (1 / (2 * I)) = (1 : ℂ) := by
    rw [mul_one_div, div_self (by simp)]
  have hint : ∀ m : ℕ, IntervalIntegrable (fun u : ℝ => (2 * I) *
      (((Real.sin (u * Real.log (N / (m : ℝ))) / u : ℝ) : ℂ) *
        (((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)))) volume U1 U2 := by
    intro m
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hU]
    refine continuousOn_const.mul
      ((Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const)
    exact ContinuousOn.div (by fun_prop) continuousOn_id
      (fun u hu => (lt_of_lt_of_le hU1 hu.1).ne')
  have hR : ∀ u : ℝ,
      ((N : ℂ) ^ ((u : ℂ) * I) *
            (∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t + u : ℝ) : ℂ) * I)) -
          (N : ℂ) ^ (-((u : ℂ) * I)) *
            (∑ m ∈ S, ((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + ((t - u : ℝ) : ℂ) * I))) /
          (u : ℂ) =
        ∑ m ∈ S, (2 * I) * (((Real.sin (u * Real.log (N / (m : ℝ))) / u : ℝ) : ℂ) *
          (((c m : ℂ) * χ m) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))) := by
    intro u
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hX : ∀ X v : ℂ, X / v = 2 * I * ((1 / (2 * I) * X) / v) := by
      intro X v; rw [mul_div_assoc, ← mul_assoc, h2I, one_mul]
    rw [Complex.ofReal_div, div_mul_eq_mul_div, term_identity hN (hS m hm) t u]
    exact hX _ _
  rw [intervalIntegral.integral_congr (fun u _ => hR u),
    intervalIntegral.integral_finsetSum (fun m _ => hint m), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hS m hm).ne'
  have hA : (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hm0 h.1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, cutWeight_diff_eq_integral hU1 hU]
  generalize (∫ u in U1..U2, Real.sin (u * Real.log (N / (m : ℝ))) / u) = J
  push_cast
  generalize (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = A at hA ⊢
  have hI0 : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp

end LeanLab.BHP1997.Fable1129M1ShiftIdentity
