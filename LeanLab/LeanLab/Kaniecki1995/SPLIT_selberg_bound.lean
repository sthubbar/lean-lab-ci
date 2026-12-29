/-
Split of Kaniecki1995.Decomp95.selberg_bound into four steps: the pole term
estimate, the trivial-zero series estimate, the zero-sum identity with a
bounded complex coefficient, and nonnegativity of the zero mass. The assembly
proves the exact target statement with no remaining sorry.
-/
import LeanLab.Kaniecki1995.Decomp95

namespace LeanLab.Kaniecki1995.Decomp95

open Real Complex Finset
open scoped ArithmeticFunction.vonMangoldt

/-- LEAF: bounds the pole term of the Selberg explicit formula by the two
exponential terms divided by `t ^ 2`. -/
theorem leaf_selberg_pole_bound (x a c t : ℝ)
    (hx : 1 < x) (ha : 1 < a) (hc : 0 < c) (ht : 14 ≤ t)
    (hσ : sigma x c ≤ 3 / 4) :
    ‖((x : ℂ) ^ ((a : ℂ) * (1 - ((sigma x c : ℂ) + (t : ℂ) * I))) -
      (x : ℂ) ^ (1 - ((sigma x c : ℂ) + (t : ℂ) * I))) /
        (1 - ((sigma x c : ℂ) + (t : ℂ) * I)) ^ 2‖ ≤
      1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) + Real.exp (-c) * x ^ (1 / 2 : ℝ)) := by
  sorry

/-- LEAF: bounds the series over the trivial zeros by the two reciprocal
power terms appearing in the elementary remainder. -/
theorem leaf_selberg_trivial_sum_bound (x a c t : ℝ)
    (hx : 1 < x) (ha : 1 < a) (hc : 0 < c) (ht : 14 ≤ t)
    (hσ : sigma x c ≤ 3 / 4) :
    ‖(∑' q : ℕ,
      (((x : ℂ) ^ (-(2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I))) -
        (x : ℂ) ^ (-((a : ℂ) * (2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I))))) /
       (2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I)) ^ 2))‖ ≤
      1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
        1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1))) := by
  sorry

/-- LEAF: rewrites the Selberg explicit formula as the finite polynomial plus
the explicit pole and trivial-zero terms and a zero sum absorbed into the zero
mass with a complex coefficient of norm at most one. -/
theorem leaf_selberg_zero_sum_identity (hRH : RiemannHypothesis) (x a c t : ℝ)
    (hx : 1 < x) (ha : 1 < a) (hc : 0 < c) (ht : 14 ≤ t)
    (hσ : sigma x c ≤ 3 / 4) :
    ∃ v : ℂ, ‖v‖ ≤ 1 ∧
      logDerivZeta ((sigma x c : ℂ) + (t : ℂ) * I) + polynomial x a c t =
        ((1 / ((a - 1) * Real.log x) : ℝ) : ℂ) *
          ((((x : ℂ) ^ ((a : ℂ) * (1 - ((sigma x c : ℂ) + (t : ℂ) * I))) -
              (x : ℂ) ^ (1 - ((sigma x c : ℂ) + (t : ℂ) * I))) /
              (1 - ((sigma x c : ℂ) + (t : ℂ) * I)) ^ 2) +
            (∑' q : ℕ,
              (((x : ℂ) ^ (-(2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I))) -
                (x : ℂ) ^ (-((a : ℂ) * (2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I))))) /
               (2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I)) ^ 2)) +
            v * ((Real.exp (-c) + Real.exp (-(a * c)) : ℝ) : ℂ) *
              (zeroMass x c t : ℂ)) := by
  sorry

/-- LEAF: the Hadamard real-part identity together with RH makes the zero
mass nonnegative. -/
theorem leaf_zeroMass_nonneg (hRH : RiemannHypothesis) (x a c t : ℝ)
    (hx : 1 < x) (ha : 1 < a) (hc : 0 < c) (ht : 14 ≤ t)
    (hσ : sigma x c ≤ 3 / 4) :
    0 ≤ zeroMass x c t := by
  sorry

/-- The split theorem: the exact target statement assembled from the four
leaves with no remaining sorry. -/
theorem selberg_bound_split (hRH : RiemannHypothesis) (x a c t : ℝ)
    (hx : 1 < x) (ha : 1 < a) (hc : 0 < c) (ht : 14 ≤ t)
    (hσ : sigma x c ≤ 3 / 4) :
    ‖logDerivZeta ((sigma x c : ℂ) + t * I)‖ ≤
      ‖polynomial x a c t‖ + remainder x a c t +
        (Real.exp (-c) + Real.exp (-(a * c))) /
          ((a - 1) * Real.log x) * zeroMass x c t := by
  obtain ⟨v, hvnorm, hident⟩ :=
    leaf_selberg_zero_sum_identity hRH x a c t hx ha hc ht hσ
  have hpole := leaf_selberg_pole_bound x a c t hx ha hc ht hσ
  have htriv := leaf_selberg_trivial_sum_bound x a c t hx ha hc ht hσ
  have hzm := leaf_zeroMass_nonneg hRH x a c t hx ha hc ht hσ
  let s : ℂ := (sigma x c : ℂ) + (t : ℂ) * I
  let coef : ℝ := 1 / ((a - 1) * Real.log x)
  let pole : ℂ := ((x : ℂ) ^ ((a : ℂ) * (1 - s)) - (x : ℂ) ^ (1 - s)) / (1 - s) ^ 2
  let triv : ℂ := ∑' q : ℕ,
    (((x : ℂ) ^ (-(2 * ((q : ℂ) + 1) + s)) -
      (x : ℂ) ^ (-((a : ℂ) * (2 * ((q : ℂ) + 1) + s)))) /
     (2 * ((q : ℂ) + 1) + s) ^ 2)
  let E : ℝ := Real.exp (-c) + Real.exp (-(a * c))
  have hident' : logDerivZeta s + polynomial x a c t =
      (coef : ℂ) * (pole + triv + v * (E : ℂ) * (zeroMass x c t : ℂ)) := by
    simpa [s, coef, pole, triv, E] using hident
  have hpole' : ‖pole‖ ≤
      1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) + Real.exp (-c) * x ^ (1 / 2 : ℝ)) := by
    simpa [s, pole] using hpole
  have htriv' : ‖triv‖ ≤
      1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
        1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1))) := by
    simpa [s, triv] using htriv
  have hcoef_nonneg : 0 ≤ coef := by
    unfold coef
    have hlog : 0 < Real.log x := Real.log_pos hx
    positivity
  have hE_nonneg : 0 ≤ E := by
    unfold E
    positivity
  have hnorm_pole : ‖pole + triv‖ ≤
      1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) + Real.exp (-c) * x ^ (1 / 2 : ℝ)) +
      1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
        1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1))) := by
    calc
      ‖pole + triv‖ ≤ ‖pole‖ + ‖triv‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hpole' htriv'
  have hnorm_v : ‖v * (E : ℂ) * (zeroMass x c t : ℂ)‖ ≤ E * zeroMass x c t := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hE_nonneg, Real.norm_eq_abs, abs_of_nonneg hzm]
    have hm := mul_le_mul_of_nonneg_right hvnorm hE_nonneg
    have hm' := mul_le_mul_of_nonneg_right hm hzm
    simpa using hm'
  have hinner : ‖pole + triv + v * (E : ℂ) * (zeroMass x c t : ℂ)‖ ≤
      ‖pole + triv‖ + E * zeroMass x c t := by
    calc
      ‖pole + triv + v * (E : ℂ) * (zeroMass x c t : ℂ)‖
          ≤ ‖pole + triv‖ + ‖v * (E : ℂ) * (zeroMass x c t : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖pole + triv‖ + E * zeroMass x c t := add_le_add_right hnorm_v _
  have hzp : ‖logDerivZeta s + polynomial x a c t‖ ≤
      remainder x a c t + E / ((a - 1) * Real.log x) * zeroMass x c t := by
    have hrem : coef * (1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) +
        Real.exp (-c) * x ^ (1 / 2 : ℝ)) +
        1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
          1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1)))) = remainder x a c t := by
      unfold coef remainder
      field_simp
      ring
    have hcoefE : coef * E = E / ((a - 1) * Real.log x) := by
      unfold coef
      field_simp
    calc
      ‖logDerivZeta s + polynomial x a c t‖
          = ‖(coef : ℂ) * (pole + triv + v * (E : ℂ) * (zeroMass x c t : ℂ))‖ := by
            rw [hident']
      _ = coef * ‖pole + triv + v * (E : ℂ) * (zeroMass x c t : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef_nonneg]
      _ ≤ coef * (‖pole + triv‖ + E * zeroMass x c t) :=
            mul_le_mul_of_nonneg_left hinner hcoef_nonneg
      _ ≤ coef * ((1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) +
            Real.exp (-c) * x ^ (1 / 2 : ℝ)) +
            1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
              1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1)))) +
            E * zeroMass x c t) := by
            apply mul_le_mul_of_nonneg_left _ hcoef_nonneg
            linarith
      _ = remainder x a c t + E / ((a - 1) * Real.log x) * zeroMass x c t := by
            calc coef * ((1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) +
                  Real.exp (-c) * x ^ (1 / 2 : ℝ)) +
                  1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
                    1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1)))) +
                  E * zeroMass x c t)
                = coef * (1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) +
                    Real.exp (-c) * x ^ (1 / 2 : ℝ)) +
                    1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
                      1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1)))) +
                    coef * (E * zeroMass x c t) := by ring
              _ = remainder x a c t + E / ((a - 1) * Real.log x) * zeroMass x c t := by
                    rw [hrem, ← mul_assoc, hcoefE]
  have hmain : ‖logDerivZeta s‖ ≤ ‖polynomial x a c t‖ + remainder x a c t +
      E / ((a - 1) * Real.log x) * zeroMass x c t := by
    calc
      ‖logDerivZeta s‖ = ‖(logDerivZeta s + polynomial x a c t) - polynomial x a c t‖ := by
        congr 1
        ring
      _ ≤ ‖logDerivZeta s + polynomial x a c t‖ + ‖polynomial x a c t‖ := norm_sub_le _ _
      _ ≤ (remainder x a c t + E / ((a - 1) * Real.log x) * zeroMass x c t) +
            ‖polynomial x a c t‖ := by linarith [hzp]
      _ = ‖polynomial x a c t‖ + remainder x a c t +
            E / ((a - 1) * Real.log x) * zeroMass x c t := by ring
  simpa [s, E] using hmain

end LeanLab.Kaniecki1995.Decomp95
