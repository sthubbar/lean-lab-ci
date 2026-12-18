import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Pintz 2018 pages 24 and 25, displays 8.11 and 8.12.
The comparison of the two hybrid density exponents at P at most X to the power 0.41.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- The two density envelopes share a power saving at the LPZ major arc
exponent. The transition deficit is 37/100. The logarithm and the
analytic counting constants are outside this algebraic bound. -/
theorem pintz_far_density_exponents869 {X P R M h : ℝ}
    (hX : 1 ≤ X) (hP : 1 ≤ P) (hXP : P ≤ X ^ ((41 : ℝ) / 100))
    (hR : 1 ≤ R) (hRP : R ≤ P) (hM : 1 ≤ M) (hh : 0 ≤ h) (hh₁ : h ≤ 1 / 2) :
    min ((4 * R ^ ((4 : ℝ) / 5) * P ^ ((6 : ℝ) / 5) * M ^ ((6 : ℝ) / 5)) ^
        (((9 : ℝ) / 4) * h))
      ((4 * R * P * M) ^ (3 * h / (1 + h))) / M * X ^ (-2 * h) ≤
        16 * X ^ (-(31 / 200 : ℝ) * h) := by
  let d : ℝ := (9 / 4) * h
  let u : ℝ := 3 * h / (1 + h)
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd2 : d ≤ 2 := by dsimp [d]; linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity : 0 < 1 + h)).mpr
    linarith
  have hbase : (((4 * R ^ ((4 : ℝ) / 5) * P ^ ((6 : ℝ) / 5) * M ^ ((6 : ℝ) / 5)) ^
      d) ≤ 16 * P ^ (2 * d) * M) ∨
      ((4 * R * P * M) ^ u ≤ 16 * P ^ (2 * d) * M) := by
    by_cases hsmall : h ≤ 37 / 100
    · left
      have hRd : R ^ ((4 : ℝ) / 5) ≤ P ^ ((4 : ℝ) / 5) :=
        Real.rpow_le_rpow (by positivity) hRP (by norm_num)
      have hmul : R ^ ((4 : ℝ) / 5) * P ^ ((6 : ℝ) / 5) ≤ P ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = (4 / 5 : ℝ) + 6 / 5 by norm_num, Real.rpow_add hP0]
        exact mul_le_mul_of_nonneg_right hRd (by positivity)
      have hMexp : (6 / 5 : ℝ) * d ≤ 1 := by dsimp [d]; linarith
      calc
        _ ≤ ((4 * P ^ (2 : ℝ)) * M ^ ((6 : ℝ) / 5)) ^ d := by
          apply Real.rpow_le_rpow (by positivity) _ hd
          rw [mul_assoc 4]
          gcongr
        _ = (4 : ℝ) ^ d * P ^ (2 * d) * M ^ ((6 / 5 : ℝ) * d) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_mul hP0.le, ← Real.rpow_mul hM0.le]
        _ ≤ 16 * P ^ (2 * d) * M := by
          have h4 : (4 : ℝ) ^ d ≤ 16 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2).trans_eq (by norm_num)
          have hM' : M ^ ((6 / 5 : ℝ) * d) ≤ M :=
            (Real.rpow_le_rpow_of_exponent_le hM hMexp).trans_eq (Real.rpow_one _)
          gcongr
    · right
      have hud : u ≤ d := by
        dsimp [u, d]
        apply (div_le_iff₀ (by positivity : 0 < 1 + h)).mpr
        have hratio : 3 ≤ (9 / 4 : ℝ) * (1 + h) := by linarith
        nlinarith only [mul_le_mul_of_nonneg_right hratio hh]
      calc
        _ ≤ ((4 * P ^ (2 : ℝ)) * M) ^ u := by
          apply Real.rpow_le_rpow (by positivity) _ hu
          rw [show P ^ (2 : ℝ) = P * P by rw [Real.rpow_two, pow_two]]
          have hprod : 4 * R * P ≤ 4 * (P * P) := by
            calc
              _ = 4 * (R * P) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hRP hP0.le) (by norm_num)
          exact mul_le_mul_of_nonneg_right hprod hM0.le
        _ = (4 : ℝ) ^ u * P ^ (2 * u) * M ^ u := by
          rw [Real.mul_rpow (by positivity) hM0.le,
            Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hP0.le]
        _ ≤ 16 * P ^ (2 * d) * M := by
          have h4 : (4 : ℝ) ^ u ≤ 16 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hu1.trans (by norm_num : (1 : ℝ) ≤ 2))).trans_eq
              (by norm_num)
          have hP' := Real.rpow_le_rpow_of_exponent_le hP
            (mul_le_mul_of_nonneg_left hud (by norm_num : (0 : ℝ) ≤ 2))
          have hM' : M ^ u ≤ M :=
            (Real.rpow_le_rpow_of_exponent_le hM hu1).trans_eq (Real.rpow_one _)
          gcongr
  have hmin :
      min ((4 * R ^ ((4 : ℝ) / 5) * P ^ ((6 : ℝ) / 5) * M ^ ((6 : ℝ) / 5)) ^ d)
        ((4 * R * P * M) ^ u) ≤ 16 * P ^ (2 * d) * M :=
    hbase.elim (fun h => (min_le_left _ _).trans h) (fun h => (min_le_right _ _).trans h)
  change _ / M * X ^ (-2 * h) ≤ _
  calc
    _ ≤ (16 * P ^ (2 * d) * M) / M * X ^ (-2 * h) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmin hM0.le) (by positivity)
    _ = 16 * (P ^ (2 * d) * X ^ (-2 * h)) := by
      rw [mul_div_cancel_right₀ _ hM0.ne']
      ring
    _ ≤ 16 * ((X ^ ((41 : ℝ) / 100)) ^ (2 * d) * X ^ (-2 * h)) := by
      have he := Real.rpow_le_rpow hP0.le hXP (show 0 ≤ 2 * d by positivity)
      gcongr
    _ = _ := by
      rw [← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
      congr 2
      dsimp [d]
      ring

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.pintz_far_density_exponents869
