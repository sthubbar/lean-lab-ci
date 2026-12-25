/-
PBHP refutation U06. The leaf `leaf_section4Block_positive_large_cauchy_schwarz` has no
integrability hypothesis, and it is false as stated. The function max t 0 to the power minus
one half is integrable on the unit interval with integral 2, while its square is the inverse,
which is not interval integrable, so the right hand integral is 0 in Mathlib and 4 is at most 0
fails. A corrected version with both integrability hypotheses is also proved. AI wrote the Lean
code. Binary Goldbach is open.
-/
import Mathlib

open MeasureTheory intervalIntegral

namespace LeanLab.BHP1997.PBHP

theorem pbhp_U06_cauchy_schwarz_false :
    ¬ (∀ (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hf : ∀ t, 0 ≤ f t),
      (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2) := by
  intro H
  let f : ℝ → ℝ := fun t => (max t 0) ^ (-1 / 2 : ℝ)
  have hf : ∀ t, 0 ≤ f t := fun t => Real.rpow_nonneg (le_max_right _ _) _
  have hI : ∫ t in (0 : ℝ)..1, f t = 2 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, t ^ (-1 / 2 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        simp only [f, max_eq_left ht.1]
      _ = 2 := by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
        norm_num [Real.zero_rpow]
  have hI2 : ∫ t in (0 : ℝ)..1, f t ^ 2 = 0 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, t⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp [f]
        rw [max_eq_left ht.1, ← Real.rpow_natCast, ← Real.rpow_mul ht.1]
        norm_num [Real.rpow_neg_one]
      _ = 0 := intervalIntegral.integral_undef (by
        rw [intervalIntegrable_inv_iff]
        norm_num)
  have hbad := H f 0 1 (by norm_num) hf
  rw [hI, hI2] at hbad
  norm_num at hbad

theorem pbhp_U06_cauchy_schwarz_corrected (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf1 : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume a b) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  rcases hab.eq_or_lt with h | h
  · subst h
    simp
  have hd : 0 < b - a := by linarith
  have key : ∀ c : ℝ, 0 ≤ (∫ t in a..b, f t ^ 2) - 2 * c * (∫ t in a..b, f t) +
      c ^ 2 * (b - a) := by
    intro c
    have h0 : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
    have h1 : (∫ t in a..b, (f t - c) ^ 2) =
        (∫ t in a..b, f t ^ 2) - 2 * c * (∫ t in a..b, f t) + c ^ 2 * (b - a) := by
      have : (fun t => (f t - c) ^ 2) = fun t => (f t ^ 2 - (2 * c) * f t) + c ^ 2 := by
        funext t; ring
      rw [this, intervalIntegral.integral_add (hf2.sub (hf1.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub hf2 (hf1.const_mul _), intervalIntegral.integral_const_mul]
      simp
      ring
    linarith
  have hc := key ((∫ t in a..b, f t) / (b - a))
  have : (∫ t in a..b, f t) ^ 2 / (b - a) ≤ ∫ t in a..b, f t ^ 2 := by
    have e : (∫ t in a..b, f t ^ 2) - 2 * ((∫ t in a..b, f t) / (b - a)) * (∫ t in a..b, f t) +
        ((∫ t in a..b, f t) / (b - a)) ^ 2 * (b - a)
        = (∫ t in a..b, f t ^ 2) - (∫ t in a..b, f t) ^ 2 / (b - a) := by
      field_simp
      ring
    linarith
  rwa [div_le_iff₀ hd, mul_comm] at this
