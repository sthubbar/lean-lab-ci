import LeanLab.ExceptionalSet.DivisorEnvelope731

/-!
P0015 page 363 displays 6.13 and 6.14. P0082 page 359 displays 14 and 15.
Sources https://doi.org/10.4064/aa-27-1-353-370 and https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

open Filter
open Decomp527a (divisorError)

/-- The ordinary power bound of P0015 page 363 is too large to absorb
into the P0082 coprime divisor envelope at a fixed conductor and frequency.
This compares the displayed upper bounds. -/
theorem ordinary_truncation_exceeds_divisor_error731 (θ δ C : ℝ) (hθ : 0 < θ)
    (hδ : 0 < δ) (hC : 0 ≤ C) (r : ℕ) (m : ℤ) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hg : Int.gcd m r = 1) :
    ∀ᶠ X : ℝ in atTop,
      C * X * divisorError r (X ^ θ) m < X ^ (1 + δ) / X ^ θ := by
  let ε := δ / (2 * θ)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have heq : θ * ε = δ / 2 := by dsimp [ε]; field_simp
  obtain ⟨A, hA, hD⟩ := Decomp559b.leaf_divisorError_tau_bound_proved731 ε hε
  let B := C * A * (m.toNat.divisors.card : ℝ)
  have hP := tendsto_rpow_atTop hθ
  have hs := tendsto_rpow_atTop (show 0 < δ / 2 by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hP.eventually_ge_atTop 2,
    hP.eventually_ge_atTop (r : ℝ), hs.eventually_gt_atTop B] with X hX hP₂ hPr hB
  have hXe : 0 < X ^ (1 + δ / 2 - θ : ℝ) := Real.rpow_pos_of_pos hX _
  calc
    _ ≤ C * X * (A * (m.toNat.divisors.card : ℝ) * (X ^ θ) ^ (ε - 1)) :=
      mul_le_mul_of_nonneg_left (hD r _ m hP₂ hr hPr hm hg) (mul_nonneg hC hX.le)
    _ = B * X ^ (1 + δ / 2 - θ : ℝ) := by
      have hE : 1 + θ * (ε - 1) = 1 + δ / 2 - θ := by linarith only [heq]
      rw [← Real.rpow_mul hX.le, ← hE, Real.rpow_add hX, Real.rpow_one]
      dsimp [B]
      ring
    _ < X ^ (δ / 2 : ℝ) * X ^ (1 + δ / 2 - θ : ℝ) :=
      mul_lt_mul_of_pos_right hB hXe
    _ = X ^ (1 + δ) / X ^ θ := by
      rw [← Real.rpow_add hX, ← Real.rpow_sub hX]
      congr 1
      ring

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
