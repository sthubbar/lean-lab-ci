import LeanLab.ExceptionalSet.SquareWaveWeights722
import LeanLab.ExceptionalSet.SPLIT_leaf_parity_trapezoid_fourier

/-!
P0082 page 370 display 40. The finite square wave approximation follows
from the proved Fourier series and the unchanged coefficient weight sums.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task722

open LeanLab.ExceptionalSet.U1539

/-- The finite square wave approximation of P0082 page 370 display 40. -/
theorem finite_square_wave :
    ∃ A : ℝ, 0 < A ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 → ∀ H : ℕ, 1 ≤ H →
      ∃ c : ℤ → ℂ, (∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖c h‖) ≤ A * (1 + Real.log (1 / Δ)) ∧
        ∀ x : ℝ, Δ ≤ Int.fract x → Int.fract x ≤ 1 - Δ →
          ‖(-1 : ℂ) ^ ⌊x⌋ - ∑ h ∈ Finset.Icc (-(H : ℤ)) H, c h * eC ((h : ℝ) / 2 * x)‖
            ≤ A / (Δ * H) := by
  obtain ⟨C1, hC1, hser⟩ := square_wave_series
  obtain ⟨C2, hC2, hsum⟩ := leaf_square_wave_weight_sums
  refine ⟨C1 * C2, mul_pos hC1 hC2, fun Δ hΔ hΔ4 H hH => ?_⟩
  obtain ⟨c, hc, hx⟩ := hser Δ hΔ hΔ4
  obtain ⟨hs1, hs2⟩ := hsum Δ hΔ hΔ4 H hH
  refine ⟨c, ?_, fun x hx1 hx2 => ?_⟩
  · calc (∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖c h‖)
        ≤ ∑ h ∈ Finset.Icc (-(H : ℤ)) H, C1 * sqW Δ h := Finset.sum_le_sum (fun h _ => hc h)
      _ = C1 * ∑ h ∈ Finset.Icc (-(H : ℤ)) H, sqW Δ h := by rw [Finset.mul_sum]
      _ ≤ C1 * (C2 * (1 + Real.log (1 / Δ))) := mul_le_mul_of_nonneg_left hs1 hC1.le
      _ = C1 * C2 * (1 + Real.log (1 / Δ)) := by ring
  obtain ⟨T, hTeq, hTs⟩ := hx x
  rw [← hTeq hx1 hx2]
  refine Feed1122ParityCore.norm_sub_partial_le_of_hasSum hTs _ _ (fun S hS => ?_)
  calc (∑ h ∈ S, ‖c h * eC ((h : ℝ) / 2 * x)‖)
      = ∑ h ∈ S, ‖c h‖ := by
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [norm_mul, U1539.norm_eC, mul_one]
    _ ≤ ∑ h ∈ S, C1 * sqW Δ h := Finset.sum_le_sum (fun h _ => hc h)
    _ = C1 * ∑ h ∈ S, sqW Δ h := by rw [Finset.mul_sum]
    _ ≤ C1 * (C2 / (Δ * H)) := mul_le_mul_of_nonneg_left (hs2 S hS) hC1.le
    _ = C1 * C2 / (Δ * H) := by ring

end LeanLab.ExceptionalSet.Task722

#print axioms LeanLab.ExceptionalSet.Task722.finite_square_wave
