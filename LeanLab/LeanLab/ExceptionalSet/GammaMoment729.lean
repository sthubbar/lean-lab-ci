import LeanLab.ExceptionalSet.Supply480

/-!
Gamma moment geometry for the complete Farey arcs in P0029 pages 10 to 12.
Adapted from Supply480.gamma_mellin_kernel_L1_geometry and its positive moment bound.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Supply729

open Real MeasureTheory Complex
open LeanLab.ExceptionalSet.BG2026.Supply480

/-- A positive height moment of the Gamma kernel in geometric half plane parameters.
Source: P0029 pages 10 to 12, auxiliary off center estimate for displays 3.5 to 3.7. -/
theorem gamma_mellin_moment_geometry729 (σ η : ℝ) (hσ : 1 / 2 ≤ σ)
    (hη : 0 ≤ η) (hση : σ + η ≤ 3 / 2) (z : ℂ) (hz : 0 < z.re) :
    (∫ t : ℝ, (|t| + 3) ^ η *
      ‖Complex.Gamma ((σ : ℂ) + I * t) * z ^ (-((σ : ℂ) + I * t))‖) ≤
      (2 * (Real.exp (5 / 2) * Real.sqrt (2 * Real.pi)) *
        (Real.Gamma (σ + 1 / 2 + η) + 6)) *
          ‖z‖ ^ (1 / 2 + η) / z.re ^ (σ + 1 / 2 + η) := by
  have hσ' : σ ≤ 3 / 2 := by linarith
  let δ : ℝ := Real.pi / 2 - |Complex.arg z|
  let a : ℝ := σ - 1 / 2 + η
  let x : ℝ := σ + 1 / 2 + η
  let B : ℝ := (1 / δ) ^ x
  let K : ℝ := Real.exp (5 / 2) * Real.sqrt (2 * Real.pi)
  have hδ : 0 < δ := (gamma_mellin_kernel_bound σ hσ hσ' z hz).1
  have hδ2 : δ ≤ 2 := by dsimp [δ]; linarith [Real.pi_lt_four, abs_nonneg (Complex.arg z)]
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  have hδa : δ ^ a ≤ 2 := by
    by_cases hδ1 : δ ≤ 1
    · exact (Real.rpow_le_one hδ.le hδ1 ha).trans (by norm_num)
    · exact (Real.rpow_le_self_of_one_le (le_of_not_ge hδ1) ha').trans hδ2
  have h3a : (3 : ℝ) ^ a ≤ 3 := Real.rpow_le_self_of_one_le (by norm_num) ha'
  have hm : (3 : ℝ) ^ a * δ ^ a ≤ 6 := by
    calc
      _ ≤ 3 * 2 := mul_le_mul h3a hδa (Real.rpow_nonneg hδ.le _) (by norm_num)
      _ = _ := by norm_num
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hid : (3 : ℝ) ^ a / δ = 3 ^ a * δ ^ a * B := by
    dsimp only [B]
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow, mul_assoc, ← Real.rpow_add hδ]
    rw [show a + -x = -1 by dsimp [a, x]; ring, Real.rpow_neg_one]
    ring
  have hs : B * Real.Gamma x + 3 ^ a / δ ≤ (Real.Gamma x + 6) * B := by
    have hh : 3 ^ a / δ ≤ 6 * B := by rw [hid]; exact mul_le_mul_of_nonneg_right hm hB
    nlinarith
  have hz0 : z ≠ 0 := by intro h; simpa [h] using hz
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hgap : z.re / ‖z‖ ≤ δ := right_half_plane_arg_gap z hz
  have hratio : 1 / δ ≤ ‖z‖ / z.re := by
    apply (div_le_div_iff₀ hδ hz).mpr
    have hh := (div_le_iff₀ hn).mp hgap
    nlinarith
  have hBp : B ≤ (‖z‖ / z.re) ^ x :=
    Real.rpow_le_rpow (by positivity) hratio (by dsimp [x]; linarith)
  have hprod : ‖z‖ ^ (-σ) * (‖z‖ / z.re) ^ x = ‖z‖ ^ (1 / 2 + η) / z.re ^ x := by
    rw [Real.div_rpow hn.le hz.le, ← mul_div_assoc, ← Real.rpow_add hn]
    congr 1
    congr 1
    dsimp [x]
    ring
  have hΓ : 0 ≤ Real.Gamma x := Real.Gamma_nonneg_of_nonneg (by dsimp [x]; linarith)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  calc
    _ ≤ 2 * K * ‖z‖ ^ (-σ) * (B * Real.Gamma x + 3 ^ a / δ) := by
      simpa only [K, B, a, x, δ] using (gamma_mellin_kernel_moment σ η hσ hη hση z hz).2
    _ ≤ 2 * K * ‖z‖ ^ (-σ) * ((Real.Gamma x + 6) * B) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (2 * K * (Real.Gamma x + 6)) * (‖z‖ ^ (-σ) * B) := by ring
    _ ≤ (2 * K * (Real.Gamma x + 6)) * (‖z‖ ^ (-σ) * (‖z‖ / z.re) ^ x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBp (by positivity)) (by positivity)
    _ = _ := by rw [hprod]; dsimp [K, x]; ring


#print axioms gamma_mellin_moment_geometry729

end LeanLab.ExceptionalSet.BG2026.Supply729
