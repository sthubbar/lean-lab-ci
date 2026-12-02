/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.Decomp556a

namespace LeanLab.KumchevLiu2007.Task768

open Task556a

/-- LEAF. Class EASY. P0088 page 4 displays 14 and 15. If H exceeds
twice P squared, the frequency one over twice P misses every major arc. -/
theorem half_reciprocal_minor {H P : ℝ} (hP : 1 ≤ P) (hH : 2 * P ^ 2 < H) :
    1 / (2 * P) ∉ majorArcs H P := by
  rintro ⟨q, hq, hqP, a, _, ha⟩
  have hp : 0 < P := by linarith
  have hh : 0 < H := by nlinarith [sq_nonneg P]
  have hwidth : (H / P)⁻¹ < 1 / (2 * P) := by
    rw [inv_div, div_lt_div_iff₀ hh (by positivity)]
    nlinarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hl : 1 / (2 * P) ≤ q * (1 / (2 * P)) := by
    simpa using mul_le_mul_of_nonneg_right hq1 (by positivity : 0 ≤ 1 / (2 * P))
  have hu : (q : ℝ) * (1 / (2 * P)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hf : 1 / (2 * P) ≤ (1 / 2 : ℝ) := by linarith
  obtain ⟨ha1, ha2⟩ := abs_lt.mp (ha.trans_lt hwidth)
  by_cases h : a ≤ 0
  · have : (a : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · have : (1 : ℝ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
    linarith

end LeanLab.KumchevLiu2007.Task768
#print axioms LeanLab.KumchevLiu2007.Task768.half_reciprocal_minor
