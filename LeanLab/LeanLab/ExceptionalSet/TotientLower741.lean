/-
Euler's totient bound for the arc model of Pintz 2026.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.Feed1122DivisorEnvelopeTools

namespace LeanLab.ExceptionalSet.TotientLower741

/-- The totient bound used to sum the weights of the negative Fourier modes. -/
theorem totient_lower (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C * (q.totient : ℝ) * (q : ℝ) ^ η := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  obtain ⟨C, hC, hb⟩ := Feed1122DivisorEnvelope.div_totient_le_rpow (n + 1) (by omega)
  refine ⟨C, hC.le, fun q hq => ?_⟩
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have he : (((n + 1 : ℕ) : ℝ))⁻¹ ≤ η := by simpa [one_div] using hn.le
  have hp := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq : (1 : ℝ) ≤ q) he
  have hh := (div_le_iff₀ hφ).mp ((hb q hq).trans (mul_le_mul_of_nonneg_left hp hC.le))
  simpa [mul_right_comm] using hh

#print axioms totient_lower

end LeanLab.ExceptionalSet.TotientLower741
