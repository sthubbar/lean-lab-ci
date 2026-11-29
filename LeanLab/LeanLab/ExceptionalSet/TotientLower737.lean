import LeanLab.ExceptionalSet.Feed1122DivisorEnvelopeTools

/-! Elementary totient estimate for the squared arc weights.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

/-- The totient denominator in the arc model costs at most any positive power of q. -/
theorem totient_lower (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C * (q.totient : ℝ) * (q : ℝ) ^ η := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
  obtain ⟨C, hC, hqC⟩ := Feed1122DivisorEnvelope.div_totient_le_rpow (k + 1) (by omega)
  refine ⟨C, hC.le, fun q hq => ?_⟩
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hexp : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ η := by simpa [one_div] using hk.le
  have hp := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq : (1 : ℝ) ≤ q) hexp
  have h := (div_le_iff₀ hφ).mp ((hqC q hq).trans (mul_le_mul_of_nonneg_left hp hC.le))
  simpa only [mul_right_comm] using h

end LeanLab.ExceptionalSet.Task737
