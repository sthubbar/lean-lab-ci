import LeanLab.ExceptionalSet.Feed1122DivisorEnvelopeTools

/-!
Hardy and Wright, page 267, Theorem 327, elementary lower bound for the totient.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwModelNegative

/-- The totient lower bound used in the negative arc model estimate.
The existing prime factor proof gives the same estimate after multiplying
by the positive totient. -/
theorem leaf_totient_lower_proved731 (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C * (q.totient : ℝ) * (q : ℝ) ^ η := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / η)
  have hk₀ : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk₁ : 1 ≤ k := by exact_mod_cast hk₀
  have hexponent : (k : ℝ)⁻¹ ≤ η := by
    rw [← one_div, div_le_iff₀ hk₀, mul_comm]
    exact ((div_lt_iff₀ hη).mp hk).le
  obtain ⟨C, hC, hratio⟩ := LeanLab.ExceptionalSet.Feed1122DivisorEnvelope.div_totient_le_rpow k hk₁
  refine ⟨C, hC.le, fun q hq => ?_⟩
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have h := (div_le_iff₀ hφ).mp ((hratio q hq).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq₁ hexponent) hC.le))
  exact h.trans_eq (by ring)

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwModelNegative
