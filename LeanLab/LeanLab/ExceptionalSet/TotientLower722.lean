import LeanLab.ExceptionalSet.Feed1122DivisorEnvelopeTools

/-!
The elementary Euler function input to the off window model estimate.
The target is the bound quoted as Hardy and Wright Theorem 327 in
SPLIT_s6_leaf_ofw_model_negative. The stronger integer reciprocal exponent
bound already exists in Feed1122DivisorEnvelopeTools. Choose a smaller
reciprocal exponent and apply monotonicity of real powers.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task722

/-- The Euler function lower bound for every positive real exponent.
This supplies the elementary input of the off window model estimate. -/
theorem totient_lower (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ C * (q.totient : ℝ) * (q : ℝ) ^ η := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  obtain ⟨C, hC, hbound⟩ :=
    Feed1122DivisorEnvelope.div_totient_le_rpow (n + 1) (by omega)
  refine ⟨C, hC.le, fun q hq => ?_⟩
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hexp : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ η := by
    simpa only [Nat.cast_add, Nat.cast_one, one_div] using hn.le
  have hpow : (q : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) ≤ (q : ℝ) ^ η :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) hexp
  have hdiv : (q : ℝ) / q.totient ≤ C * (q : ℝ) ^ η :=
    (hbound q hq).trans (mul_le_mul_of_nonneg_left hpow hC.le)
  have := (div_le_iff₀ hφ).mp hdiv
  nlinarith

end LeanLab.ExceptionalSet.Task722

#print axioms LeanLab.ExceptionalSet.Task722.totient_lower
