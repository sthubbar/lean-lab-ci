import LeanLab.ExceptionalSet.Feed1122DivisorEnvelopeTools

/-!
A general exponent version of the proved divisor envelope weight bound.
Derived arithmetic for the model weight used with P0029 page 13 display 3.8.
That display is the mean square estimate.
AI wrote the Lean code. Binary Goldbach is open.
-/
namespace LeanLab.ExceptionalSet

/-- Derived totient weight supplier for the model envelope following P0029 page 13 display 3.8.
For each positive exponent, the reciprocal totient ratio has this power bound.
Use an integer with reciprocal below that exponent. -/
theorem totient_weight728 (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C * (q.totient : ℝ) * (q : ℝ) ^ η := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
  obtain ⟨C, hC, H⟩ :=
    LeanLab.ExceptionalSet.Feed1122DivisorEnvelope.div_totient_le_rpow (k + 1) (by omega)
  refine ⟨C, hC.le, fun q hq => ?_⟩
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hkη : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ η := by
    simpa only [Nat.cast_add, Nat.cast_one, one_div] using hk.le
  have hp := Real.rpow_le_rpow_of_exponent_le hqR hkη
  have hb := (div_le_iff₀ hφ).mp (H q hq)
  calc (q : ℝ) ≤ (C * (q : ℝ) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) * q.totient := hb
    _ ≤ (C * (q : ℝ) ^ η) * q.totient :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) hφ.le
    _ = C * (q.totient : ℝ) * (q : ℝ) ^ η := by ring


end LeanLab.ExceptionalSet
