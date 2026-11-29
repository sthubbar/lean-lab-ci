import LeanLab.ExceptionalSet.Feed1122DivisorEnvelopeTools

/-!
The elementary totient bound used with the divisor envelopes in P0082 page 360.
The same bound supplies the totient input in the off window arc model.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet

/-- P0082 page 360, the first inequality in the proof of Lemma 5.
The elementary power bound for the totient ratio gives the exact totient input for the
off window model for every positive real exponent. -/
theorem totient_lower_power (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C * (q.totient : ℝ) * (q : ℝ) ^ η := by
  let k := Nat.ceil (1 / η)
  have hk : 1 ≤ k := Nat.one_le_ceil_iff.mpr (by positivity)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkceil : 1 / η ≤ (k : ℝ) := Nat.le_ceil _
  have hpower : ((k : ℝ)⁻¹) ≤ η := by
    rw [← one_div, div_le_iff₀ hkpos, mul_comm η]
    simpa [mul_comm] using (div_le_iff₀ hη).mp hkceil
  obtain ⟨C, hC, hratio⟩ := Feed1122DivisorEnvelope.div_totient_le_rpow k hk
  refine ⟨C, hC.le, fun q hq => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have h := (hratio q hq).trans <|
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hpower) hC.le
  have h' := (div_le_iff₀ hphi).mp h
  simpa only [mul_assoc, mul_comm ((q : ℝ) ^ η)] using h'

end LeanLab.ExceptionalSet
