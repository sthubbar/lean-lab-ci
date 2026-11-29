import LeanLab.ExceptionalSet.Totient465

namespace LeanLab.ExceptionalSet

/-- The power form of the totient bound used in Brüdern and Perelli 1998 page 360,
proof of Lemma 5. This supplies the exact totient lower bound required by the
negative frequency energy estimate. AI wrote the Lean code. Goldbach is open. -/
theorem totient_power_bound732 (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C * (q.totient : ℝ) * (q : ℝ) ^ η := by
  obtain ⟨K, hK, htot⟩ := Supply465.totient_ratio_log
  refine ⟨K * (1 + η⁻¹), by positivity, ?_⟩
  intro q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 1 ≤ (q : ℝ) ^ η := Real.one_le_rpow hq1 hη.le
  have hlog : Real.log q ≤ (q : ℝ) ^ η / η := Real.log_natCast_le_rpow_div _ hη
  have hs : 1 + Real.log q ≤ (1 + η⁻¹) * (q : ℝ) ^ η := by
    calc 1 + Real.log q ≤ (q : ℝ) ^ η + (q : ℝ) ^ η / η := add_le_add hp hlog
      _ = (1 + η⁻¹) * (q : ℝ) ^ η := by rw [div_eq_mul_inv]; ring
  have hbound := (htot q hq).trans (mul_le_mul_of_nonneg_left hs hK.le)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  calc (q : ℝ) ≤ (K * ((1 + η⁻¹) * (q : ℝ) ^ η)) * (q.totient : ℝ) :=
        (div_le_iff₀ hφ).1 hbound
    _ = _ := by ring

end LeanLab.ExceptionalSet
