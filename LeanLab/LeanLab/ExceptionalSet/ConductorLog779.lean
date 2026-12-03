import LeanLab.Tchudakov1938.Decomp362f

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-- P0082, page 363, after display 20. A selected real zero forces a
logarithmic lower bound on its conductor. The Siegel bound permits any fixed power. AI wrote the Lean code. Goldbach is open. -/
theorem real_zero_conductor_log_bound (a s t : ℝ) (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℝ), 1 < P →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ β : ℝ, 1 - a / Real.log P ≤ β → β ≤ 1 → χ.LFunction β = 0 →
      (r : ℝ) ^ (-s) ≤ C * (Real.log P) ^ (-t) := by
  obtain ⟨b, hb, hzero⟩ := LeanLab.Tchudakov1938.Decomp362f.nonprincipal_zero_gap
    (s / t) (div_pos hs ht)
  refine ⟨(a / b) ^ t, Real.rpow_pos_of_pos (div_pos ha hb) _, ?_⟩
  intro P hP r _ χ hχ hsq β hleft hright hz
  have hL := Real.log_pos hP
  have hr : (0 : ℝ) ≤ r := by positivity
  have hgap := hzero r χ hχ hsq β hright hz
  have hscaled : b * (r : ℝ) ^ (-(s / t)) ≤ a / Real.log P := by linarith
  have hdiv : (r : ℝ) ^ (-(s / t)) ≤ (a / b) / Real.log P := by
    apply (le_div_iff₀ hL).2
    apply (le_div_iff₀ hb).2
    calc
      _ = (b * (r : ℝ) ^ (-(s / t))) * Real.log P := by ring
      _ ≤ a := (le_div_iff₀ hL).1 hscaled
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hr _) hdiv ht.le
  rw [← Real.rpow_mul hr, show -(s / t) * t = -s by field_simp,
    Real.div_rpow (div_nonneg ha.le hb.le) hL.le, div_eq_mul_inv,
    ← Real.rpow_neg hL.le] at hpow
  exact hpow

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
