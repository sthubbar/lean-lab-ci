import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_huxley_jutila1129

/-!
A decomposition of the rectangle bound with exponent `2 - 2α + ε`.

The main comparison is that the exponent `(2 + ε) * (1 - α)` from the primitive-character
rectangle estimate is at most `2 - 2α + ε` when `4/5 < α ≤ 1`.  Above `1` the rectangle is
empty.  The remaining rectangle estimate is the single open LEAF.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: The exponent from the primitive-character rectangle estimate is no larger than the
requested exponent when `α` lies between zero and one.  This is the exponent comparison in the
argument. -/
theorem leaf_exponent_compare_F9119 :
    ∀ α ε : ℝ, 0 < α → α ≤ 1 → 0 < ε →
      (2 + ε) * (1 - α) ≤ 2 - 2 * α + ε := by
  intro α ε hα hα1 hε
  nlinarith

/-- LEAF: A real power is monotone in its exponent when the base is at least one.  This is the
power comparison in the argument. -/
theorem leaf_rpow_monotone_F9119 :
    ∀ b p q : ℝ, 1 ≤ b → p ≤ q → b ^ p ≤ b ^ q := by
  intro b p q hb hpq
  exact Real.rpow_le_rpow_of_exponent_le hb hpq

/-- LEAF: The rectangle is empty when its real-part threshold is above one.  This handles the
range above one in the argument. -/
theorem leaf_rectangle_empty_above_one_F9119 :
    ∀ α T Q : ℝ, 1 < α →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) → F = ∅ := by
  intro α T Q hα F hF
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨h1, hq, hprimitive, hzero, hlo, hhi, him⟩ := hF z hz
  have hα1 : α ≤ 1 := hlo.trans hhi
  exact (not_lt_of_ge hα1) hα

/-- LEAF: The primitive-character rectangle estimate bounds the sum of zero multiplicities by
`C * (Q^2 T)^((2 + ε)(1 - α))` for `4/5 ≤ α ≤ 1` and `T ≥ 1`.  This is the analytic input in the
argument.  Class HARD. -/
theorem leaf_jutila_rectangle_estimate_F9119 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
  jutilaTheorem18_split1129

/-- The rectangle bound with exponent `2 - 2α + ε`, assembled from the exponent comparison,
power comparison, empty-rectangle step, and primitive-character rectangle estimate. -/
theorem leaf_huxley_jutila1977_display12_1129_F9119 :
    ∀ α ε : ℝ, 4 / 5 < α → 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ T Q : ℝ, 2 ≤ T → 1 ≤ Q → ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ), (∀ z ∈ F, z ∈ jutilaRect481 α T Q) → (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤ C * (Q ^ 2 * T) ^ (2 - 2 * α + ε) := by
  intro α ε hα hε
  by_cases hα1 : α ≤ 1
  · obtain ⟨C, hC, hJ⟩ := leaf_jutila_rectangle_estimate_F9119 ε hε
    refine ⟨C, hC, ?_⟩
    intro T Q hT hQ F hF
    have hbase : 1 ≤ Q ^ 2 * T := by
      have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
      nlinarith
    have hpow : (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) ≤
        (Q ^ 2 * T) ^ (2 - 2 * α + ε) :=
      leaf_rpow_monotone_F9119 (Q ^ 2 * T) ((2 + ε) * (1 - α)) (2 - 2 * α + ε)
        hbase (leaf_exponent_compare_F9119 α ε (by linarith) hα1 hε)
    have hbound := hJ α T Q (by linarith) hα1 (by linarith) F hF
    exact hbound.trans (mul_le_mul_of_nonneg_left hpow hC)
  · have hαgt : 1 < α := lt_of_not_ge hα1
    refine ⟨0, le_rfl, ?_⟩
    intro T Q hT hQ F hF
    have hemp : F = ∅ := leaf_rectangle_empty_above_one_F9119 α T Q hαgt F hF
    subst hemp
    simp

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.leaf_exponent_compare_F9119
#print axioms LeanLab.LPZ2007.leaf_rpow_monotone_F9119
#print axioms LeanLab.LPZ2007.leaf_rectangle_empty_above_one_F9119
#print axioms LeanLab.LPZ2007.leaf_jutila_rectangle_estimate_F9119
#print axioms LeanLab.LPZ2007.leaf_huxley_jutila1977_display12_1129_F9119
