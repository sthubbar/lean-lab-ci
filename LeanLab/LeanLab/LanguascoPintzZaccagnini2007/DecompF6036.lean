import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_huxley_jutila1129

/-!
Split of `leaf_jutila_far_range_endpoint1129`.

The endpoint step keeps the modulus factor at exponent `2 / 5` and the vertical factor at
exponent `(2 + ε) / 5`.  The remaining leaf is the endpoint density estimate.  The other
leaves are elementary consequences of rectangle membership and real exponent comparison.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF. Endpoint density estimate.  At the real part `4 / 5`, the total analytic
multiplicity for primitive characters of moduli at most `Q` is at most a constant times
`(Q^2)^(2 / 5) * T^((2 + ε) / 5)`.  This is the analytic input left for the endpoint
argument. -/
theorem LEAF_endpoint_density_estimate6036 :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 5 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ T Q : ℝ, 1 ≤ T → 1 ≤ Q →
        ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
          (∀ z ∈ F, z ∈ jutilaRect481 (4 / 5) T Q) →
          (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
            C * (Q ^ 2) ^ (2 / 5) * T ^ ((2 + ε) * (1 - 4 / 5)) := by
  sorry

/-- LEAF. A nonempty finite family in Jutila's rectangle forces the modulus bound `Q ≥ 1`. -/
theorem LEAF_endpoint_nonempty_forces_q6036 {T Q : ℝ}
    {F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ)}
    (hne : F.Nonempty)
    (hF : ∀ z ∈ F, z ∈ jutilaRect481 (4 / 5) T Q) : 1 ≤ Q := by
  rcases hne with ⟨z, hz⟩
  exact jutilaRect481_one_le1129 (hF z hz)

/-- LEAF. Empty-family step.  When the finite family is empty, its sum is zero and the
right side of the endpoint estimate is nonnegative. -/
theorem LEAF_endpoint_empty_sum6036 {ε T Q C : ℝ}
    (hε : 0 < ε) (hT : 1 ≤ T) (hC : 0 ≤ C) :
    (∑ z ∈ (∅ : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ)),
      (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
      C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - 4 / 5)) := by
  rw [Finset.sum_empty]
  have hbase : 0 ≤ Q ^ 2 * T := by positivity
  exact mul_nonneg hC (Real.rpow_nonneg hbase _)

/-- LEAF. Exponent absorption.  For `ε > 0` and `Q ≥ 1`, the endpoint density factors
are bounded by the power of `Q^2 * T` used in the target. -/
theorem LEAF_endpoint_q_factor_absorption6036 (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1 / 5) (hQ : 1 ≤ Q) (hT : 1 ≤ T) :
    (Q ^ 2) ^ (2 / 5) * T ^ ((2 + ε) * (1 - 4 / 5)) ≤
      (Q ^ 2 * T) ^ ((2 + ε) * (1 - 4 / 5)) := by
  have hp : (2 : ℝ) / 5 ≤ (2 + ε) * (1 - 4 / 5) := by
    have hone : (1 : ℝ) - 4 / 5 = 1 / 5 := by norm_num
    rw [hone]
    nlinarith
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have hpow : (Q ^ 2) ^ (2 / 5) ≤ (Q ^ 2) ^ ((2 + ε) * (1 - 4 / 5)) :=
    Real.rpow_le_rpow_of_exponent_le hQ2 hp
  have hTpow : 0 ≤ T ^ ((2 + ε) * (1 - 4 / 5)) := Real.rpow_nonneg (by positivity) _
  calc
    (Q ^ 2) ^ (2 / 5) * T ^ ((2 + ε) * (1 - 4 / 5)) ≤
        (Q ^ 2) ^ ((2 + ε) * (1 - 4 / 5)) * T ^ ((2 + ε) * (1 - 4 / 5)) :=
      mul_le_mul_of_nonneg_right hpow hTpow
    _ = (Q ^ 2 * T) ^ ((2 + ε) * (1 - 4 / 5)) := by
      rw [← Real.mul_rpow (sq_nonneg Q) (by positivity)]

/-- Assembly of the endpoint estimate from the density leaf and the elementary leaves. -/
theorem leaf_jutila_far_range_endpoint1129_F6036 :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ C : ℝ, 0 ≤ C ∧ ∀ T Q : ℝ, 1 ≤ T → ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ), (∀ z ∈ F, z ∈ jutilaRect481 (4 / 5) T Q) → (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤ C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - 4 / 5)) := by
  intro ε hε hε1
  obtain ⟨C, hC, hcount⟩ := LEAF_endpoint_density_estimate6036 ε hε hε1
  refine ⟨C, hC, ?_⟩
  intro T Q hT F hF
  by_cases hempty : F = ∅
  · subst F
    exact LEAF_endpoint_empty_sum6036 hε hT hC
  · have hQ : 1 ≤ Q := LEAF_endpoint_nonempty_forces_q6036 F.nonempty hF
    have hbound := hcount T Q hT hQ F hF
    refine hbound.trans ?_
    apply mul_le_mul_of_nonneg_left ?_ hC
    exact LEAF_endpoint_q_factor_absorption6036 ε hε hε1 hQ hT

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.LEAF_endpoint_density_estimate6036
#print axioms LeanLab.LPZ2007.LEAF_endpoint_nonempty_forces_q6036
#print axioms LeanLab.LPZ2007.LEAF_endpoint_empty_sum6036
#print axioms LeanLab.LPZ2007.LEAF_endpoint_q_factor_absorption6036
#print axioms LeanLab.LPZ2007.leaf_jutila_far_range_endpoint1129_F6036
