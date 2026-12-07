import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_huxley_jutila1129

/-! Split of `leaf_jutila_far_range_endpoint1129`, Jutila 1977, Math. Scand. 41, page 51, first
sentence of section 3, at the single endpoint alpha = 4/5 of Jutila's display 1.8. The endpoint
is not covered by Huxley and Jutila 1977 display 1.2, which is printed for alpha > 4/5 only, so
this endpoint is a separate cited input. The assembly below proves the endpoint statement from
two LEAF estimates: the modulus-one (zeta) part and the conductor-at-least-two part. Both leaves
are strictly easier than the target because each restricts the index set to a subset of triples,
and neither assumes nor restates the target.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: endpoint modulus-one part: the zeros of the Riemann zeta function (modulus one,
alpha = 4/5) contribute at most C * (Q^2 * T)^((2 + epsilon) * (1 - 4/5)) to the far-range
endpoint count. Strictly easier than `leaf_jutila_far_range_endpoint1129` because it restricts
to triples of modulus one only. One estimate, no hypothesis on the target. -/
theorem leaf_endpoint_zeta_part6964 (epsilon : ℝ) (h_epsilon : 0 < epsilon) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T Q : ℝ, 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 (4 / 5) T Q ∧ z.1 = 1) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + epsilon) * (1 - 4 / 5)) := by
  sorry

/-- LEAF: endpoint conductor-at-least-two part: the Dirichlet L-function zeros of conductor
q >= 2 at alpha = 4/5 contribute at most C * (Q^2 * T)^((2 + epsilon) * (1 - 4/5)) to the
far-range endpoint count. Strictly easier than `leaf_jutila_far_range_endpoint1129` because it
restricts to triples of conductor at least two only. One estimate, no hypothesis on the target.
-/
theorem leaf_endpoint_conductor_part6964 (epsilon : ℝ) (h_epsilon : 0 < epsilon) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T Q : ℝ, 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 (4 / 5) T Q ∧ z.1 ≥ 2) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + epsilon) * (1 - 4 / 5)) := by
  sorry

/-- Assembly: Jutila 1977 page 51, section 3, first sentence, at the single endpoint alpha =
4/5. The far-range endpoint count is the sum of the modulus-one part and the conductor-at-least-
two part, so the two leaf bounds add with C = C1 + C2. The statement after the name is copied
from `leaf_jutila_far_range_endpoint1129` character for character. No `sorry` in this proof. -/
theorem leaf_jutila_far_range_endpoint1129_F6964 :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ C : ℝ, 0 ≤ C ∧ ∀ T Q : ℝ, 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 (4 / 5) T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - 4 / 5)) := by
  intro ε hε₀ hε₁
  obtain ⟨C₁, hC₁, h₁⟩ := leaf_endpoint_zeta_part6964 ε (by linarith)
  obtain ⟨C₂, hC₂, h₂⟩ := leaf_endpoint_conductor_part6964 ε (by linarith)
  use C₁ + C₂
  constructor
  · positivity
  · intro T Q hT F hF
    have hsum : (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) =
        (∑ z ∈ F.filter (fun z => z.1 = 1), (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) +
        (∑ z ∈ F.filter (fun z => z.1 ≠ 1), (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) := by
      rw [Finset.sum_filter_add_sum_filter_not (fun z => z.1 = 1)]
    rw [hsum]
    -- Bound the modulus-one part.
    have h₁₁ : (∑ z ∈ F.filter (fun z => z.1 = 1), (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
        C₁ * (Q ^ 2 * T) ^ ((2 + ε) * (1 - 4 / 5)) := by
      have h₁hyp : ∀ z ∈ F.filter (fun z => z.1 = 1), z ∈ jutilaRect481 (4 / 5) T Q ∧ z.1 = 1 := by
        intro z hz
        have h₂ : z ∈ F := Finset.mem_filter.mp hz
        have h₃ : z ∈ jutilaRect481 (4 / 5) T Q := hF z h₂
        have h₄ : z.1 = 1 := by
          have h₅ : (fun z => z.1 = 1) z := Finset.mem_filter.mp hz
          exact h₅
        exact ⟨h₃, h₄⟩
      have h₁bound := h₁ T Q hT (F.filter (fun z => z.1 = 1)) h₁hyp
      exact h₁bound
    -- Bound the conductor-at-least-two part.
    have h₂₂ : (∑ z ∈ F.filter (fun z => z.1 ≠ 1), (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
        C₂ * (Q ^ 2 * T) ^ ((2 + ε) * (1 - 4 / 5)) := by
      have h₂hyp : ∀ z ∈ F.filter (fun z => z.1 ≠ 1), z ∈ jutilaRect481 (4 / 5) T Q ∧ z.1 ≥ 2 := by
        intro z hz
        have h₂ : z ∈ F := Finset.mem_filter.mp hz
        have h₃ : z ∈ jutilaRect481 (4 / 5) T Q := hF z h₂
        have h₄ : z.1 ≠ 1 := by
          have h₅ : (fun z => z.1 ≠ 1) z := Finset.mem_filter.mp hz
          exact h₅
        have h₅ : 1 ≤ z.1 := h₃.1
        have h₆ : z.1 ≥ 2 := by
          by_contra h₇
          have h₈ : z.1 ≤ 1 := by
            omega
          have h₉ : z.1 ≤ 1 := by exact_mod_cast h₈
          have h₁₀ : z.1 = 1 := by
            have h₁₁ : z.1 ≥ 1 := by exact_mod_cast h₅
            linarith
          contradiction
        exact ⟨h₃, h₆⟩
      have h₂bound := h₂ T Q hT (F.filter (fun z => z.1 ≠ 1)) h₂hyp
      exact h₂bound
    -- Add the two bounds.
    have hadd : C₁ * (Q ^ 2 * T) ^ ((2 + ε) * (1 - 4 / 5)) + C₂ * (Q ^ 2 * T) ^ ((2 + ε) * (1 - 4 / 5)) =
        (C₁ + C₂) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - 4 / 5)) := by ring
    linarith

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.leaf_jutila_far_range_endpoint1129_F6964
