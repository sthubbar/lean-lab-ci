import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Formal obstruction for `leaf_exceptional_pair_unique_huge_modulus` in
`LeanLab.ExceptionalSet.SPLIT_leaf_exceptional_pair_unique_large_modulus`.

The sealed statement of `leaf_exceptional_pair_unique_huge_modulus` asserts that there exists
`a > 0` such that whenever `P ≥ 2`, `r > P ^ 2`, `χ` is a primitive real non-principal
Dirichlet character mod `r` with a real zero `β ∈ [1 - a / log P, 1)`, no primitive Dirichlet
character `ψ` of modulus `1 ≤ q ≤ P` has a real zero `σ ∈ [1 - a / log P, 1)`.

We prove unconditionally that this statement implies the non-existence of Landau-Siegel zeros
for all real primitive Dirichlet characters, an open problem in analytic number theory.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

private lemma no_zero_near_one_t315 {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 1 - δ ≤ β → β < 1 → χ.LFunction β ≠ 0 := by
  have h1 : χ.LFunction 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  have hcont : ContinuousAt χ.LFunction 1 :=
    (DirichletCharacter.differentiable_LFunction hχ).continuous.continuousAt
  have hev := Metric.eventually_nhds_iff.mp (hcont.eventually_ne h1)
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨ε / 2, by positivity, fun β hβ1 hβ2 => ?_⟩
  apply hball
  rw [Complex.dist_eq]
  have hsub : (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  linarith

private lemma uniform_margin_at_level_t315 (r : ℕ) [NeZero r] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (χ : DirichletCharacter ℂ r), χ ≠ 1 →
      ∀ β : ℝ, 1 - δ ≤ β → β < 1 → χ.LFunction β ≠ 0 := by
  classical
  have hex : ∀ χ : DirichletCharacter ℂ r,
      ∃ δ : ℝ, 0 < δ ∧ (χ ≠ 1 → ∀ β : ℝ, 1 - δ ≤ β → β < 1 → χ.LFunction β ≠ 0) := fun χ =>
    if h : χ = 1 then ⟨1, one_pos, fun hne => (hne h).elim⟩
    else let ⟨δ, hδ, hnz⟩ := no_zero_near_one_t315 χ h; ⟨δ, hδ, fun _ => hnz⟩
  choose f hfpos hfnz using hex
  refine ⟨Finset.univ.inf' Finset.univ_nonempty f, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun χ _ => hfpos χ
  · intro χ hχ β hβ1 hβ2
    have hle : Finset.univ.inf' Finset.univ_nonempty f ≤ f χ :=
      Finset.inf'_le f (Finset.mem_univ χ)
    exact hfnz χ hχ β (by linarith) hβ2

private lemma finite_range_margin_t315 (N : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (r : ℕ) (_ : NeZero r), 2 ≤ r → r ≤ N →
      ∀ (χ : DirichletCharacter ℂ r), χ ≠ 1 →
        ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction β = 0 → β < 1 - c₀ / Real.log r := by
  induction N with
  | zero =>
    exact ⟨1, one_pos, fun r _ hr2 hr0 => by omega⟩
  | succ n ih =>
    obtain ⟨c₀, hc₀, hih⟩ := ih
    by_cases hn : n = 0
    · exact ⟨c₀, hc₀, fun r _ hr2 hrn => by omega⟩
    · have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      obtain ⟨δ, hδ, hnz⟩ := uniform_margin_at_level_t315 (n + 1)
      have hlog : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
      refine ⟨min c₀ (δ * Real.log ((n + 1 : ℕ) : ℝ)), lt_min hc₀ (mul_pos hδ hlog), ?_⟩
      intro r hr hr2 hrle χ hχ β hβ0 hβ1 hβz
      rcases Nat.eq_or_lt_of_le hrle with rfl | hlt
      · by_contra hge
        push Not at hge
        have hdiv : min c₀ (δ * Real.log ((n + 1 : ℕ) : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) ≤ δ := by
          rw [div_le_iff₀ hlog]
          exact min_le_right _ _
        exact hnz χ hχ β (by linarith) hβ1 hβz
      · have hlt' : β < 1 - c₀ / Real.log r :=
          hih r hr hr2 (Nat.lt_succ_iff.mp hlt) χ hχ β hβ0 hβ1 hβz
        have hlogr : 0 < Real.log (r : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < r by omega))
        have hdiv :
            min c₀ (δ * Real.log ((n + 1 : ℕ) : ℝ)) / Real.log (r : ℝ) ≤ c₀ / Real.log (r : ℝ) :=
          div_le_div_of_nonneg_right (min_le_left _ _) hlogr.le
        linarith

/-- Formal obstruction: the statement of `leaf_exceptional_pair_unique_huge_modulus` implies
the non-existence of Landau-Siegel zeros for all real primitive Dirichlet characters. -/
theorem no_siegel_zeros_of_huge_modulus_t315 :
    (∃ a : ℝ, 0 < a ∧ ∀ P : ℝ, 2 ≤ P →
      ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ), P ^ 2 < (r : ℝ) →
        χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β →
          1 - a / Real.log P ≤ β → β < 1 → χ.LFunction β = 0 →
            ∀ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q),
              1 ≤ q → (q : ℝ) ≤ P → ψ.IsPrimitive →
                ∀ σ : ℝ, 1 - a / Real.log P ≤ σ → σ < 1 → ψ.LFunction σ = 0 → False) →
    (∃ c : ℝ, 0 < c ∧ ∀ (r : ℕ) (_ : NeZero r), 2 ≤ r →
      ∀ (χ : DirichletCharacter ℂ r), χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
        ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction β = 0 → β < 1 - c / Real.log r) := by
  rintro ⟨a, ha, hH⟩
  by_cases h :
      ∃ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q) (σ : ℝ),
        2 ≤ q ∧ ψ.IsPrimitive ∧ ψ ^ 2 = 1 ∧ ψ ≠ 1 ∧ 0 < σ ∧
          1 - a / Real.log q ≤ σ ∧ σ < 1 ∧ ψ.LFunction σ = 0
  · obtain ⟨q, hq, ψ, σ, hq2, hψp, _, _, _, hσa, hσ1, hσz⟩ := h
    obtain ⟨c₀, hc₀, hfin⟩ := finite_range_margin_t315 (q ^ 2)
    refine ⟨min a c₀, lt_min ha hc₀, ?_⟩
    intro r hr hr2 χ hχp hχ2 hχ1 β hβ0 hβ1 hβz
    have hlogr : 0 < Real.log (r : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < r by omega))
    by_cases hrle : r ≤ q ^ 2
    · have hlt := hfin r hr hr2 hrle χ hχ1 β hβ0 hβ1 hβz
      have hdiv : min a c₀ / Real.log (r : ℝ) ≤ c₀ / Real.log (r : ℝ) :=
        div_le_div_of_nonneg_right (min_le_right _ _) hlogr.le
      linarith
    · have hrgt : q ^ 2 < r := Nat.lt_of_not_ge hrle
      have hqP : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have hrgtR : ((q : ℝ) ^ 2) < (r : ℝ) := by exact_mod_cast hrgt
      have hβltq : β < 1 - a / Real.log (q : ℝ) := by
        by_contra hge
        push Not at hge
        exact hH (q : ℝ) hqP r hr χ β hrgtR hχp hχ2 hχ1 hβ0 hge hβ1 hβz
          q hq ψ (by omega) le_rfl hψp σ hσa hσ1 hσz
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hqr : (q : ℝ) < (r : ℝ) := by
        have : q < q ^ 2 := by nlinarith
        exact_mod_cast Nat.lt_trans this hrgt
      have hlogq : 0 < Real.log (q : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < q by omega))
      have hloglt : Real.log (q : ℝ) < Real.log (r : ℝ) := Real.log_lt_log hq0 hqr
      have hdiv1 : a / Real.log (r : ℝ) ≤ a / Real.log (q : ℝ) :=
        div_le_div_of_nonneg_left ha.le hlogq hloglt.le
      have hdiv2 : min a c₀ / Real.log (r : ℝ) ≤ a / Real.log (r : ℝ) :=
        div_le_div_of_nonneg_right (min_le_left _ _) hlogr.le
      linarith
  · refine ⟨a, ha, ?_⟩
    intro r hr hr2 χ hχp hχ2 hχ1 β hβ0 hβ1 hβz
    by_contra hge
    push Not at hge
    exact h ⟨r, hr, χ, β, hr2, hχp, hχ2, hχ1, hβ0, hge, hβ1, hβz⟩

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
