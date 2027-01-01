import LeanLab.KumchevLiu2007.SPLIT_leaf_P10_zero_free_log_power

/-!
Split of the classical zero free region leaf into the height regime and
conductor regime bounds on the two character branches, with the elementary
positivity of the height term.  All leaves carry sorry.  AI wrote the Lean
code.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10

open Task556a MeasureTheory Filter
open scoped Classical

/-- The height term is positive for every real ordinate. -/
private theorem height_term_pos_w4z8 (t : ℝ) :
    0 < (Real.log (|t| + 3)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (|t| + 3))) ^ (1 / 3 : ℝ) := by
  have h3 : (3 : ℝ) ≤ |t| + 3 := by
    have := abs_nonneg t
    linarith
  have hlog_le : Real.log 3 ≤ Real.log (|t| + 3) :=
    Real.log_le_log (by norm_num) h3
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    simpa using h
  have hlog : (1 : ℝ) < Real.log (|t| + 3) := lt_of_lt_of_le hlog3 hlog_le
  have hlogpos : 0 < Real.log (|t| + 3) := by linarith
  have hloglog : 0 < Real.log (Real.log (|t| + 3)) := Real.log_pos hlog
  exact mul_pos (Real.rpow_pos_of_pos hlogpos _)
    (Real.rpow_pos_of_pos hloglog _)

/-- LEAF: height regime zero free bound on the real quadratic branch.  When
the modulus logarithm is at most the height term, a zero of a primitive
quadratic character with nonzero ordinate in the open strip lies to the left
of one minus a positive constant divided by the height term. -/
theorem leaf_P10_height_regime_real_zero_free_w4z8 :
    ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 = 1 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re →
        ρ.re < 1 → ρ.im ≠ 0 →
        Real.log (q : ℝ) ≤
          (Real.log (|ρ.im| + 3)) ^ (2 / 3 : ℝ) *
            (Real.log (Real.log (|ρ.im| + 3))) ^ (1 / 3 : ℝ) →
        ρ.re ≤ 1 - a /
          ((Real.log (|ρ.im| + 3)) ^ (2 / 3 : ℝ) *
            (Real.log (Real.log (|ρ.im| + 3))) ^ (1 / 3 : ℝ)) := by
  sorry

/-- LEAF: height regime zero free bound on the nonreal character branch.  When
the modulus logarithm is at most the height term, a zero of a primitive
nonreal character in the open strip lies to the left of one minus a positive
constant divided by the height term. -/
theorem leaf_P10_height_regime_nonreal_zero_free_w4z8 :
    ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 ≠ 1 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re →
        ρ.re < 1 →
        Real.log (q : ℝ) ≤
          (Real.log (|ρ.im| + 3)) ^ (2 / 3 : ℝ) *
            (Real.log (Real.log (|ρ.im| + 3))) ^ (1 / 3 : ℝ) →
        ρ.re ≤ 1 - a /
          ((Real.log (|ρ.im| + 3)) ^ (2 / 3 : ℝ) *
            (Real.log (Real.log (|ρ.im| + 3))) ^ (1 / 3 : ℝ)) := by
  sorry

/-- LEAF: conductor regime zero free bound on the real quadratic branch.  When
the height term is at most the modulus logarithm, a zero of a primitive
quadratic character with nonzero ordinate in the open strip lies to the left
of one minus a positive constant divided by the modulus logarithm. -/
theorem leaf_P10_conductor_regime_real_zero_free_w4z8 :
    ∃ b : ℝ, 0 < b ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 = 1 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re →
        ρ.re < 1 → ρ.im ≠ 0 →
        (Real.log (|ρ.im| + 3)) ^ (2 / 3 : ℝ) *
            (Real.log (Real.log (|ρ.im| + 3))) ^ (1 / 3 : ℝ) ≤
          Real.log (q : ℝ) →
        ρ.re ≤ 1 - b / Real.log (q : ℝ) := by
  sorry

/-- LEAF: conductor regime zero free bound on the nonreal character branch.
When the height term is at most the modulus logarithm, a zero of a primitive
nonreal character in the open strip lies to the left of one minus a positive
constant divided by the modulus logarithm. -/
theorem leaf_P10_conductor_regime_nonreal_zero_free_w4z8 :
    ∃ b : ℝ, 0 < b ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 ≠ 1 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re →
        ρ.re < 1 →
        (Real.log (|ρ.im| + 3)) ^ (2 / 3 : ℝ) *
            (Real.log (Real.log (|ρ.im| + 3))) ^ (1 / 3 : ℝ) ≤
          Real.log (q : ℝ) →
        ρ.re ≤ 1 - b / Real.log (q : ℝ) := by
  sorry

/-- Assembly of the classical zero free region from the four regime leaves. -/
theorem leaf_P10_classical_zero_free_region_split :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → ¬ (ρ.im = 0 ∧ χ ^ 2 = 1) → ρ.re ≤ 1 - c0 / (Real.log (q : ℝ) + (Real.log (|ρ.im| + 3)) ^ (2 / 3 : ℝ) * (Real.log (Real.log (|ρ.im| + 3))) ^ (1 / 3 : ℝ)) := by
  obtain ⟨a₁, ha₁, hHreal⟩ := leaf_P10_height_regime_real_zero_free_w4z8
  obtain ⟨a₂, ha₂, hHnon⟩ := leaf_P10_height_regime_nonreal_zero_free_w4z8
  obtain ⟨b₁, hb₁, hCreal⟩ := leaf_P10_conductor_regime_real_zero_free_w4z8
  obtain ⟨b₂, hb₂, hCnon⟩ := leaf_P10_conductor_regime_nonreal_zero_free_w4z8
  refine ⟨min (min a₁ a₂) (min b₁ b₂),
    lt_min (lt_min ha₁ ha₂) (lt_min hb₁ hb₂), ?_⟩
  intro q _ χ hχ ρ hρ hre0 hre1 hnex
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLnonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  set F : ℝ := (Real.log (|ρ.im| + 3)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (|ρ.im| + 3))) ^ (1 / 3 : ℝ) with hF
  have hFpos : 0 < F := height_term_pos_w4z8 ρ.im
  have hDpos : 0 < Real.log (q : ℝ) + F := by linarith
  have hc_a1 : min (min a₁ a₂) (min b₁ b₂) ≤ a₁ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hc_a2 : min (min a₁ a₂) (min b₁ b₂) ≤ a₂ :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hc_b1 : min (min a₁ a₂) (min b₁ b₂) ≤ b₁ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc_b2 : min (min a₁ a₂) (min b₁ b₂) ≤ b₂ :=
    (min_le_right _ _).trans (min_le_right _ _)
  by_cases hdom : Real.log (q : ℝ) ≤ F
  · by_cases hsq : χ ^ 2 = 1
    · have him : ρ.im ≠ 0 := by
        intro him0
        exact hnex ⟨him0, hsq⟩
      have hb := hHreal q χ hχ hsq ρ hρ hre0 hre1 him hdom
      have hrat : min (min a₁ a₂) (min b₁ b₂) / (Real.log (q : ℝ) + F) ≤
          a₁ / F := by
        calc
          min (min a₁ a₂) (min b₁ b₂) / (Real.log (q : ℝ) + F)
              ≤ a₁ / (Real.log (q : ℝ) + F) :=
            div_le_div_of_nonneg_right hc_a1 hDpos.le
          _ ≤ a₁ / F := div_le_div_of_nonneg_left ha₁.le hFpos (by linarith)
      linarith
    · have hb := hHnon q χ hχ hsq ρ hρ hre0 hre1 hdom
      have hrat : min (min a₁ a₂) (min b₁ b₂) / (Real.log (q : ℝ) + F) ≤
          a₂ / F := by
        calc
          min (min a₁ a₂) (min b₁ b₂) / (Real.log (q : ℝ) + F)
              ≤ a₂ / (Real.log (q : ℝ) + F) :=
            div_le_div_of_nonneg_right hc_a2 hDpos.le
          _ ≤ a₂ / F := div_le_div_of_nonneg_left ha₂.le hFpos (by linarith)
      linarith
  · have hFL : F ≤ Real.log (q : ℝ) := le_of_lt (lt_of_not_ge hdom)
    have hLpos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hFpos hFL
    by_cases hsq : χ ^ 2 = 1
    · have him : ρ.im ≠ 0 := by
        intro him0
        exact hnex ⟨him0, hsq⟩
      have hb := hCreal q χ hχ hsq ρ hρ hre0 hre1 him hFL
      have hrat : min (min a₁ a₂) (min b₁ b₂) / (Real.log (q : ℝ) + F) ≤
          b₁ / Real.log (q : ℝ) := by
        calc
          min (min a₁ a₂) (min b₁ b₂) / (Real.log (q : ℝ) + F)
              ≤ b₁ / (Real.log (q : ℝ) + F) :=
            div_le_div_of_nonneg_right hc_b1 hDpos.le
          _ ≤ b₁ / Real.log (q : ℝ) :=
            div_le_div_of_nonneg_left hb₁.le hLpos (by linarith)
      linarith
    · have hb := hCnon q χ hχ hsq ρ hρ hre0 hre1 hFL
      have hrat : min (min a₁ a₂) (min b₁ b₂) / (Real.log (q : ℝ) + F) ≤
          b₂ / Real.log (q : ℝ) := by
        calc
          min (min a₁ a₂) (min b₁ b₂) / (Real.log (q : ℝ) + F)
              ≤ b₂ / (Real.log (q : ℝ) + F) :=
            div_le_div_of_nonneg_right hc_b2 hDpos.le
          _ ≤ b₂ / Real.log (q : ℝ) :=
            div_le_div_of_nonneg_left hb₂.le hLpos (by linarith)
      linarith

end LeanLab.KumchevLiu2007.BlockSplit628.P10
