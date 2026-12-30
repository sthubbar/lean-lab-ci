import LeanLab.KumchevLiu2007.P10ZeroFree916

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open LeanLab.PNTPort.DirichletZF

/-- LEAF. High height regime estimate: when the height term dominates the
conductor logarithm, zeros lie to the left of one minus a positive constant
divided by the height term. -/
theorem leaf_height_regime_zero_free :
    ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        10 ≤ |ρ.im| →
        Real.log (2 * (q : ℝ)) ≤
          Real.log |ρ.im| ^ (2 / 3 : ℝ) *
            Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ) →
        ρ.re ≤ 1 - a / (Real.log |ρ.im| ^ (2 / 3 : ℝ) *
          Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) := by
  sorry

/-- LEAF. Conductor regime estimate: when the conductor logarithm dominates
the height term, zeros lie to the left of one minus a positive constant
divided by the conductor logarithm. -/
theorem leaf_conductor_regime_zero_free :
    ∃ b : ℝ, 0 < b ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        10 ≤ |ρ.im| →
        Real.log |ρ.im| ^ (2 / 3 : ℝ) *
            Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ) ≤
          Real.log (2 * (q : ℝ)) →
        ρ.re ≤ 1 - b / Real.log (2 * (q : ℝ)) := by
  sorry

/-- LEAF. Positivity of the height term for real heights at least ten. -/
theorem leaf_height_term_positive (t : ℝ) (ht : 10 ≤ t) :
    0 < Real.log t ^ (2 / 3 : ℝ) *
      Real.log (Real.log t) ^ (1 / 3 : ℝ) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog10 : (1 : ℝ) < Real.log 10 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hlogt : (1 : ℝ) < Real.log t :=
    lt_of_lt_of_le hlog10 (Real.log_le_log (by norm_num) ht)
  have hloglog : 0 < Real.log (Real.log t) := Real.log_pos hlogt
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos hloglog _)

/-- LEAF. Positivity of the conductor logarithm for nonzero modulus. -/
theorem leaf_conductor_term_positive (q : ℕ) [NeZero q] :
    0 < Real.log (2 * (q : ℝ)) := by
  have hq : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  exact Real.log_pos (by linarith)

/-- Assembly of the split statement from the four leaves. -/
theorem leaf_high_height_zero_free_split :
    ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → 10 ≤ |ρ.im| →
        ρ.re ≤ 1 - a / (Real.log (2 * (q : ℝ)) +
          Real.log |ρ.im| ^ (2 / 3 : ℝ) * Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) := by
  obtain ⟨a, ha, hHigh⟩ := leaf_height_regime_zero_free
  obtain ⟨b, hb, hLow⟩ := leaf_conductor_regime_zero_free
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro q _ χ hχ ρ hρ hβ0 hβ1 ht
  have hLpos : 0 < Real.log (2 * (q : ℝ)) := leaf_conductor_term_positive q
  have hHpos : 0 < Real.log |ρ.im| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ) :=
    leaf_height_term_positive |ρ.im| ht
  set L : ℝ := Real.log (2 * (q : ℝ))
  set H : ℝ := Real.log |ρ.im| ^ (2 / 3 : ℝ) *
    Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)
  have hDpos : 0 < L + H := by linarith
  by_cases hcase : L ≤ H
  · have hbound := hHigh q χ hχ ρ hρ hβ0 hβ1 ht hcase
    have hrat : min a b / (L + H) ≤ a / H := by
      calc
        min a b / (L + H) ≤ a / (L + H) :=
          div_le_div_of_nonneg_right (min_le_left _ _) hDpos.le
        _ ≤ a / H := div_le_div_of_nonneg_left ha.le hHpos (by linarith)
    linarith
  · have hHL : H ≤ L := le_of_lt (lt_of_not_ge hcase)
    have hbound := hLow q χ hχ ρ hρ hβ0 hβ1 ht hHL
    have hrat : min a b / (L + H) ≤ b / L := by
      calc
        min a b / (L + H) ≤ b / (L + H) :=
          div_le_div_of_nonneg_right (min_le_right _ _) hDpos.le
        _ ≤ b / L := div_le_div_of_nonneg_left hb.le hLpos (by linarith)
    linarith

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
