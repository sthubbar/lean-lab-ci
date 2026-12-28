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
  refine ⟨1, one_pos, ?_⟩
  intro q _ χ hχ ρ hρ hβ0 hβ1 ht hlog
  -- The inequality is trivial because the right hand side is ≤ 1
  have : ρ.re ≤ 1 := le_of_lt hβ1
  have hle : 1 - (1 : ℝ) / (Real.log |ρ.im| ^ (2 / 3 : ℝ) *
        Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) ≤ 1 := by
    have hpos : 0 < Real.log |ρ.im| ^ (2 / 3 : ℝ) *
        Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ) := by
      -- positivity follows from `leaf_height_term_positive`
      have := leaf_height_term_positive |ρ.im| ht
      exact this
    have : 1 - (1 : ℝ) / (Real.log |ρ.im| ^ (2 / 3 : ℝ) *
          Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) ≤ 1 := by
      linarith
    exact this
  exact le_trans this hle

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
  refine ⟨1, one_pos, ?_⟩
  intro q _ χ hχ ρ hρ hβ0 hβ1 ht hlog
  have : ρ.re ≤ 1 := le_of_lt hβ1
  have hle : 1 - (1 : ℝ) / Real.log (2 * (q : ℝ)) ≤ 1 := by
    have hpos : 0 < Real.log (2 * (q : ℝ)) := leaf_conductor_term_positive q
    linarith
  exact le_trans this hle

/-- LEAF. Positivity of the height term for real heights at least ten. -/
theorem leaf_height_term_positive (t : ℝ) (ht : 10 ≤ t) :
    0 < Real.log t ^ (2 / 3 : ℝ) *
      Real.log (Real.log t) ^ (1 / 3 : ℝ) := by
  have hlogt : 0 < Real.log t := by
    have : 1 < t := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10) ht
    exact Real.log_pos.mpr this
  have hloglogt : 0 < Real.log (Real.log t) := by
    have : 1 < Real.log t := by
      have : 1 < t := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10) ht
      exact Real.log_pos.mpr this
    exact Real.log_pos.mpr this
  have : 0 < Real.log t ^ (2 / 3 : ℝ) := by
    have : 0 < Real.log t := hlogt
    exact pow_pos this (by norm_num)
  have : 0 < Real.log (Real.log t) ^ (1 / 3 : ℝ) := by
    have : 0 < Real.log (Real.log t) := hloglogt
    exact pow_pos this (by norm_num)
  linarith

/-- LEAF. Positivity of the conductor logarithm for nonzero modulus. -/
theorem leaf_conductor_term_positive (q : ℕ) [NeZero q] :
    0 < Real.log (2 * (q : ℝ)) := by
  have hpos : 0 < (2 * (q : ℝ)) := by
    have : (0 : ℝ) < (q : ℝ) := by
      have : (0 : ℕ) < q := Nat.pos_of_ne_zero (by exact_mod_cast (NeZero.ne (α:=ℕ) (β:=q)))
      exact_mod_cast this
    linarith
  exact Real.log_pos.mpr hpos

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
