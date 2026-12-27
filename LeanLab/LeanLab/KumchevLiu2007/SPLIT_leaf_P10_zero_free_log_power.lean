import LeanLab.KumchevLiu2007.SPLIT_P10_vonMangoldt_energy

/-!
Split of the zero free logarithm power estimate in
SPLIT_P10_vonMangoldt_energy. The classical zero free region away from a real
zero of a real character, Siegel's bound for the exceptional real zero, and two
elementary comparisons of the modulus and height with a logarithm power give
the statement. The four leaf inputs carry sorry. AI wrote the Lean code.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10

open Task556a MeasureTheory Filter
open scoped Classical

/-- LEAF: the classical zero free region for a primitive character, away from
a real zero of a real character, with denominator the modulus logarithm plus
the two thirds and one third logarithm product at the height. -/
theorem leaf_P10_classical_zero_free_region :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        ¬ (ρ.im = 0 ∧ χ ^ 2 = 1) →
        ρ.re ≤ 1 - c0 / (Real.log (q : ℝ) +
          (Real.log (|ρ.im| + 3)) ^ (2 / 3 : ℝ) *
            (Real.log (Real.log (|ρ.im| + 3))) ^ (1 / 3 : ℝ)) := by
  sorry

/-- LEAF: Siegel's zero bound for a real zero of a real primitive character,
a power saving in the modulus with any positive exponent. -/
theorem leaf_P10_siegel_real_zero_power :
    ∀ δ : ℝ, 0 < δ → ∃ c1 : ℝ, 0 < c1 ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im = 0 →
        ρ.re ≤ 1 - c1 * (q : ℝ) ^ (-δ) := by
  sorry

/-- LEAF: the classical denominator is bounded by a constant multiple of
`(log y)^(3/4)` once the modulus is at most `(log y)^(B + 1)` and the height
is at most `y`. -/
theorem leaf_P10_classical_denominator_bound (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log y ^ (B + 1) → ∀ t : ℝ, |t| ≤ y →
        Real.log (q : ℝ) +
          (Real.log (|t| + 3)) ^ (2 / 3 : ℝ) *
            (Real.log (Real.log (|t| + 3))) ^ (1 / 3 : ℝ) ≤
          C * Real.log y ^ (3 / 4 : ℝ) := by
  sorry

/-- LEAF: the modulus power saving with exponent `3 / (4 * (B + 1))` dominates
`1 / (log y)^(3/4)` once the modulus is at most `(log y)^(B + 1)`. -/
theorem leaf_P10_siegel_log_power_compare (B : ℝ) (hB : 0 < B) :
    ∀ᶠ y : ℝ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log y ^ (B + 1) →
        1 / Real.log y ^ (3 / 4 : ℝ) ≤
          (q : ℝ) ^ (-(3 / (4 * (B + 1)) : ℝ)) := by
  sorry

private lemma one_lt_log_abs_add_three (t : ℝ) :
    (1 : ℝ) < Real.log (|t| + 3) := by
  have h3 : (3 : ℝ) ≤ |t| + 3 := by
    have := abs_nonneg t
    linarith
  have hlog : Real.log 3 ≤ Real.log (|t| + 3) := by
    apply Real.log_le_log (by norm_num) h3
  have h13 : (1 : ℝ) < Real.log 3 := by
    have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    simpa using h
  linarith

private lemma classical_denominator_pos (q : ℕ) [NeZero q] (t : ℝ) :
    0 < Real.log (q : ℝ) +
      (Real.log (|t| + 3)) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log (|t| + 3))) ^ (1 / 3 : ℝ) := by
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have hlogt : (1 : ℝ) < Real.log (|t| + 3) := one_lt_log_abs_add_three t
  have hlogtpos : 0 < Real.log (|t| + 3) := by linarith
  have hloglog : 0 < Real.log (Real.log (|t| + 3)) := Real.log_pos hlogt
  have hpow1 : 0 < (Real.log (|t| + 3)) ^ (2 / 3 : ℝ) :=
    Real.rpow_pos_of_pos hlogtpos _
  have hpow2 : 0 < (Real.log (Real.log (|t| + 3))) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos hloglog _
  have hprod : 0 < (Real.log (|t| + 3)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (|t| + 3))) ^ (1 / 3 : ℝ) :=
    mul_pos hpow1 hpow2
  linarith

/-- The zero free logarithm power estimate, derived from the four leaves. -/
theorem leaf_P10_zero_free_log_power_split (B : ℝ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log y ^ (B + 1) → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ y →
        ρ.re ≤ 1 - c / Real.log y ^ (3 / 4 : ℝ) := by
  obtain ⟨c0, hc0, hClassical⟩ := leaf_P10_classical_zero_free_region
  obtain ⟨C, hC, hDenBound⟩ := leaf_P10_classical_denominator_bound B hB
  let δ : ℝ := 3 / (4 * (B + 1))
  have hδ : 0 < δ := by
    dsimp only [δ]
    have hB1 : 0 < B + 1 := by linarith
    positivity
  obtain ⟨c1, hc1, hSiegel⟩ := leaf_P10_siegel_real_zero_power δ hδ
  obtain hPowBound := leaf_P10_siegel_log_power_compare B hB
  let c : ℝ := min (c0 / C) c1
  have hc : 0 < c := lt_min (div_pos hc0 hC) hc1
  refine ⟨c, hc, ?_⟩
  filter_upwards [hDenBound, hPowBound,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with y hDeny hPowy hLge
  intro q _ hqle χ hχ ρ hzero hre0 hre1 hγle
  have hqpos : 0 < (q : ℝ) := by
    have hq1 : (1 : ℝ) ≤ q := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    linarith
  have hLpos : 0 < Real.log y := by linarith
  have hL3pos : 0 < Real.log y ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos _
  by_cases hreal : ρ.im = 0 ∧ χ ^ 2 = 1
  · have hS := hSiegel q χ hχ hreal.2 ρ hzero hre0 hre1 hreal.1
    have hP := hPowy q hqle
    have hmul : c1 * (1 / Real.log y ^ (3 / 4 : ℝ)) ≤
        c1 * (q : ℝ) ^ (-δ) := mul_le_mul_of_nonneg_left hP hc1.le
    have hc_le : c ≤ c1 := min_le_right _ _
    have hdiv : c / Real.log y ^ (3 / 4 : ℝ) ≤
        c1 / Real.log y ^ (3 / 4 : ℝ) :=
      div_le_div_of_nonneg_right hc_le (le_of_lt hL3pos)
    have hmul' : c1 / Real.log y ^ (3 / 4 : ℝ) ≤ c1 * (q : ℝ) ^ (-δ) := by
      rw [div_eq_mul_one_div]
      exact hmul
    linarith
  · have hCla := hClassical q χ hχ ρ hzero hre0 hre1 hreal
    set D : ℝ := Real.log (q : ℝ) +
      (Real.log (|ρ.im| + 3)) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log (|ρ.im| + 3))) ^ (1 / 3 : ℝ) with hDdef
    have hDpos : 0 < D := classical_denominator_pos q ρ.im
    have hDenIneq : D ≤ C * Real.log y ^ (3 / 4 : ℝ) := by
      have h := hDeny q hqle ρ.im hγle
      simpa only [D] using h
    have hCLpos : 0 < C * Real.log y ^ (3 / 4 : ℝ) := mul_pos hC hL3pos
    have hfrac : c0 / (C * Real.log y ^ (3 / 4 : ℝ)) ≤ c0 / D :=
      div_le_div_of_nonneg_left hc0.le hDpos hDenIneq
    have hrew : (c0 / C) / Real.log y ^ (3 / 4 : ℝ) =
        c0 / (C * Real.log y ^ (3 / 4 : ℝ)) := by
      field_simp [hC.ne', hL3pos.ne']
    have hc_le : c ≤ c0 / C := min_le_left _ _
    have hdiv : c / Real.log y ^ (3 / 4 : ℝ) ≤
        (c0 / C) / Real.log y ^ (3 / 4 : ℝ) :=
      div_le_div_of_nonneg_right hc_le (le_of_lt hL3pos)
    have hle : c / Real.log y ^ (3 / 4 : ℝ) ≤ c0 / D := by
      rw [hrew] at hdiv
      exact hdiv.trans hfrac
    linarith

end LeanLab.KumchevLiu2007.BlockSplit628.P10
