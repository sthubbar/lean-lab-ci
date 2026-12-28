import LeanLab.KumchevLiu2007.SPLIT_leaf_high_height_zero_free

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open LeanLab.PNTPort.DirichletZF

/-- LEAF. Classical zero free region in the conductor height form: at heights
at least ten every primitive character zero in the open strip lies to the left
of one minus a positive constant divided by the sum of the modulus logarithm
and the two thirds and one third logarithm product at the height. -/
theorem leaf_height_regime_classical_zero_free :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        10 ≤ |ρ.im| →
        ρ.re ≤ 1 - c / (Real.log (2 * (q : ℝ)) +
          Real.log |ρ.im| ^ (2 / 3 : ℝ) *
            Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) := by
  sorry

/-- LEAF. Positivity of the height term for real heights at least ten. -/
theorem leaf_height_regime_height_term_pos (t : ℝ) (ht : 10 ≤ t) :
    0 < Real.log t ^ (2 / 3 : ℝ) * Real.log (Real.log t) ^ (1 / 3 : ℝ) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog10 : (1 : ℝ) < Real.log 10 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hlogt : (1 : ℝ) < Real.log t :=
    lt_of_lt_of_le hlog10 (Real.log_le_log (by norm_num) ht)
  have hloglog : 0 < Real.log (Real.log t) := Real.log_pos hlogt
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos hloglog _)

/-- LEAF. Doubling comparison for the denominator: when the modulus
logarithm is at most the height term for a height at least ten, the sum of the
two terms is at most twice the height term. -/
theorem leaf_height_regime_denominator_doubling (q : ℕ) [NeZero q] (t : ℝ)
    (ht : 10 ≤ t)
    (hdom : Real.log (2 * (q : ℝ)) ≤
      Real.log t ^ (2 / 3 : ℝ) * Real.log (Real.log t) ^ (1 / 3 : ℝ)) :
    Real.log (2 * (q : ℝ)) +
      Real.log t ^ (2 / 3 : ℝ) * Real.log (Real.log t) ^ (1 / 3 : ℝ) ≤
      2 * (Real.log t ^ (2 / 3 : ℝ) * Real.log (Real.log t) ^ (1 / 3 : ℝ)) := by
  linarith

/-- LEAF. Gap comparison: when a positive sum of a modulus logarithm and a
height term is at most twice a positive height term, a bound with gap
proportional to one over the sum becomes a bound with gap proportional to one
over twice the height term. -/
theorem leaf_height_regime_gap_comparison (c L H β : ℝ) (hc : 0 < c)
    (hH : 0 < H) (hLH : 0 < L + H) (hsum : L + H ≤ 2 * H)
    (hβ : β ≤ 1 - c / (L + H)) :
    β ≤ 1 - (c / 2) / H := by
  have hle : (c / 2) / H ≤ c / (L + H) := by
    have h := div_le_div_of_nonneg_left hc.le hLH hsum
    have he : (c / 2) / H = c / (2 * H) := by rw [div_div]
    rw [he]
    exact h
  linarith

/-- Assembly of the height regime zero free statement from the classical zero
free region, positivity of the height term, the denominator doubling
comparison and the gap comparison. -/
theorem leaf_height_regime_zero_free_split : ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → 10 ≤ |ρ.im| → Real.log (2 * (q : ℝ)) ≤ Real.log |ρ.im| ^ (2 / 3 : ℝ) * Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ) → ρ.re ≤ 1 - a / (Real.log |ρ.im| ^ (2 / 3 : ℝ) * Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) := by
  obtain ⟨c, hc, hClass⟩ := leaf_height_regime_classical_zero_free
  refine ⟨c / 2, by linarith, ?_⟩
  intro q _ χ hχ ρ hρ hβ0 hβ1 ht hdom
  have hHpos : 0 < Real.log |ρ.im| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ) :=
    leaf_height_regime_height_term_pos |ρ.im| ht
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLpos : 0 < Real.log (2 * (q : ℝ)) := by
    apply Real.log_pos
    linarith
  have hLHpos : 0 < Real.log (2 * (q : ℝ)) +
      Real.log |ρ.im| ^ (2 / 3 : ℝ) *
        Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ) := by
    linarith
  have hsum : Real.log (2 * (q : ℝ)) +
      Real.log |ρ.im| ^ (2 / 3 : ℝ) *
        Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ) ≤
      2 * (Real.log |ρ.im| ^ (2 / 3 : ℝ) *
        Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) :=
    leaf_height_regime_denominator_doubling q |ρ.im| ht hdom
  have hbound : ρ.re ≤ 1 - c / (Real.log (2 * (q : ℝ)) +
      Real.log |ρ.im| ^ (2 / 3 : ℝ) *
        Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) :=
    hClass q χ hχ ρ hρ hβ0 hβ1 ht
  exact leaf_height_regime_gap_comparison c (Real.log (2 * (q : ℝ)))
    (Real.log |ρ.im| ^ (2 / 3 : ℝ) * Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ))
    ρ.re hc hHpos hLHpos hsum hbound

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
