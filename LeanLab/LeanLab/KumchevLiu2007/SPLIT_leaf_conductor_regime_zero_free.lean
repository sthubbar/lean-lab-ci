import LeanLab.KumchevLiu2007.SPLIT_leaf_high_height_zero_free

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open LeanLab.PNTPort.DirichletZF

/-!
# Split of the conductor regime zero-free leaf

The conductor regime says that a zero of a primitive `L`-function whose height
term is at most the conductor logarithm lies to the left of
`1 - b / Real.log (2 * q)`. The proof separates three steps: the height aspect
of the zero-free region on the quadratic character branch, the height aspect
on the nonreal character branch, and an elementary gap showing that the unique
principal primitive character cannot sit in the regime at all. The height
aspect itself is the analytic input; everything else is arithmetic.
-/

/-- The height term is positive once the ordinate is at least ten. -/
private theorem height_term_pos_aux (t : ℝ) (ht : 10 ≤ t) :
    0 < Real.log t ^ (2 / 3 : ℝ) *
      Real.log (Real.log t) ^ (1 / 3 : ℝ) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog10 : (1 : ℝ) < Real.log 10 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hlogt : (1 : ℝ) < Real.log t :=
    lt_of_lt_of_le hlog10 (Real.log_le_log (by norm_num) ht)
  have hloglog : 0 < Real.log (Real.log t) := Real.log_pos hlogt
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hloglog _)

/-- LEAF. The quadratic character branch of the height aspect: a primitive
nonprincipal character with `χ ^ 2 = 1` contributes no zero to the strip once
the ordinate has absolute value at least ten. This is the branch that carries
the exceptional character dichotomy, and the step that the conductor regime
on that branch rests on. The conclusion is uniform in the modulus. -/
theorem leaf_t_aspect_zero_free_real :
    ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → ∀ ρ : ℂ, χ.LFunction ρ = 0 →
        0 < ρ.re → ρ.re < 1 → 10 ≤ |ρ.im| →
        ρ.re ≤ 1 - a / (Real.log |ρ.im| ^ (2 / 3 : ℝ) *
          Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) := by
  sorry

/-- LEAF. The nonreal character branch of the height aspect: a primitive
character with `χ ^ 2 ≠ 1` contributes no zero to the strip once the ordinate
has absolute value at least ten. The exceptional character dichotomy is absent
on this branch. The conclusion is uniform in the modulus. -/
theorem leaf_t_aspect_zero_free_nonreal :
    ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 ≠ 1 → ∀ ρ : ℂ, χ.LFunction ρ = 0 →
        0 < ρ.re → ρ.re < 1 → 10 ≤ |ρ.im| →
        ρ.re ≤ 1 - a / (Real.log |ρ.im| ^ (2 / 3 : ℝ) *
          Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) := by
  sorry

/-- LEAF. The principal branch gap: once the ordinate has absolute value at
least ten, the height term already exceeds `Real.log 2`. The only principal
primitive character is the modulus-one character, whose conductor logarithm is
`Real.log 2`, so the conductor regime hypothesis cannot hold on the principal
branch. This is the elementary numerical step that discharges the principal
character from the conductor regime. -/
theorem leaf_principal_height_gap :
    ∀ t : ℝ, 10 ≤ t →
      Real.log 2 < Real.log t ^ (2 / 3 : ℝ) *
        Real.log (Real.log t) ^ (1 / 3 : ℝ) := by
  intro t ht
  have hlogt : Real.log 10 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  have hexp2 : Real.exp 2 < 10 := by
    have h := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      _ < 2.7182818286 * 2.7182818286 := by
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      _ < 10 := by norm_num
  have hlog10 : (2 : ℝ) < Real.log 10 := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) hexp2
  have hu2 : (2 : ℝ) < Real.log t := lt_of_lt_of_le hlog10 hlogt
  have hpow1 : (1 : ℝ) < Real.log t ^ (2 / 3 : ℝ) := by
    have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) < Real.log t)
      (by norm_num : (0 : ℝ) < 2 / 3)
    simpa [Real.one_rpow] using h
  have hlogu_pos : 0 < Real.log (Real.log t) := by
    apply Real.log_pos
    linarith
  have hlogu_gt : Real.log 2 < Real.log (Real.log t) := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) hu2
    simpa using h
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hcuberoot_gt : Real.log 2 < Real.log 2 ^ (1 / 3 : ℝ) := by
    have h := Real.rpow_lt_rpow_of_exponent_gt hlog2pos hlog2lt1
      (show (1 / 3 : ℝ) < 1 by norm_num)
    rw [Real.rpow_one] at h
    exact h
  have hcuberoot_le : Real.log 2 ^ (1 / 3 : ℝ) ≤
      Real.log (Real.log t) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hlog2pos.le hlogu_gt.le (by norm_num)
  have hcuberoot_pos : 0 < Real.log (Real.log t) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos hlogu_pos _
  have hmain : Real.log (Real.log t) ^ (1 / 3 : ℝ) <
      Real.log t ^ (2 / 3 : ℝ) * Real.log (Real.log t) ^ (1 / 3 : ℝ) := by
    have h := mul_lt_mul_of_pos_right hpow1 hcuberoot_pos
    simpa [one_mul] using h
  linarith

/-- Assembly of the conductor regime zero-free bound from the height aspect
leaves and the principal branch gap. -/
theorem leaf_conductor_regime_zero_free_split :
    ∃ b : ℝ, 0 < b ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → 10 ≤ |ρ.im| → Real.log |ρ.im| ^ (2 / 3 : ℝ) * Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ) ≤ Real.log (2 * (q : ℝ)) → ρ.re ≤ 1 - b / Real.log (2 * (q : ℝ)) := by
  obtain ⟨a₁, ha₁, hreal⟩ := leaf_t_aspect_zero_free_real
  obtain ⟨a₂, ha₂, hnonreal⟩ := leaf_t_aspect_zero_free_nonreal
  have hgap := leaf_principal_height_gap
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, ?_⟩
  intro q _ χ hχ ρ hρ hβ0 hβ1 ht hreg
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLpos : 0 < Real.log (2 * (q : ℝ)) :=
    Real.log_pos (by linarith)
  have hHpos : 0 < Real.log |ρ.im| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ) :=
    height_term_pos_aux |ρ.im| ht
  by_cases hχ1 : χ = 1
  · have hq : q = 1 := by
      rw [DirichletCharacter.isPrimitive_def, hχ1, DirichletCharacter.conductor_one] at hχ
      exact hχ.symm
    subst hq
    have hcast : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [hcast, mul_one] at hreg
    have hcontr := hgap |ρ.im| ht
    exfalso
    linarith [hcontr, hreg]
  · by_cases h2 : χ ^ 2 = 1
    · have hbound := hreal q χ hχ h2 hχ1 ρ hρ hβ0 hβ1 ht
      have hAL : min a₁ a₂ / Real.log (2 * (q : ℝ)) ≤
          a₁ / (Real.log |ρ.im| ^ (2 / 3 : ℝ) *
            Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) :=
        (div_le_div_of_nonneg_right (min_le_left _ _) hLpos.le).trans
          (div_le_div_of_nonneg_left ha₁.le hHpos hreg)
      linarith [hbound, hAL]
    · have hbound := hnonreal q χ hχ h2 ρ hρ hβ0 hβ1 ht
      have hAL : min a₁ a₂ / Real.log (2 * (q : ℝ)) ≤
          a₂ / (Real.log |ρ.im| ^ (2 / 3 : ℝ) *
            Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ)) :=
        (div_le_div_of_nonneg_right (min_le_right _ _) hLpos.le).trans
          (div_le_div_of_nonneg_left ha₂.le hHpos hreg)
      linarith [hbound, hAL]

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
