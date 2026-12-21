/-
Split of `zero_mode_large_frequency508` of `SPLIT_oscillatory_zero_modes508` into LEAF
lemmas and a proved assembly.

The single retained zero mode is bounded in the large frequency regime `1 ≤ |β| X`.
Each LEAF carries one open input; the assembly
`zero_mode_large_frequency508_F6238` restates the sealed estimate and uses no `sorry`.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.SPLIT_oscillatory_zero_modes508

namespace LeanLab.BhowmikGrimmelt2026

/-- Helper: the norm of `n^ρ` for `ρ` in the open right half plane, including `n = 0`. -/
private theorem norm_natCast_cpow_F6238 {ρ : ℂ} (hρ0 : 0 < ρ.re) (n : ℕ) :
    ‖(n : ℂ) ^ ρ‖ = (n : ℝ) ^ ρ.re := by
  have hρne : ρ ≠ 0 := by
    intro h
    rw [h] at hρ0
    simp at hρ0
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [Nat.cast_zero, Complex.zero_cpow hρne]
    simpa using (Real.zero_rpow (ne_of_gt hρ0)).symm
  · rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]

/-- Helper: `‖ρ‖ > 0` for `ρ` in the open right half plane. -/
private theorem norm_pos_of_re_pos_F6238 {ρ : ℂ} (hρ0 : 0 < ρ.re) : (0 : ℝ) < ‖ρ‖ := by
  refine norm_pos_iff.mpr ?_
  intro h
  rw [h] at hρ0
  simp at hρ0

/-- LEAF: the norm of the endpoint term `(X:ℂ)^ρ / ρ * ee(X*β)` equals `X^ρ.re / ‖ρ‖`. -/
theorem leaf_norm_endpoint_F6238 {ρ : ℂ} (hρ0 : 0 < ρ.re) (X : ℕ) (β : ℝ) :
    ‖(X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β)‖ = (X : ℝ) ^ ρ.re / ‖ρ‖ := by
  rw [norm_mul, norm_div, norm_natCast_cpow_F6238 hρ0, norm_ee150, mul_one]

/-- LEAF: each phase increment `ee((n+1)β) - ee(nβ)` has norm at most `2π|β|`. -/
theorem leaf_phase_increment_F6238 (n : ℕ) (β : ℝ) :
    ‖ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
  rw [show (((n + 1 : ℕ) : ℝ) * β) = (n : ℝ) * β + β by push_cast; ring, ee_add150]
  rw [show ee ((n : ℝ) * β) * ee β - ee ((n : ℝ) * β) = ee ((n : ℝ) * β) * (ee β - 1) by ring,
    norm_mul, norm_ee150, one_mul]
  exact norm_ee_sub_one_le502 β

/-- LEAF: each summand `n^ρ/ρ * (ee((n+1)β) - ee(nβ))` has norm at most
`X^ρ.re / ‖ρ‖ * (2π|β|)` for `n < X`. -/
theorem leaf_term_bound_F6238 {ρ : ℂ} (hρ0 : 0 < ρ.re) {X : ℕ} (hX : 1 ≤ X)
    (n : ℕ) (hn : n ∈ Finset.range X) (β : ℝ) :
    ‖(n : ℂ) ^ ρ / ρ * (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β))‖ ≤
      (X : ℝ) ^ ρ.re / ‖ρ‖ * (2 * Real.pi * |β|) := by
  have hd : (0 : ℝ) < ‖ρ‖ := norm_pos_of_re_pos_F6238 hρ0
  have hnX : (n : ℝ) ≤ (X : ℝ) := by
    have hlt : n < X := Finset.mem_range.mp hn
    exact_mod_cast le_of_lt hlt
  have hpow : (n : ℝ) ^ ρ.re ≤ (X : ℝ) ^ ρ.re :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) hnX (le_of_lt hρ0)
  have hdiv : (n : ℝ) ^ ρ.re / ‖ρ‖ ≤ (X : ℝ) ^ ρ.re / ‖ρ‖ :=
    (div_le_div_iff_of_pos_right hd).mpr hpow
  rw [norm_mul, norm_div, norm_natCast_cpow_F6238 hρ0]
  exact mul_le_mul hdiv (leaf_phase_increment_F6238 n β) (norm_nonneg _) (by positivity)

/-- LEAF: the norm of the full sum is at most `X * (X^ρ.re / ‖ρ‖ * (2π|β|))`. -/
theorem leaf_sum_bound_F6238 {ρ : ℂ} (hρ0 : 0 < ρ.re) {X : ℕ} (hX : 1 ≤ X) (β : ℝ) :
    ‖∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
      (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β))‖ ≤
      (X : ℝ) * ((X : ℝ) ^ ρ.re / ‖ρ‖ * (2 * Real.pi * |β|)) := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun n hn => leaf_term_bound_F6238 hρ0 hX n hn β)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- LEAF: the key final inequality. Under `1 ≤ |β|X` and `ρ.re ≤ Θ`, the combined
bound `X^ρ.re/‖ρ‖ + X * (X^ρ.re/‖ρ‖ * (2π|β|))` is at most
`8 * X^Θ / ‖ρ‖ * √(|β|X)`. -/
theorem leaf_final_inequality_F6238 {Θ : ℝ} (hΘ1 : 1 / 2 ≤ Θ) {X : ℕ} (hX : 1 ≤ X)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρΘ : ρ.re ≤ Θ) {β : ℝ} (hβ : 1 ≤ |β| * (X : ℝ)) :
    (X : ℝ) ^ ρ.re / ‖ρ‖ + (X : ℝ) * ((X : ℝ) ^ ρ.re / ‖ρ‖ * (2 * Real.pi * |β|)) ≤
      8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := by
  sorry

/-- The sealed sharp oscillatory zero mode estimate for the large frequency regime,
assembled from the LEAF steps. -/
theorem zero_mode_large_frequency508_F6238 {Θ : ℝ} (hΘ1 : 1 / 2 ≤ Θ) {X : ℕ} (hX : 1 ≤ X)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρΘ : ρ.re ≤ Θ) {β : ℝ} (hβ : 1 ≤ |β| * (X : ℝ)) :
    ‖(X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β) -
        ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
          (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β))‖ ≤
      8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := by
  have hnorm := leaf_norm_endpoint_F6238 hρ0 X β
  have hstep := leaf_phase_increment_F6238
  have hsum := leaf_sum_bound_F6238 hρ0 hX β
  have hfinal := leaf_final_inequality_F6238 hΘ1 hX hρ0 hρΘ hβ
  refine (norm_sub_le _ _).trans ?_
  calc ‖(X : ℂ) ^ ρ / ρ * ee ((X : ℝ) * β)‖ +
        ‖∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
          (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β))‖
      = (X : ℝ) ^ ρ.re / ‖ρ‖ +
        ‖∑ n ∈ Finset.range X, (n : ℂ) ^ ρ / ρ *
          (ee (((n + 1 : ℕ) : ℝ) * β) - ee ((n : ℝ) * β))‖ := by
        rw [hnorm]
    _ ≤ (X : ℝ) ^ ρ.re / ‖ρ‖ +
        (X : ℝ) * ((X : ℝ) ^ ρ.re / ‖ρ‖ * (2 * Real.pi * |β|)) :=
        add_le_add (le_refl _) hsum
    _ ≤ 8 * (X : ℝ) ^ Θ / ‖ρ‖ * Real.sqrt (|β| * (X : ℝ)) := hfinal

/-- Counterexample core for `leaf_final_inequality_F6238`: at the point `Θ = ρ.re = 1/2`,
`X = 1`, `β = 2` the sealed claim reduces to `2 + 8 * pi ≤ 16 * sqrt 2`, which is false
because `pi > 3` gives `2 + 8 * pi > 26` while `sqrt 2 < 3 / 2` gives `16 * sqrt 2 < 24`.
Machine-checked refutation, not a proof of the leaf. -/
private theorem F6238_counterexample_core_11313 :
    ¬ ((2 : ℝ) + 8 * Real.pi ≤ 16 * Real.sqrt 2) := by
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2 : (Real.sqrt 2 : ℝ) < 3 / 2 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  intro hle
  linarith

/-- The sealed leaf `leaf_final_inequality_F6238` is FALSE: instantiating it at
`Θ = 1/2`, `X = 1`, `ρ = 1/2`, `β = 2` satisfies every hypothesis
`1/2 ≤ Θ`, `1 ≤ X`, `0 < ρ.re`, `ρ.re ≤ Θ`, `1 ≤ |β| * X`, and its conclusion
simplifies to `2 + 8 * pi ≤ 16 * sqrt 2`, refuted by the core lemma above.
Structural reason: with `t = |β| * X` the claim needs `1 + 2 * pi * t ≤ 8 * sqrt t`,
which fails for every `t > (8 / (2 * pi))^2`, and no hypothesis bounds `t` above. -/
private theorem F6238_counterexample_false_11313 : False := by
  have h := leaf_final_inequality_F6238 (Θ := (1 / 2 : ℝ)) (X := 1)
    (ρ := ((1 : ℝ) / 2 : ℂ)) (β := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2 : (Real.sqrt 2 : ℝ) < 3 / 2 := F6238_counterexample_core_11313
    (by linarith_using_core : (2 : ℝ) + 8 * Real.pi ≤ 16 * Real.sqrt 2)
  norm_num at h
  ring_nf at h
  linarith

end LeanLab.BhowmikGrimmelt2026
