import LeanLab.KumchevLiu2007.SPLIT_leaf_nonprincipal_long_upper

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a

/-- LEAF: Expand the squared norm of a finite window sum into its diagonal and its
strictly off-diagonal contributions, with the two window indicators integrated over the
upper dyadic interval. This is the algebraic first step in the mean-square estimate. -/
theorem leaf_principal_long_upper_norm_sq_expansion (Y u : ℝ) (c : ℕ → ℂ) :
    (∫ t in Y / 2..Y, ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
    (∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 *
      (∫ t in Y / 2..Y,
        if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) +
    ∑ m ∈ squareWindow Y, ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
      (c m * (starRingEnd ℂ) (c n)).re *
        (∫ t in Y / 2..Y,
          (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
          (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
  exact leaf_nonprincipal_long_upper_norm_sq_expansion Y u c

/-- LEAF: Bound the diagonal contribution to the expanded second moment. Each such term
carries only one coefficient, so the finite window cardinality and the coefficient bound
make this part smaller than the required long-window estimate for all large X. -/
theorem leaf_principal_long_upper_diagonal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-4 : ℤ) ≤ u → u ≤ 3 * W →
        (∑ m ∈ squareWindow (windowY X ε),
          ‖blockSquareSemiprimeWeight X B ε m -
            ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)‖ ^ 2 *
          (∫ t in windowY X ε / 2..windowY X ε,
            if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨X1, hparams⟩ := semiprime_window_diagonal_parameters B ε hB hε
  refine ⟨54, max X1 104976, by norm_num, ?_⟩
  intro X hX W hW _ u hu0 hu3
  obtain ⟨hX3, hY, hP, hmargin⟩ := hparams X ((le_max_left _ _).trans hX)
  let Y := windowY X ε
  let P := Real.log X ^ B
  let Q := Y ^ (1 / 4 : ℝ)
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hW0 : 0 ≤ W := (Real.rpow_nonneg (by linarith : 0 ≤ Y) _).trans hW
  have hu : 0 ≤ u := (mul_nonneg hW0 (zpow_nonneg hP0.le (-4 : ℤ))).trans hu0
  have hz : Task506b.z0 X B ε = Q * P ^ (-2 : ℤ) := rfl
  have hz0 : 0 < Task506b.z0 X B ε := by
    rw [hz]
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (zpow_pos hP0 _)
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hY (by norm_num)
  have hQsqrt : Real.sqrt (Real.sqrt Y) = Q := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : 0 ≤ Y)]
    congr 1
    norm_num
  have hlarge : (104976 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hYsqrt : Real.sqrt X ≤ Y := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h324 : (324 : ℝ) ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num
    exact hlarge
  have h18 : (18 : ℝ) ≤ Real.sqrt Y :=
    (Real.le_sqrt (by norm_num) (by linarith)).2 (by nlinarith [h324.trans hYsqrt])
  refine short_square_energy_diagonal_scaled _ hY hP0 hW hmargin hu hu3
    (by linarith : Y / 2 ≤ Y) ?_
  intro m hm
  have hmwin := (Finset.mem_filter.mp hm).2
  have hm9 : 9 ≤ m := by
    have h : (9 : ℝ) ≤ m := by linarith [hmwin.1]
    exact_mod_cast h
  let S := (Finset.range (m + 1)).filter
    (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m)
  let d : ℝ := ∑ p ∈ S, 1 / ((p : ℝ) * Real.log ((m : ℝ) / p))
  have hd : d ≤ (Real.sqrt m + 1) / Task506b.z0 X B ε :=
    S7PrincipalLong.density_le _ hz0 m hm9
  have hd0 : 0 ≤ d := by
    apply Finset.sum_nonneg
    intro p hp
    obtain ⟨hpp, _, hsq⟩ := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hmul : (p : ℝ) * p ≤ m := by exact_mod_cast hsq
    have hratio : (1 : ℝ) ≤ (m : ℝ) / p := by
      rw [le_div_iff₀ hp0]
      nlinarith
    exact div_nonneg (by norm_num) (mul_nonneg hp0.le (Real.log_nonneg hratio))
  have hsm : Real.sqrt m ≤ Q := hQsqrt ▸ Real.sqrt_le_sqrt hmwin.2.le
  have hd2 : d ≤ 2 * P ^ 2 := hd.trans (by
    rw [div_le_iff₀ hz0, hz, zpow_neg, zpow_ofNat]
    rw [show 2 * P ^ 2 * (Q * (P ^ 2)⁻¹) = 2 * Q by field_simp]
    linarith)
  have hw : ‖blockSquareSemiprimeWeight X B ε m‖ ≤ 1 := by
    unfold blockSquareSemiprimeWeight
    split_ifs <;> simp
  change ‖blockSquareSemiprimeWeight X B ε m - (d : ℂ)‖ ≤ 3 * P ^ 2
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg hd0]
  nlinarith [one_le_pow₀ hP (n := 2)]

/-- LEAF: Bound the strictly off-diagonal correlation sum in the expanded second moment.
This isolates the cancellation between distinct coefficients after the elementary diagonal
part has been removed. -/
theorem leaf_principal_long_upper_off_diagonal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-4 : ℤ) ≤ u → u ≤ 3 * W →
        (∑ m ∈ squareWindow (windowY X ε),
          ∑ n ∈ (squareWindow (windowY X ε)).filter (fun n : ℕ => n ≠ m),
            ((blockSquareSemiprimeWeight X B ε m -
              ((∑ p ∈ (Finset.range (m + 1)).filter
                  (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                  1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)) *
              (starRingEnd ℂ) (blockSquareSemiprimeWeight X B ε n -
              ((∑ p ∈ (Finset.range (n + 1)).filter
                  (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ n),
                  1 / ((p : ℝ) * Real.log ((n : ℝ) / p)) : ℝ) : ℂ))).re *
            (∫ t in windowY X ε / 2..windowY X ε,
              (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
              (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- The upper dyadic long-window estimate from its diagonal and off-diagonal parts. -/
theorem leaf_principal_long_upper_split (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-4 : ℤ) ≤ u → u ≤ 3 * W →
        (∫ t in windowY X ε / 2..windowY X ε, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          (blockSquareSemiprimeWeight X B ε m -
            ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ))‖ ^ 2) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨Cd, Xd, hCd, hd⟩ := leaf_principal_long_upper_diagonal B ε hB hε hε'
  obtain ⟨Co, Xo, hCo, ho⟩ := leaf_principal_long_upper_off_diagonal B ε hB hε hε'
  refine ⟨Cd + Co, max Xd Xo, by positivity, ?_⟩
  intro X hX W hW1 hW2 u hu1 hu2
  rw [leaf_principal_long_upper_norm_sq_expansion]
  have hdiag := hd X ((le_max_left _ _).trans hX) W hW1 hW2 u hu1 hu2
  have hoff := ho X ((le_max_right _ _).trans hX) W hW1 hW2 u hu1 hu2
  calc
    _ ≤ Cd * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) +
        Co * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := add_le_add hdiag hoff
    _ = (Cd + Co) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by ring

end LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic
