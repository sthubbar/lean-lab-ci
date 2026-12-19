import LeanLab.KumchevLiu2007.SPLIT_semiprime_long_dyadic
import LeanLab.KumchevLiu2007.SemiprimeEnergy858

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a

/-- LEAF: Expand the squared norm of a finite window sum into its diagonal and its
strictly off-diagonal contributions, with the two window indicators integrated over the
upper dyadic interval. This is the algebraic first step in the mean-square estimate. -/
theorem leaf_nonprincipal_long_upper_norm_sq_expansion (Y u : ℝ) (c : ℕ → ℂ) :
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
  exact short_square_energy_eq_diagonal_add (squareWindow Y) c u (Y / 2) (Y)

/-- LEAF: Bound the diagonal contribution to the expanded second moment. Each such term
carries only one weighted character coefficient, isolating the non-cancellation part of the
upper dyadic estimate. -/
theorem leaf_nonprincipal_long_upper_diagonal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-2 : ℤ) ≤ u → u ≤ 3 * W →
        (∑ m ∈ squareWindow (windowY X ε),
          ‖blockSquareSemiprimeWeight X B ε m * χ m‖ ^ 2 *
          (∫ t in windowY X ε / 2..windowY X ε,
            if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨X0, hparams⟩ := semiprime_window_diagonal_parameters B ε hB hε
  refine ⟨54, X0, by norm_num, ?_⟩
  intro X hX W hW _ q _ _ χ _ _ u hu0 hu3
  obtain ⟨_, hY, hP, hmargin⟩ := hparams X hX
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hW0 : 0 ≤ W := (Real.rpow_nonneg (by linarith : 0 ≤ Y) _).trans hW
  have hu : 0 ≤ u := (mul_nonneg hW0 (zpow_nonneg hP0.le (-2 : ℤ))).trans hu0
  refine short_square_energy_diagonal_scaled _ hY hP0 hW hmargin hu hu3
    (by linarith : Y / 2 ≤ Y) ?_
  intro m _
  have hw : ‖blockSquareSemiprimeWeight X B ε m‖ ≤ 1 := by
    unfold blockSquareSemiprimeWeight
    split_ifs <;> simp
  rw [norm_mul]
  have hm : ‖blockSquareSemiprimeWeight X B ε m‖ * ‖χ m‖ ≤ 1 := by
    simpa using (mul_le_mul hw (DirichletCharacter.norm_le_one χ (m : ZMod q))
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
  exact hm.trans (by nlinarith [sq_nonneg (P - 1)])

/-- LEAF: Bound the strictly off-diagonal correlation sum in the expanded second moment.
This isolates the cancellation between distinct weighted character coefficients after the
elementary diagonal part has been removed. -/
theorem leaf_nonprincipal_long_upper_off_diagonal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-2 : ℤ) ≤ u → u ≤ 3 * W →
        (∑ m ∈ squareWindow (windowY X ε),
          ∑ n ∈ (squareWindow (windowY X ε)).filter (fun n : ℕ => n ≠ m),
            ((blockSquareSemiprimeWeight X B ε m * χ m) *
              (starRingEnd ℂ) (blockSquareSemiprimeWeight X B ε n * χ n)).re *
            (∫ t in windowY X ε / 2..windowY X ε,
              (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
              (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C, X0, hC, hEnergy⟩ :=
    S5Semiprime.leaf_block_square_semiprime_fixed_energy B ε hB hε hε'
  obtain ⟨X1, hparams⟩ := Filter.eventually_atTop.mp
    (blockSquareWidth_eventually B ε hB hε)
  refine ⟨C, max X0 X1, hC, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  have hX0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hX1 : X1 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hX3, hP4, _⟩ := hparams X hX1
  let Y := windowY X ε
  let P := Real.log X ^ B
  let c : ℕ → ℂ := fun m => blockSquareSemiprimeWeight X B ε m * χ m
  change Y ^ (5 / 8 : ℝ) ≤ W at hW1
  change W ≤ Y * P ^ (-4 : ℤ) at hW2
  change W * P ^ (-2 : ℤ) ≤ u at hu1
  change P ^ (4 : ℕ) ≤ Y ^ (1 / 20 : ℝ) at hP4
  have hXone : 1 ≤ X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 hB.le
  have hP0 : 0 < P := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hXone (by positivity)
  have hY0 : 0 < Y := by linarith
  have hP40 : P ^ (2 : ℕ) ≤ Y ^ (1 / 40 : ℝ) := by
    by_contra! hlt
    have hfactor : 0 < (P ^ (2 : ℕ) - Y ^ (1 / 40 : ℝ)) *
        (P ^ (2 : ℕ) + Y ^ (1 / 40 : ℝ)) :=
      mul_pos (sub_pos.mpr hlt) (by positivity)
    have hsq : (Y ^ (1 / 40 : ℝ)) ^ (2 : ℕ) < (P ^ (2 : ℕ)) ^ (2 : ℕ) := by
      nlinarith
    have hYpow : (Y ^ (1 / 40 : ℝ)) ^ (2 : ℕ) = Y ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
    have hPpow : (P ^ (2 : ℕ)) ^ (2 : ℕ) = P ^ (4 : ℕ) := by ring
    rw [hYpow, hPpow] at hsq
    exact (not_lt_of_ge hP4) hsq
  have hY35 : Y ^ (3 / 5 : ℝ) ≤ W * P ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP0 2)]
    calc
      Y ^ (3 / 5 : ℝ) * P ^ (2 : ℕ) ≤ Y ^ (3 / 5 : ℝ) * Y ^ (1 / 40 : ℝ) :=
        mul_le_mul_of_nonneg_left hP40 (Real.rpow_nonneg hY0.le _)
      _ = Y ^ (5 / 8 : ℝ) := by
        rw [← Real.rpow_add hY0]
        norm_num
      _ ≤ W := hW1
  have huLow : Y ^ (3 / 5 : ℝ) ≤ u := hY35.trans hu1
  have hE := hEnergy X hX0 W hW1 hW2 q hq1 hq2 χ hχ u huLow hu2
  have hE' : additiveSquareEnergy Y u c ≤ C * W ^ 2 * P ^ (-4 : ℤ) := by
    unfold BlockSplit628.squareCharacterCoefficient at hE
    simp only [hχ1, ite_false, sub_zero] at hE
    exact hE
  have hupper :
      (∫ t in Y / 2..Y, ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) ≤
        C * W ^ 2 * P ^ (-4 : ℤ) := by
    calc
      _ ≤ additiveSquareEnergy Y u c := by
        unfold additiveSquareEnergy
        exact intervalIntegral.integral_mono_interval
          (by linarith : Y / 4 ≤ Y / 2) (by linarith : Y / 2 ≤ Y) le_rfl
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
          (S7Semiprime.additiveSquareEnergy_integrable Y u c)
      _ ≤ _ := hE'
  calc
    _ ≤ ∫ t in Y / 2..Y, ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2 := by
      rw [leaf_nonprincipal_long_upper_norm_sq_expansion]
      have hdiag0 : 0 ≤ ∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 *
          (∫ t in Y / 2..Y,
            if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) := by
        apply Finset.sum_nonneg
        intro m hm
        apply mul_nonneg (sq_nonneg _)
        apply intervalIntegral.integral_nonneg (by linarith)
        intro t ht
        by_cases h : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u <;> simp [h]
      linarith
    _ ≤ _ := hupper

/-- The upper dyadic long-window estimate from its diagonal and off-diagonal parts. -/
theorem leaf_nonprincipal_long_upper_split (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-2 : ℤ) ≤ u → u ≤ 3 * W →
        (∫ t in windowY X ε / 2..windowY X ε, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          blockSquareSemiprimeWeight X B ε m * χ m‖ ^ 2) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨Cd, Xd, hCd, hd⟩ := leaf_nonprincipal_long_upper_diagonal B ε hB hε hε'
  obtain ⟨Co, Xo, hCo, ho⟩ := leaf_nonprincipal_long_upper_off_diagonal B ε hB hε hε'
  refine ⟨Cd + Co, max Xd Xo, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  rw [leaf_nonprincipal_long_upper_norm_sq_expansion]
  have hdiag := hd X ((le_max_left _ _).trans hX) W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  have hoff := ho X ((le_max_right _ _).trans hX) W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  calc
    _ ≤ Cd * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) +
        Co * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := add_le_add hdiag hoff
    _ = (Cd + Co) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by ring

end LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic.leaf_nonprincipal_long_upper_split
