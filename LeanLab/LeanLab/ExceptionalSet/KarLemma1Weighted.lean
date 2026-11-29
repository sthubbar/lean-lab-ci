import LeanLab.ExceptionalSet.KarLemma1Cube

/-! Weighted version of the mean value. AI wrote the Lean code. -/

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open MeasureTheory

/-- Vinogradov, chapter 4, Lemma 6 on pages 63 and 64. Coefficients of
absolute value at most one preserve the unweighted upper bound. -/
theorem weighted_cube_moment_le {n : ℕ} {X : Type*} [Fintype X]
    (V : X → Fin n → ℤ) (w : X → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) (b : ℕ) :
    (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1),
      ‖∑ x, w x * cubeCharacter α (V x)‖^(2*b)) ≤
    ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1),
      ‖∑ x, cubeCharacter α (V x)‖^(2*b) := by
  classical
  let box := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1)
  let A (u : Fin b → X) := ∑ i, V (u i)
  let W (u : Fin b → X) := ∏ i, w (u i)
  let C (u v : Fin b → X) := W u * (starRingEnd ℂ) (W v)
  have hW (u : Fin b → X) : ‖W u‖ ≤ 1 := by
    simpa only [W, norm_prod, Finset.prod_const_one] using Finset.prod_le_prod₀
      (s := Finset.univ) (fun i _ => norm_nonneg (w (u i))) (fun i _ => hw (u i))
  have hC (u v : Fin b → X) : ‖C u v‖ ≤ 1 := by
    simpa only [C, norm_mul, RCLike.norm_conj, mul_one] using
      mul_le_mul (hW u) (hW v) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hpow (α : Fin n → ℝ) : (∑ x, w x * cubeCharacter α (V x))^b =
      ∑ u : Fin b → X, W u * cubeCharacter α (A u) := by
    rw [Fintype.sum_pow]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.prod_mul_distrib]
    exact congrArg (W u * ·) (map_prod (cubeCharacter α).toMonoidHom
      (fun i => Multiplicative.ofAdd (V (u i))) Finset.univ).symm
  have hpt (α : Fin n → ℝ) : ((‖∑ x, w x * cubeCharacter α (V x)‖^(2*b) : ℝ):ℂ) =
      ∑ u : Fin b → X, ∑ v : Fin b → X, C u v * cubeCharacter α (A u - A v) := by
    rw [Nat.mul_comm, pow_mul, ← norm_pow, hpow]
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    have hc : (starRingEnd ℂ) (cubeCharacter α (A v)) = cubeCharacter α (- A v) := by
      change (starRingEnd ℂ) (eC _) = eC _
      rw [r1p_conj_eC]
      simp [← Finset.sum_neg_distrib]
    rw [map_mul, hc, sub_eq_add_neg, AddChar.map_add_eq_mul]
    dsimp [C]
    ring
  have comp : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hint (u v : Fin b → X) : IntegrableOn (fun α => C u v * cubeCharacter α (A u - A v)) box := by
    apply ContinuousOn.integrableOn_compact comp
    apply Continuous.continuousOn
    change Continuous (fun α : Fin n → ℝ => C u v * eC (∑ j, α j * ((A u - A v) j : ℝ)))
    unfold eC
    fun_prop
  let J : ℝ := ∫ α in box, ‖∑ x, w x * cubeCharacter α (V x)‖^(2*b)
  have hJ : (J:ℂ) = ∑ u, ∑ v, if A u = A v then C u v else 0 := by
    dsimp only [J]
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ (fun u _ => integrable_finsetSum _ fun v _ => hint u v)]
    apply Finset.sum_congr rfl
    intro u _
    rw [integral_finsetSum Finset.univ (fun v _ => hint u v)]
    apply Finset.sum_congr rfl
    intro v _
    rw [integral_const_mul, cubeCharacter_integral]
    simp [sub_eq_zero]
  rw [cube_moment_eq_collisions]
  change J ≤ _
  have hj : 0 ≤ J := integral_nonneg fun _ => by positivity
  calc
    J = ‖(J:ℂ)‖ := by simp [abs_of_nonneg hj]
    _ ≤ ∑ u, ∑ v, ‖if A u = A v then C u v else 0‖ := by
      rw [hJ]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => norm_sum_le _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      change _ ≤ if A u = A v then (1:ℝ) else 0
      split_ifs <;> simp_all only [norm_zero, le_refl]

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
