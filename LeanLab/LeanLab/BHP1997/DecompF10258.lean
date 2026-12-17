/-
SPLIT of route1207_np_prefix_h for FREE-nv-1 task10258.

The one-prime Buchstab piece is first reindexed as a sum over its prime variable and a rough
cofactor. The nonprincipal estimate is applied to each cofactor with one extra logarithm saved.
The outer reciprocal sum is bounded by a harmonic sum, and the extra logarithm is then absorbed.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Route1207UpslackNonprincipalPrefix

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: Reindex the one-prime Buchstab sum as a finite sum over the prime variable followed
by the rough cofactor. The two interval conditions on the product are preserved exactly. -/
theorem leaf_f10258_h_prime_cofactor
    (ε : ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) :
    ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((upperH ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) =
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊).filter (fun p : ℕ =>
          p.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
        χ (p : ZMod q) *
          ∑ n ∈ (Finset.Icc 1 (⌊2 * x ^ (11 / 20 + ε)⌋₊ / p)).filter (fun n : ℕ =>
              ⌊x ^ (11 / 20 + ε)⌋₊ < p * n ∧ ((p * n : ℕ) : ℝ) ≤ t),
            ((upperRough n ((x ^ (11 / 20 + ε)) ^ upperC1 ε) : ℝ) : ℂ) *
              χ (n : ZMod q) := by
  sorry

/-- LEAF: For each admissible prime, bound the nonprincipal character sum over its rough
cofactor. One extra power of the logarithm is saved for the outer prime sum. -/
theorem leaf_f10258_inner_rough_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ p ∈ (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊).filter (fun p : ℕ =>
          p.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
        ‖∑ n ∈ (Finset.Icc 1 (⌊2 * x ^ (11 / 20 + ε)⌋₊ / p)).filter (fun n : ℕ =>
            ⌊x ^ (11 / 20 + ε)⌋₊ < p * n ∧ ((p * n : ℕ) : ℝ) ≤ t),
          ((upperRough n ((x ^ (11 / 20 + ε)) ^ upperC1 ε) : ℝ) : ℂ) *
            χ (n : ZMod q)‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) * (p : ℝ)⁻¹ := by
  sorry

/-- LEAF: Bound the reciprocal sum over the admissible prime support by a constant times
the logarithm of x. The larger integer harmonic sum gives this weaker scalar estimate. -/
theorem leaf_f10258_prime_reciprocal_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C ≤ x →
      ∑ p ∈ (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊).filter (fun p : ℕ =>
          p.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
        (p : ℝ)⁻¹ ≤ C * Real.log x := by
  sorry

/-- The one-prime nonprincipal prefix estimate, assembled from the prime-cofactor identity,
the uniform cofactor estimate and the outer reciprocal estimate. -/
theorem route1207_np_prefix_h_F10258
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) → ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t), ((upperH ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨Ci, hCi, hi⟩ := leaf_f10258_inner_rough_bound hε hε8 hA
  obtain ⟨Cs, hCs, hs⟩ := leaf_f10258_prime_reciprocal_bound hε hε8
  let M : ℝ := max (max Ci Cs) 8
  refine ⟨max M (Ci * Cs), ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hxM : M ≤ x := le_trans (le_max_left _ _) hx
  have hxi : Ci ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxs : Cs ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx8 : 8 ≤ x := le_trans (le_max_right _ _) hxM
  have hx0 : 0 < x := by linarith
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (Real.exp_one_lt_three.le).trans (by linarith)
  have hlog0 : 0 < Real.log x := by linarith
  rw [leaf_f10258_h_prime_cofactor ε hx0 t q χ]
  calc
    ‖∑ p ∈ (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊).filter (fun p : ℕ =>
          p.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
        χ (p : ZMod q) *
          ∑ n ∈ (Finset.Icc 1 (⌊2 * x ^ (11 / 20 + ε)⌋₊ / p)).filter (fun n : ℕ =>
              ⌊x ^ (11 / 20 + ε)⌋₊ < p * n ∧ ((p * n : ℕ) : ℝ) ≤ t),
            ((upperRough n ((x ^ (11 / 20 + ε)) ^ upperC1 ε) : ℝ) : ℂ) *
              χ (n : ZMod q)‖
      ≤ ∑ p ∈ (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊).filter (fun p : ℕ =>
          p.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          Ci * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) * (p : ℝ)⁻¹ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        have hinner := hi x hxi q hq hqx χ hχ t ht p hp
        have hp0 : 0 < p := by
          have hp' := (Finset.mem_filter.mp hp).2.1
          exact hp'.pos
        have hscale : 0 ≤ Ci * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) * (p : ℝ)⁻¹ := by
          positivity
        rw [norm_mul]
        calc
          ‖χ (p : ZMod q)‖ *
              ‖∑ n ∈ (Finset.Icc 1 (⌊2 * x ^ (11 / 20 + ε)⌋₊ / p)).filter (fun n : ℕ =>
                  ⌊x ^ (11 / 20 + ε)⌋₊ < p * n ∧ ((p * n : ℕ) : ℝ) ≤ t),
                ((upperRough n ((x ^ (11 / 20 + ε)) ^ upperC1 ε) : ℝ) : ℂ) *
                  χ (n : ZMod q)‖
            ≤ 1 * (Ci * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) * (p : ℝ)⁻¹) :=
              mul_le_mul (χ.norm_le_one _) hinner (norm_nonneg _) zero_le_one
          _ = Ci * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) * (p : ℝ)⁻¹ := one_mul _
    _ = Ci * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) *
          ∑ p ∈ (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊).filter (fun p : ℕ =>
            p.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε), (p : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ Ci * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) * (Cs * Real.log x) := by
        exact mul_le_mul_of_nonneg_left (hs x hxs) (by positivity)
    _ = (Ci * Cs) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        have hpow : Real.log x ^ (-(A + 1)) * Real.log x = Real.log x ^ (-A) := by
          rw [← Real.rpow_one (Real.log x), ← Real.rpow_add hlog0]
          congr 1
          ring
        calc
          Ci * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) * (Cs * Real.log x) =
              (Ci * Cs) * x ^ (11 / 20 + ε) *
                (Real.log x ^ (-(A + 1)) * Real.log x) := by ring
          _ = (Ci * Cs) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by rw [hpow]
    _ ≤ max M (Ci * Cs) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hY0.le)
          (Real.rpow_nonneg hlog0.le _)

#eval (Finset.Icc 1 12).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ p < 12)

end LeanLab.BHP1997.DecompC165d
