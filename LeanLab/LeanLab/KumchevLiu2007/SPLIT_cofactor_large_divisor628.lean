/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_cofactor_case3_perron628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 12 Case 3. Sum over the dyadic prefix blocks below V.
The block count costs two extra logarithmic powers after removing the
four comparisons by cofactor_case3_perron628. CONDITIONAL ON the
supplied uniform type II estimate. -/
theorem cofactor_large_divisor628 {X Y H α z Z M D V P P' E : ℝ}
    (hX : 3 ≤ X) (hY : 1 ≤ Y) (hab : Y / 4 ≤ Y - H) (hYX : Y ≤ X) (hz : 0 < z) (hV : 1 < V) (hVD : V ≤ D)
    (hPz : P * z ≤ V) (hP' : 2 * P' ≤ P) (hE : 0 ≤ E)
    (hTypeII : ∀ R : ℝ, P' < R → R ≤ V → ∀ a b : ℕ → ℂ, a 0 = 0 → (∀ m : ℕ, ‖a m‖ ≤ 1) →
      (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
      cofactorEnergy Y H α (Y / 4) (Y - H)
        (fun n => ∑ e ∈ n.divisors.filter (fun e : ℕ => R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R),
          a e * b (n / e)) ≤ E) :
    cofactorEnergy Y H α (Y / 4) (Y - H) (cofactorMoebiusWeight z Z M D) ≤
      (9 * 5 ^ (8 : ℕ)) * Real.log X ^ (10 : ℕ) * E := by
  have hL : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith : 0 < X)]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨J, hJ, hJL⟩ := cofactor_dyadic_count hX
  have hs : Real.sqrt Y < (2 : ℝ) ^ J := by
    apply lt_of_le_of_lt _ hJ
    apply (Real.sqrt_le_left (by linarith : 0 ≤ X)).2
    nlinarith
  have hnJ : ∀ n ∈ squareWindow Y, n < 2 ^ J := by
    intro n hn
    have hh : (n : ℝ) < (2 : ℝ) ^ J := ((Finset.mem_filter.mp hn).2.2).trans hs
    exact_mod_cast hh
  have hblocks : ∀ j : ℕ, cofactorEnergy Y H α (Y / 4) (Y - H)
      (cofactorPrefixWeight z Z M D V ((2 : ℝ) ^ j)) ≤ ((J : ℝ) + 2) ^ 8 * E := by
    intro j
    by_cases hR : P' < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < V
    · exact cofactor_case3_perron628 Y H α z Z M D V ((2 : ℝ) ^ j) E J hY hab hs hE
        (hTypeII _ hR.1 hR.2.le)
    · push Not at hR
      have hzero : ∀ n, cofactorPrefixWeight z Z M D V ((2 : ℝ) ^ j) n = 0 :=
        cofactorPrefixWeight_eq_zero hz hPz (by
          rcases le_or_gt ((2 : ℝ) ^ j) P' with hr | hr
          · left
            linarith
          · exact Or.inr (hR hr))
      simp only [cofactorEnergy, quadraticEnergy, hzero, zero_mul, Finset.sum_const_zero, norm_zero,
        zero_pow (show (2 : ℕ) ≠ 0 by norm_num), intervalIntegral.integral_zero]
      positivity
  have hsum : ∀ t : ℝ, (∑ n ∈ (squareWindow Y).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
      cofactorMoebiusWeight z Z M D n *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) =
    ∑ n ∈ (squareWindow Y).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
      (∑ j ∈ Finset.range J, cofactorPrefixWeight z Z M D V ((2 : ℝ) ^ j) n) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) := by
    intro t
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [cofactorMoebiusWeight_eq_prefix z Z M D V J n hV hVD
      (hnJ n (Finset.mem_filter.mp hn).1)]
  unfold cofactorEnergy quadraticEnergy
  simp only [hsum]
  refine (dyadic_mean_square_le (squareWindow Y) J
    (fun j => cofactorPrefixWeight z Z M D V ((2 : ℝ) ^ j))
    (fun n => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H (Y / 4) (Y - H) (((J : ℝ) + 2) ^ 8 * E) hab
    (fun j _ => hblocks j)).trans ?_
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have h1 : (J : ℝ) ^ 2 ≤ (3 * Real.log X) ^ 2 := by gcongr
  have h2 : ((J : ℝ) + 2) ^ 8 ≤ (5 * Real.log X) ^ 8 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) 8
  calc
    _ ≤ (3 * Real.log X) ^ 2 * ((5 * Real.log X) ^ 8 * E) := by gcongr
    _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
