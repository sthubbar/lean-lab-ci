/-
P0068 Zhan 1991, page 268 second line with page 266 display (3.13), read for (3.12) by page 269:
the three steps that the branch free-nv-minimax/task3912 wrote into the existing file
Zhan1991/SPLIT_mvFJ_312_S9.lean, moved here so that the existing file gains no sorry. Each step
is a LEAF. The branch stopped before assembling the leaf `FJ_dirpoly_312_leaf_S9` of that existing
file from them, and this repair lands the decomposition as it stands and adds no new mathematics.
Source: papers/P0068.pdf, journal pages 262, 266 and 268, pdf pages 4, 8 and 10. AI-written Lean
code, Claude, checked only by the Lean kernel. Binary Goldbach is OPEN.
-/
import LeanLab.Zhan1991.SPLIT_mvFJ_312_S9
import LeanLab.Akeno2026.DecompJ267

namespace LeanLab.Task3912
open LeanLab.Zhan1991

noncomputable section

/-- LEAF: page 264 display (3.6) with page 263: every factor `f_j` of display (3.6) is a finite
Dirichlet polynomial with support in `(N_j, 2N_j]` and coefficients `a_j(n)` bounded by
`(log N)^{c_1}`, since `a_j(n)` is `log n`, `1` or `μ(n)`. -/
theorem fj_single_poly_S9 :
    ∃ c1 N₀ : ℝ, 0 ≤ c1 ∧ ∀ (N : ℕ) (Nv : Fin 20 → ℝ) (j : Fin 20),
      N₀ ≤ N → Cond35 N Nv →
      ∃ (Mj Nj : ℕ) (a : ℕ → ℂ),
        (∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
          fj (j.val + 1) (Nv j) χ s =
            ∑ n ∈ Finset.Icc (Mj + 1) (Mj + Nj), a n * χ n * (n : ℂ) ^ (-s)) ∧
        (∀ n, ‖a n‖ ≤ Real.log N ^ c1) ∧
        (Nj : ℝ) ≤ Nv j ∧ ((Mj + Nj : ℝ) ≤ 2 * Nv j) := by
  sorry

/-- LEAF: page 268 second line with page 266 display (3.13): the product over `j ∈ J` of the
single-factor polynomials is again a Dirichlet polynomial, with coefficients `b(n)` bounded by
`d_{|J|}(n) (log N)^{c_1}` and with support inside `(M, M + N']`, `N' ≤ 2^{|J|} Π_{j ∈ J} N_j`.
Class MEDIUM. -/
theorem prod_fj_poly_S9 :
    ∃ c1 N₀ : ℝ, 0 ≤ c1 ∧ ∀ (N : ℕ) (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)),
      N₀ ≤ N → Cond35 N Nv →
      ∃ (M Nn : ℕ) (b : ℕ → ℂ),
        (∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
          ∏ j ∈ J, fj (j.val + 1) (Nv j) χ s =
            ∑ n ∈ Finset.Icc (M + 1) (M + Nn), b n * χ n * (n : ℂ) ^ (-s)) ∧
        (∀ n, ‖b n‖ ≤ (Real.log N ^ c1) * (((Nat.divisors n).card : ℝ) ^ J.card)) ∧
        ((M + Nn : ℝ) ≤ (2 : ℝ) ^ J.card * ∏ j ∈ J, Nv j) := by
  sorry

/-- LEAF: page 266 display (3.13): the divisor moment bound `Σ_{n ≤ X} (qT + n) d_k(n)^2 n^{-1}
≤ K (qT + X) (log X)^{c}` for `T ≥ 1`, needed only for `k ≤ 20` and taken from `d(n)^{2k}`. The
exponent of the paper is named `c`. Class MEDIUM. -/
theorem divisor_moment_S9 (k : ℕ) (hk : k ≤ 20) :
    ∃ c K N₀ : ℝ, 0 ≤ c ∧ ∀ (q : ℕ) (T X : ℝ), 1 ≤ T → N₀ ≤ X →
      ∑ n ∈ Finset.Icc 1 (Nat.floor X),
        ((q : ℝ) * T + n) * (((Nat.divisors n).card : ℝ) ^ (2 * k)) *
          (n : ℝ) ^ (-2 * (1 / 2 : ℝ))
      ≤ K * ((q : ℝ) * T + X) * Real.log X ^ c := by
  obtain ⟨K, c, hK, hc, hb⟩ := LeanLab.Akeno2026.divisor_moment_log_budget221 (1 : ℝ) (2 * k)
  refine ⟨c, K, 2, hc, ?_⟩
  intro q T X hT hX
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hbX := hb X hX
  rw [Real.rpow_one] at hbX
  have hsum :
      ∑ n ∈ Finset.Icc 1 (Nat.floor X),
          ((q : ℝ) * T + n) * (((Nat.divisors n).card : ℝ) ^ (2 * k)) *
            (n : ℝ) ^ (-2 * (1 / 2 : ℝ))
        ≤ ((q : ℝ) * T + X) *
          ∑ n ∈ Finset.Icc 1 (Nat.floor X),
            (((Nat.divisors n).card : ℝ) ^ (2 * k)) / n := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hnX : (n : ℝ) ≤ X :=
      (by exact_mod_cast hn.2 : (n : ℝ) ≤ (Nat.floor X : ℕ)).trans (Nat.floor_le hX0)
    have hd0 : (0 : ℝ) ≤ ((Nat.divisors n).card : ℝ) ^ (2 * k) := by positivity
    have hpow : (n : ℝ) ^ (-2 * (1 / 2 : ℝ)) = 1 / (n : ℝ) := by
      rw [show -2 * (1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, one_div]
    have hdle : ((Nat.divisors n).card : ℝ) ^ (2 * k) ≤
        X * (((Nat.divisors n).card : ℝ) ^ (2 * k) / n) := by
      calc
        ((Nat.divisors n).card : ℝ) ^ (2 * k) =
            n * (((Nat.divisors n).card : ℝ) ^ (2 * k) / n) := by field_simp
        _ ≤ X * (((Nat.divisors n).card : ℝ) ^ (2 * k) / n) :=
          mul_le_mul_of_nonneg_right hnX (by positivity)
    rw [hpow]
    calc
      ((q : ℝ) * T + n) * (((Nat.divisors n).card : ℝ) ^ (2 * k)) * (1 / (n : ℝ)) =
          (q : ℝ) * T * (((Nat.divisors n).card : ℝ) ^ (2 * k) / n) +
            ((Nat.divisors n).card : ℝ) ^ (2 * k) := by field_simp; ring
      _ ≤ (q : ℝ) * T * (((Nat.divisors n).card : ℝ) ^ (2 * k) / n) +
            X * (((Nat.divisors n).card : ℝ) ^ (2 * k) / n) := add_le_add_left hdle _
      _ = ((q : ℝ) * T + X) * (((Nat.divisors n).card : ℝ) ^ (2 * k) / n) := by ring
  calc
    _ ≤ ((q : ℝ) * T + X) *
        ∑ n ∈ Finset.Icc 1 (Nat.floor X),
          (((Nat.divisors n).card : ℝ) ^ (2 * k)) / n := hsum
    _ ≤ ((q : ℝ) * T + X) * (K * Real.log X ^ c) :=
      mul_le_mul_of_nonneg_left hbX (by positivity)
    _ = K * ((q : ℝ) * T + X) * Real.log X ^ c := by ring

end

end LeanLab.Task3912
