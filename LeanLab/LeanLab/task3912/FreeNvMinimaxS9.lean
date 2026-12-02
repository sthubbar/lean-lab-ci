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
  classical
  let r := 2 * k
  let p : ℕ := 2 ^ r
  let c : ℝ := (p : ℝ)
  let K : ℝ := 2 ^ p
  refine ⟨c, by positivity, K, 3, ?_⟩
  intro q T X hT hX
  have hX3 : 3 ≤ X := le_trans (by norm_num) hX
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX3
  have hMpos : 0 < Nat.floor X := Nat.floor_pos hXpos
  have hMone : 1 ≤ Nat.floor X := hMpos
  have hMX : (Nat.floor X : ℝ) ≤ X := by exact_mod_cast Nat.floor_le hXpos
  have hlog3 : 1 ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)).mpr Real.exp_one_lt_three.le
  have hlogX : 1 ≤ Real.log X :=
    hlog3.trans (Real.log_le_log (by norm_num) hX3)
  have hlogM : Real.log (Nat.floor X : ℝ) ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast hMpos) hMX
  have hbase : 1 + Real.log (Nat.floor X : ℝ) ≤ 2 * Real.log X := by linarith
  have hA : ∑ n ∈ Finset.Icc 1 (Nat.floor X),
      ((Nat.divisors n).card : ℝ) ^ r / n ≤ (2 * Real.log X) ^ p := by
    have h := LeanLab.Akeno2026.DecompJ267.divisorHarmonic_log_bound221 r (Nat.floor X)
    rw [LeanLab.Akeno2026.DecompJ267.divisorHarmonic221] at h
    calc
      _ ≤ (1 + Real.log (Nat.floor X : ℝ)) ^ p := by
        simpa only [p, Real.rpow_natCast] using h
      _ ≤ (2 * Real.log X) ^ p := by
        exact pow_le_pow_left₀ (by linarith) hbase p
  have hterm : ∀ n ∈ Finset.Icc 1 (Nat.floor X),
      ((q : ℝ) * T + n) * ((Nat.divisors n).card : ℝ) ^ r *
          (n : ℝ) ^ (-2 * (1 / 2 : ℝ)) ≤
        ((q : ℝ) * T + X) * (((Nat.divisors n).card : ℝ) ^ r / (n : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnreal1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnrealpos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hnreal1
    have hnX : (n : ℝ) ≤ X := by
      exact_mod_cast ((Finset.mem_Icc.mp hn).2.trans hMX)
    have hqT : 0 ≤ (q : ℝ) * T := by positivity
    have hexp : -2 * (1 / 2 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg hnrealpos]
    have htau : 0 ≤ ((Nat.divisors n).card : ℝ) ^ r := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc
    ∑ n ∈ Finset.Icc 1 (Nat.floor X),
        ((q : ℝ) * T + n) * ((Nat.divisors n).card : ℝ) ^ r *
          (n : ℝ) ^ (-2 * (1 / 2 : ℝ))
        ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor X),
          ((q : ℝ) * T + X) * (((Nat.divisors n).card : ℝ) ^ r / (n : ℝ)) :=
      Finset.sum_le_sum hterm
    _ = ((q : ℝ) * T + X) * ∑ n ∈ Finset.Icc 1 (Nat.floor X),
          ((Nat.divisors n).card : ℝ) ^ r / (n : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ ≤ ((q : ℝ) * T + X) * (2 * Real.log X) ^ p :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    _ = K * ((q : ℝ) * T + X) * Real.log X ^ c := by
      dsimp [K, c, p]
      rw [mul_pow, ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.log X)]
      congr 1
      ring

end

end LeanLab.Task3912
