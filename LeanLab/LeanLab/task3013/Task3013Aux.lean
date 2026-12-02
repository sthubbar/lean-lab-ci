/-
Open Math OS branch repair, task3013, free-nv-glm5/task3013.
The FREE branch left five `have ... := by sorry` steps inside the two LEAF proofs of
`LeanLab.ChenExplicit.DecompJ201SplitT51`, which makes an existing file gain a sorry. The
existing file is restored to its main content and the auxiliary arithmetic those steps needed is
proved here, in a new file, one theorem per step, so the LEAF proofs can use them instead.

The four facts are the ones `eq69_lower` and `eq79_bound` of
`LeanLab.ChenExplicit.SplitJ201T51` use on the way: `exp 36 < log N` and `0 < log N` from the
height hypothesis `exp (exp 36) < N`, `1 < s` from the lower end of the range eq 64 for `s`,
and `0 < log D` from `log D = s log z` with `s > 1`.
-/
import LeanLab.ChenExplicit.DecompJ201SplitT51

open Real

namespace LeanLab.ChenExplicit.Task3013
open LeanLab.ChenExplicit LeanLab.ChenExplicit.Yamada

/-- `exp 36 < log N` for every `N` with `exp (exp 36) < N`: the height hypothesis of Yamada eq 56
read through `log`, so that `log N` dominates every constant of the paper's error terms. -/
theorem exp36_lt_log (N : ℕ) (hN : exp (exp 36) < (N : ℝ)) : exp 36 < log (N : ℝ) := by
  have h1 : 0 < exp (exp 36) := exp_pos _
  have h2 : log (exp (exp 36)) < log (N : ℝ) := log_lt_log h1 hN
  rwa [log_exp] at h2

/-- `0 < log N` for every `N` with `exp (exp 36) < N`, the positivity every division by `log N`
in eq 69 and eq 79 needs. -/
theorem log_pos_of_exp_exp36_lt (N : ℕ) (hN : exp (exp 36) < (N : ℝ)) : 0 < log (N : ℝ) :=
  lt_trans (exp_pos 36) (exp36_lt_log N hN)

/-- The range eq 64 for `s` sits strictly above `1`: with `L = log N > exp 36`,
`8 (32 log L + 50)/L < 3`, because `log L ≤ 2 √L` and `√L ≥ 172` once `L ≥ 172² = 29584`. -/
theorem one_lt_s (N : ℕ) (hN : exp (exp 36) < (N : ℝ)) {s : ℝ}
    (hs : 4 - 8 * (32 * log (log (N : ℝ)) + 50) / log (N : ℝ) < s) : 1 < s := by
  have hL0 : 0 < log (N : ℝ) := log_pos_of_exp_exp36_lt N hN
  have hL36 : exp 36 < log (N : ℝ) := exp36_lt_log N hN
  set L := log (N : ℝ) with hLdef
  -- `2 ^ 36 < exp 36`, so `L` is far past `172 ^ 2 = 29584`
  have hpow : (2 : ℝ) ^ 36 < exp 36 := by
    have h1 : exp 36 = exp 1 ^ 36 := by
      have h := Real.exp_nat_mul 1 36
      simpa using h
    rw [h1]
    exact pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num : (36 : ℕ) ≠ 0)
  have h29584 : (29584 : ℝ) ≤ L := by
    have : (29584 : ℝ) < exp 36 := by
      have : (29584 : ℝ) < (2 : ℝ) ^ 36 := by norm_num
      linarith
    linarith
  -- `log L ≤ 2 √L`
  have hlog : log L ≤ 2 * L ^ ((1 : ℝ) / 2) := by
    have h1 : log L ≤ L ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
      Real.log_le_rpow_div hL0.le (by norm_num)
    have h2 : L ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) = 2 * L ^ ((1 : ℝ) / 2) := by ring
    linarith
  -- `√L ≥ 172`
  have ht : (172 : ℝ) ≤ L ^ ((1 : ℝ) / 2) := by
    have hsq : (172 : ℝ) ^ 2 ≤ L := by
      have h172 : (172 : ℝ) ^ 2 = 29584 := by norm_num
      linarith
    calc (172 : ℝ) = Real.sqrt ((172 : ℝ) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hsq
      _ = L ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow L
  -- `t ^ 2 = L` for `t = √L`
  have htsq : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
    rw [← Real.rpow_add hL0]
    norm_num
  -- `512 t + 400 < 3 t ^ 2` for `t ≥ 172`
  have hquad : 512 * L ^ ((1 : ℝ) / 2) + 400 < 3 * L := by
    nlinarith [sq_nonneg (L ^ ((1 : ℝ) / 2) - 172), ht]
  -- divide `256 log L + 400 < 3 L` by `L`
  have hsmall : 8 * (32 * log L + 50) / L < 3 := by
    rw [div_lt_iff₀ hL0]
    linarith
  linarith

/-- `0 < log D` for `log D = s log z` with `s > 1` and `z = N^{1/8}`, `exp (exp 36) < N`: the
positivity of the sieve level `log D` used throughout eq 69. -/
theorem log_D_pos (N : ℕ) (hN : exp (exp 36) < (N : ℝ)) {D s : ℝ} (hs1 : 1 < s)
    (hD : log D = s * log (zN N)) : 0 < log D := by
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (exp_pos _) hN
  have hL0 : 0 < log (N : ℝ) := log_pos_of_exp_exp36_lt N hN
  have hz : 0 < log (zN N) := by
    rw [zN, Real.log_rpow hNpos]
    positivity
  rw [hD]
  exact mul_pos (by linarith) hz

end LeanLab.ChenExplicit.Task3013
