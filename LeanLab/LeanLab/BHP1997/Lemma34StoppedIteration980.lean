/-
P0069 page 50. Exact finite expansion of the small-prime term of Lemma 34.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompC165dBase312

namespace LeanLab.BHP1997.DecompC165d

open scoped BigOperators

/-- Sum a terminal weight over decreasing prime chains whose running product stays below the threshold.
This is the continuing branch of the iteration in P0069 page 50. -/
noncomputable def l34sChainSum (w Z : ℝ) (F : ℕ → ℕ → ℝ → ℝ) :
    ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, k, n, z => if (k : ℝ) < Z then F k n z else 0
  | j + 1, k, n, z =>
    if (k : ℝ) < Z then
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        l34sChainSum w Z F j (k * p) (n / p) p
    else 0

/-- If even the product of the lower bounds reaches the threshold, no chain of this depth contributes.
P0069 page 50, termination of the small-prime iteration. -/
theorem l34s_chain_vanish (w Z : ℝ) (hw : 0 ≤ w) (F : ℕ → ℕ → ℝ → ℝ)
    (d k n : ℕ) (z : ℝ) (hZ : Z ≤ (k : ℝ) * w ^ d) :
    l34sChainSum w Z F d k n z = 0 := by
  induction d generalizing k n z with
  | zero =>
      simp only [l34sChainSum, ite_eq_right (not_lt.mpr (by simpa using hZ))]
  | succ d ih =>
      rw [l34sChainSum]
      split_ifs with hk
      · refine Finset.sum_eq_zero fun p hp => ?_
        refine ih (k * p) (n / p) p ?_
        rw [Nat.cast_mul]
        have hpw := (Finset.mem_filter.mp hp).2.1
        calc
          Z ≤ (k : ℝ) * w ^ (d + 1) := hZ
          _ = (k : ℝ) * w * w ^ d := by rw [pow_succ]; ring
          _ ≤ (k : ℝ) * (p : ℝ) * w ^ d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw (Nat.cast_nonneg _))
              (pow_nonneg hw _)
      · rfl

/-- The part of a Buchstab step whose prime product reaches the threshold for the first time.
P0069 page 50, the terminating branch of the iteration. -/
noncomputable def l34sStopped (w Z : ℝ) (k n : ℕ) (z : ℝ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
    if Z ≤ ((k * p : ℕ) : ℝ) then upperRough (n / p) p else 0

/-- At every continuing depth, Buchstab's identity splits the constant-cutoff sum into the
variable-cutoff sum, the next continuing sum and the threshold-crossing sum. P0069 page 50. -/
theorem l34s_chain_step (w Z : ℝ)
    (j k n : ℕ) (z : ℝ) (hwz : w ≤ z) :
    l34sChainSum w Z (fun _ r _ => upperRough r w) j k n z =
      l34sChainSum w Z (fun _ r u => upperRough r u) j k n z +
      l34sChainSum w Z (fun _ r u => upperRough r u) (j + 1) k n z +
      l34sChainSum w Z (l34sStopped w Z) j k n z := by
  induction j generalizing k n z with
  | zero =>
      by_cases hk : (k : ℝ) < Z
      · simp only [l34sChainSum, hk, ite_true, l34sStopped]
        have hsplit :
            (∑ p ∈ n.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
                if ((k * p : ℕ) : ℝ) < Z then upperRough (n / p) p else 0) +
            (∑ p ∈ n.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
                if Z ≤ ((k * p : ℕ) : ℝ) then upperRough (n / p) p else 0) =
            ∑ p ∈ n.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
              upperRough (n / p) p := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rcases lt_or_ge ((k : ℝ) * (p : ℝ)) Z with hp | hp
          · simp [hp, not_le.mpr hp]
          · simp [hp, not_lt.mpr hp]
        linarith [upper_rough_buchstab_step n hwz]
      · simp [l34sChainSum, hk]
  | succ j ih =>
      by_cases hk : (k : ℝ) < Z
      · simp only [l34sChainSum, hk, ite_true]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        exact ih (k * p) (n / p) p (Finset.mem_filter.mp hp).2.1
      · simp [l34sChainSum, hk]

/-- The initial small-prime sum is the alternating sum of the constant-cutoff and
threshold-crossing contributions over the depths before termination. P0069 page 50. -/
theorem l34s_chain_expand (w Z : ℝ)
    (hw : 0 ≤ w) (hwZ : w ≤ Z) (hZ : 1 < Z) (D n : ℕ) (hD : Z ≤ w ^ (D + 1)) :
    (∑ p ∈ n.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z), upperRough (n / p) p) =
      ∑ j ∈ Finset.range D, (-1 : ℝ) ^ j *
        (l34sChainSum w Z (fun _ r _ => upperRough r w) (j + 1) 1 n Z -
          l34sChainSum w Z (l34sStopped w Z) (j + 1) 1 n Z) := by
  let R (j : ℕ) := l34sChainSum w Z (fun _ r u => upperRough r u) j 1 n Z
  have hz : R (D + 1) = 0 :=
    l34s_chain_vanish w Z hw _ _ 1 n Z (by simpa using hD)
  have hR : R 1 =
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z), upperRough (n / p) p := by
    simp only [R, l34sChainSum, Nat.cast_one, hZ, ite_true, one_mul]
    rw [← Finset.sum_filter, Finset.filter_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    tauto
  rw [← hR]
  symm
  calc
    _ = ∑ j ∈ Finset.range D,
        ((-1 : ℝ) ^ j * R (j + 1) - (-1 : ℝ) ^ (j + 1) * R (j + 1 + 1)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have he := l34s_chain_step w Z (j + 1) 1 n Z hwZ
      have hdiff :
          l34sChainSum w Z (fun _ r _ => upperRough r w) (j + 1) 1 n Z -
            l34sChainSum w Z (l34sStopped w Z) (j + 1) 1 n Z =
          R (j + 1) + R (j + 1 + 1) := by
        dsimp [R]
        linarith
      rw [hdiff, pow_succ]
      ring
    _ = R 1 - (-1 : ℝ) ^ D * R (D + 1) := by
      simpa only [pow_zero, one_mul] using
        Finset.sum_range_sub' (fun j => (-1 : ℝ) ^ j * R (j + 1)) D
    _ = R 1 := by rw [hz, mul_zero, sub_zero]

/-- The choice of depth on P0069 page 50 gives a prime product at least the stopping threshold. -/
theorem l34s_threshold_of_depth {x ε : ℝ} (hx : 1 < x) {D : ℕ}
    (hD : (11 / 20 + ε) * ε * Real.log x ^ (1 / 10 : ℝ) ≤ (D : ℝ)) :
    (x ^ (11 / 20 + ε)) ^ ε ≤ (Real.exp (Real.log x ^ (9 / 10 : ℝ))) ^ D := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hsplit : Real.log x ^ (1 / 10 : ℝ) * Real.log x ^ (9 / 10 : ℝ) = Real.log x := by
    rw [← Real.rpow_add hL]
    norm_num
  rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx0 _), Real.log_rpow hx0,
    ← Real.exp_nat_mul, Real.exp_le_exp]
  calc
    (11 / 20 + ε) * Real.log x * ε =
        (11 / 20 + ε) * (Real.log x ^ (1 / 10 : ℝ) * Real.log x ^ (9 / 10 : ℝ)) * ε := by rw [hsplit]
    _ = ((11 / 20 + ε) * ε * Real.log x ^ (1 / 10 : ℝ)) * Real.log x ^ (9 / 10 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hL.le _)

/-- The small-prime coefficient in display 5.1 is a finite signed sum of the two terminal families.
At the cutoff from P0069 page 25, the explicit logarithmic depth suffices. P0069 page 50. -/
theorem l34s_small_coefficient_expansion
    {x ε : ℝ} (hx : 1 < x) (hε : 0 < ε)
    (hwZ : Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (x ^ (11 / 20 + ε)) ^ ε)
    (a : ℕ → ℝ) (m : ℕ) :
    let Y : ℝ := x ^ (11 / 20 + ε)
    let w : ℝ := Real.exp (Real.log x ^ (9 / 10 : ℝ))
    let Z : ℝ := Y ^ ε
    let D : ℕ := ⌈(11 / 20 + ε) * ε * Real.log x ^ (1 / 10 : ℝ)⌉₊
    let F : Finset ℕ := m.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))
    (∑ n ∈ F, a n * ∑ p ∈ (m / n).primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < Z), upperRough (m / n / p) p) =
      ∑ j ∈ Finset.range D, (-1 : ℝ) ^ j * ∑ n ∈ F, a n *
        (l34sChainSum w Z (fun _ r _ => upperRough r w) (j + 1) 1 (m / n) Z -
          l34sChainSum w Z (l34sStopped w Z) (j + 1) 1 (m / n) Z) := by
  intro Y w Z D F
  have hZ : 1 < Z := Real.one_lt_rpow (Real.one_lt_rpow hx (by linarith)) hε
  have hD : Z ≤ w ^ (D + 1) := by
    refine l34s_threshold_of_depth hx ?_
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ D)
  calc
    _ = ∑ n ∈ F, a n * ∑ j ∈ Finset.range D, (-1 : ℝ) ^ j *
        (l34sChainSum w Z (fun _ r _ => upperRough r w) (j + 1) 1 (m / n) Z -
          l34sChainSum w Z (l34sStopped w Z) (j + 1) 1 (m / n) Z) := by
      refine Finset.sum_congr rfl fun n _ => congrArg (fun v : ℝ => a n * v) ?_
      exact l34s_chain_expand w Z (Real.exp_pos _).le hwZ hZ D (m / n) hD
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun n _ => ?_
      ring

/-- The paper depth is bounded by the logarithm for the small epsilon used in Lemma 34. -/
theorem l34s_depth_le_log {x ε : ℝ} (hx : Real.exp 2 ≤ x)
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    (⌈(11 / 20 + ε) * ε * Real.log x ^ (1 / 10 : ℝ)⌉₊ : ℝ) ≤ Real.log x := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hL : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hpow : Real.log x ^ (1 / 10 : ℝ) ≤ Real.log x := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log x)
        (by norm_num : (1 / 10 : ℝ) ≤ 1))
  have hcoeff : (11 / 20 + ε) * ε ≤ 1 / 2 := by
    have h1 : 11 / 20 + ε ≤ (1 : ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_right h1 hε.le).trans (by linarith)
  have hcoeff0 : 0 ≤ (11 / 20 + ε) * ε := by positivity
  have hterm0 : 0 ≤ (11 / 20 + ε) * ε * Real.log x ^ (1 / 10 : ℝ) :=
    mul_nonneg hcoeff0 (Real.rpow_nonneg (by linarith) _)
  have hterm : (11 / 20 + ε) * ε * Real.log x ^ (1 / 10 : ℝ) ≤ Real.log x / 2 := by
    calc
      _ ≤ (11 / 20 + ε) * ε * Real.log x := mul_le_mul_of_nonneg_left hpow hcoeff0
      _ ≤ 1 / 2 * Real.log x := mul_le_mul_of_nonneg_right hcoeff (by linarith)
      _ = _ := by ring
  exact (Nat.ceil_lt_add_one hterm0).le.trans (by linarith)

end LeanLab.BHP1997.DecompC165d
