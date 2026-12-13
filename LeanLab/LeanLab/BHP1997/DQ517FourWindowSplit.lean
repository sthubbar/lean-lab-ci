/-
Burst 2026-11-24, session S4, burst-20261124, unit S4-20. SPLIT of the LEAF
`DQ517Window.leaf_four_window` of `DQ517WindowSplit.lean`.
Source: P0069 Baker Harman Pintz 1997, page 51, display 5.17, the E4 term of b0: "a
straightforward consequence of the prime number theorem, with error term `Y exp(-ε L^(1/2))`",
applied to `p1` to `p4` and to the primes of the rough cofactor `n5`.

The cut is the one the lab already uses for the prefix form `leaf_four_rough_density`, in
`LowerPrincipal517g.four_rough_density_of_leaves`: the E4 sum is a family sum over prime
quadruples; the rough cofactor `n5` is replaced by its Buchstab density, and what remains is
the sum over the quadruples of that density. Here the error is `Y T0^(-5)` on every integer
subinterval of J, as display 5.17 needs, in place of a log power on prefixes:
* `leaf_rough_window`, LEAF, the rough cofactor step with error `b T0^(-6)`;
* `leaf_four_main_window`, LEAF, the outer prime step on subintervals with error `Y T0^(-5)`;
* `rough_family_density_sum_E`, PROVED, the summation of the rough step over the quadruples,
  the lemma `rough_family_density_sum` with a general error;
* `log_four_le_perronT0`, PROVED, the reciprocal sum `(1 + log 2Y)^4` is at most `T0`;
* `leaf_four_window_of_leaves`, PROVED from the two leaves, with exactly the statement of
  `leaf_four_window`, checked by the `example` at the end.

No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.DQ517WindowSplit
import LeanLab.BHP1997.LowerPrincipal517g

namespace LeanLab.BHP1997.DQ517FourWindow
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 LowerShortMeanSquare
open LeanLab.BHP1997.DQLowerExceptionalMeanSquare
open scoped BigOperators

/-! ### Lifted development: the Buchstab local density at stretched exponential precision

The Buchstab density chain of `RoughDensity517b`-`e` is proved there with a log power error on
every interval. The leaves of this file need the stronger stretched exponential error
`b exp(-N (log X)^(1/3))` of `DQ517StrongPNTInput.psi_error_stretched`. That chain is not in
this file's imports, so it is carried here as private lemmas, lifted verbatim from the lab's
`DQ517WindowLeaves` window work (branch `omos/BHP1997-DQ517WindowLeaves-b`), from the Chebyshev
theta form of the strong prime number theorem through the induction on the number of prime
factors to `rough_interval_density_exp`. All declarations are private. -/
section DensityExp
open MeasureTheory
open LeanLab.BHP1997.Decomp514a


/-- The Chebyshev theta function as a sum of `primeWeight m * log m`. -/
private theorem theta_sum_eq (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ m ∈ Finset.Ioc 0 n, primeWeight m * Real.log m := by
  rw [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold primeWeight
  split_ifs <;> simp

/-- The prime number theorem with a stretched exponential error in theta form. -/
private theorem theta_error_sharp (N : ℝ) :
    ∃ C X : ℝ, 0 < C ∧ ∀ x : ℝ, X ≤ x →
      |Chebyshev.theta x - x| ≤ C * x * Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) := by
  obtain ⟨C1, X1, hC1, hψ⟩ := DQ517StrongPNTInput.psi_error_stretched N
  set M := max 343 (max ((6 * |N|) ^ 3) 36) with hM
  refine ⟨max C1 0 + 4, Real.exp M + max X1 2 + 2, by positivity, fun x hx => ?_⟩
  have hXe : Real.exp M ≤ x := by
    have h2 : (0 : ℝ) ≤ max X1 2 + 2 := by positivity
    linarith
  have hXL : max X1 2 + 2 ≤ x := by
    have h1 : (0 : ℝ) ≤ Real.exp M := (Real.exp_pos M).le
    linarith
  have hx1 : 1 < x := by
    have h1 : (1 : ℝ) < Real.exp M := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith [le_max_left (343:ℝ) (max ((6 * |N|) ^ 3) 36)])
    linarith
  have hx0 : 0 < x := by linarith
  have hxX1 : X1 ≤ x := by
    have : X1 ≤ max X1 2 := le_max_left _ _
    linarith
  set L := Real.log x with hL
  have hL0 : 0 < L := Real.log_pos hx1
  have hMe : M ≤ L := by
    have h := Real.log_le_log (Real.exp_pos M) hXe
    rwa [Real.log_exp] at h
  have h343M : (343 : ℝ) ≤ M := le_max_left _ _
  have hL343 : 343 ≤ L := h343M.trans hMe
  have hcubeM : (6 * |N|) ^ 3 ≤ M :=
    (le_max_left ((6 * |N|) ^ 3) 36).trans (le_max_right 343 (max ((6 * |N|) ^ 3) 36))
  have hLcube : (6 * |N|) ^ 3 ≤ L := hcubeM.trans hMe
  have hu6 : 6 * |N| ≤ L ^ (1 / 3 : ℝ) := by
    have h1 : ((6 * |N|) ^ 3) ^ (1 / 3 : ℝ) ≤ L ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hLcube (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ 6 * |N|),
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hu0 : 0 ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL0.le _
  have hNL : N * L ^ (1 / 3 : ℝ) ≤ L / 6 := by
    have h4 : 6 * (|N| * L ^ (1 / 3 : ℝ)) ≤ L := by
      have h5 : 6 * (|N| * L ^ (1 / 3 : ℝ)) ≤ L ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hu6 hu0
        calc 6 * (|N| * L ^ (1 / 3 : ℝ)) = (6 * |N|) * L ^ (1 / 3 : ℝ) := by ring
          _ ≤ L ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := hm
      calc 6 * (|N| * L ^ (1 / 3 : ℝ)) ≤ L ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := h5
        _ = L ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = L := Real.rpow_one L
    have h6 : N * L ^ (1 / 3 : ℝ) ≤ |N| * L ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self N) hu0
    linarith
  have hpoly : 2 * L ≤ Real.exp (L / 3) := by
    have h := Real.pow_div_factorial_le_exp (L / 3) (by positivity) 2
    have h2 : ((L / 3) ^ 2) / ((Nat.factorial 2 : ℕ) : ℝ) = L ^ 2 / 18 := by
      norm_num [Nat.factorial]; ring
    rw [h2] at h
    nlinarith
  have htwo : 2 * L ≤ Real.exp (L / 2 - N * L ^ (1 / 3 : ℝ)) := by
    refine hpoly.trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hxexp : x = Real.exp L := (Real.exp_log hx0).symm
  have hsq : Real.sqrt x = Real.exp (L / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0, hL]
    congr 1
    ring
  have hmain : 2 * Real.sqrt x * Real.log x ≤ x * Real.exp (-N * L ^ (1 / 3 : ℝ)) := by
    have hEN : Real.exp (L / 2) * Real.exp (L / 2 - N * L ^ (1 / 3 : ℝ)) =
        Real.exp (-N * L ^ (1 / 3 : ℝ)) * Real.exp L := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc 2 * Real.sqrt x * Real.log x = Real.exp (L / 2) * (2 * L) := by rw [hsq, hL]; ring
      _ ≤ Real.exp (L / 2) * Real.exp (L / 2 - N * L ^ (1 / 3 : ℝ)) := by
          gcongr
      _ = Real.exp (-N * L ^ (1 / 3 : ℝ)) * Real.exp L := hEN
      _ = x * Real.exp (-N * L ^ (1 / 3 : ℝ)) := by rw [hxexp, mul_comm]
  have hθ : |Chebyshev.theta x - x| ≤ |Chebyshev.theta x - Chebyshev.psi x| +
      |Chebyshev.psi x - x| := by
    rw [show Chebyshev.theta x - x = (Chebyshev.theta x - Chebyshev.psi x) +
      (Chebyshev.psi x - x) by ring]
    exact abs_add_le _ _
  have hψθ : |Chebyshev.theta x - Chebyshev.psi x| ≤ 2 * Real.sqrt x * Real.log x := by
    rw [abs_sub_comm]
    exact Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1.le
  have hpsi : |Chebyshev.psi x - x| ≤ C1 * x * Real.exp (-N * L ^ (1 / 3 : ℝ)) := by
    rw [hL]
    exact hψ x hxX1
  calc |Chebyshev.theta x - x| ≤ 2 * Real.sqrt x * Real.log x + C1 * x *
        Real.exp (-N * L ^ (1 / 3 : ℝ)) := hθ.trans (add_le_add hψθ hpsi)
    _ ≤ x * Real.exp (-N * L ^ (1 / 3 : ℝ)) + C1 * x *
        Real.exp (-N * L ^ (1 / 3 : ℝ)) := by gcongr
    _ = (C1 + 1) * (x * Real.exp (-N * L ^ (1 / 3 : ℝ))) := by ring
    _ ≤ (max C1 0 + 4) * (x * Real.exp (-N * L ^ (1 / 3 : ℝ))) := by
        have h4 : C1 + 1 ≤ max C1 0 + 4 := by
          have := le_max_left C1 0; linarith
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (max C1 0 + 4) * x * Real.exp (-N * L ^ (1 / 3 : ℝ)) := by ring

/-- Telescoping of first differences over an integer interval. -/
private theorem sum_Ico_telescope (f : ℕ → ℝ) (a : ℕ) : ∀ n : ℕ,
    ∑ k ∈ Finset.Ico a (a + n), (f k - f (k + 1)) = f a - f (a + n)
  | 0 => by simp
  | (n + 1) => by
    have h : a + (n + 1) = (a + n) + 1 := by ring
    rw [h, Finset.sum_Ico_succ_top (by omega), sum_Ico_telescope f a n]
    ring

/-- The total variation of `1 / log` over an integer interval above `3` is at most one. -/
private theorem variation_inv_log (P i : ℕ) (hP : 3 ≤ P) (hPi : P ≤ i) :
    ∑ k ∈ Finset.Ico P i, |1 / Real.log ((k + 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ)| ≤ 1 := by
  have hmono : ∀ k : ℕ, 2 ≤ k → 1 / Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log (k : ℝ) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hlt : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hlog' : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log hk0 hlt
    exact one_div_le_one_div_of_le hlog hlog'
  have hterm : ∀ k ∈ Finset.Ico P i,
      |1 / Real.log ((k + 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ)| =
        1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    obtain ⟨hk1, -⟩ := Finset.mem_Ico.mp hk
    have h2 : 2 ≤ k := by omega
    have hle := hmono k h2
    have hnn : (0 : ℝ) ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by linarith
    rw [abs_sub_comm, abs_of_nonneg hnn]
  rw [Finset.sum_congr rfl hterm]
  have hi : P + (i - P) = i := Nat.add_sub_of_le hPi
  have htel := sum_Ico_telescope (fun k => 1 / Real.log (k : ℝ)) P (i - P)
  rw [hi] at htel
  rw [htel]
  have hfl : 1 / Real.log (P : ℝ) ≤ 1 := by
    have h3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
    have h1 : 1 ≤ Real.log (P : ℝ) := by
      rw [← Real.log_exp 1]
      refine Real.log_le_log (Real.exp_pos 1) ?_
      have := Real.exp_one_lt_d9; linarith
    have h0 : 0 < Real.log (P : ℝ) := by linarith
    rw [div_le_one h0]; exact h1
  have hpos : 0 ≤ 1 / Real.log ((i : ℝ)) := by
    have hi3 : (3 : ℝ) ≤ (i : ℝ) := by
      have h1 : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
      have h2 : (P : ℝ) ≤ (i : ℝ) := by exact_mod_cast hPi
      linarith
    have : 0 < Real.log (i : ℝ) := Real.log_pos (by linarith)
    positivity
  linarith

/-- The function `t ↦ t * exp (-N' * (log t) ^ (1/3))` on `[1, T]` is at most one or its value
at the right end. -/
private theorem mul_exp_rpow_le_max {N' : ℝ} (hN' : 0 < N') {t T : ℝ} (ht : 1 ≤ t) (htT : t ≤ T) :
    t * Real.exp (-N' * Real.log t ^ (1 / 3 : ℝ)) ≤
      max 1 (T * Real.exp (-N' * Real.log T ^ (1 / 3 : ℝ))) := by
  have ht0 : 0 < t := by linarith
  have hT0 : 0 < T := by linarith
  set u := Real.log t with hu
  set U := Real.log T with hU
  set a := u ^ (1 / 3 : ℝ) with ha
  set b := U ^ (1 / 3 : ℝ) with hb
  have hu0 : 0 ≤ u := Real.log_nonneg ht
  have hU0 : 0 ≤ U := Real.log_nonneg (by linarith)
  have ha0 : 0 ≤ a := Real.rpow_nonneg hu0 _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hU0 _
  have huab : a ^ 3 = u := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hu0]; norm_num
  have hUab : b ^ 3 = U := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hU0]; norm_num
  have hle : a ≤ b := by
    have h1 : u ≤ U := by
      rw [hu, hU]; exact Real.log_le_log ht0 htT
    exact Real.rpow_le_rpow hu0 h1 (by norm_num)
  have ht_exp : t = Real.exp (a ^ 3) := by rw [huab, Real.exp_log ht0]
  have hT_exp : T = Real.exp (b ^ 3) := by rw [hUab, Real.exp_log hT0]
  have harg : -N' * Real.log t ^ (1 / 3 : ℝ) = -N' * a := by rw [← hu, ← ha]
  have hargT : -N' * Real.log T ^ (1 / 3 : ℝ) = -N' * b := by rw [← hU, ← hb]
  rw [ht_exp, harg, hT_exp, hargT]
  rcases le_or_gt (N' / 3) (a ^ 2) with hcase | hcase
  · -- large `a`: the exponent is monotone in `a`
    have hmono : a ^ 3 - N' * a ≤ b ^ 3 - N' * b := by
      have h1 : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) := by ring
      have h2 : 3 * a ^ 2 ≤ b ^ 2 + b * a + a ^ 2 := by nlinarith
      have h3 : 0 ≤ b - a := by linarith
      have h4 : N' * (b - a) ≤ (b - a) * 3 * a ^ 2 := by
        have : N' ≤ 3 * a ^ 2 := by linarith
        nlinarith
      have h5 : (b - a) * (3 * a ^ 2) ≤ (b - a) * (b ^ 2 + b * a + a ^ 2) := by
        exact mul_le_mul_of_nonneg_left h2 h3
      nlinarith
    calc Real.exp (a ^ 3) * Real.exp (-N' * a)
        = Real.exp (a ^ 3 - N' * a) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (b ^ 3 - N' * b) := Real.exp_le_exp.mpr hmono
      _ = Real.exp (b ^ 3) * Real.exp (-N' * b) := by rw [← Real.exp_add]; ring_nf
      _ ≤ max 1 (Real.exp (b ^ 3) * Real.exp (-N' * b)) := le_max_right _ _
  · -- small `a`: the exponent is nonpositive
    have hsmall : a ^ 3 - N' * a ≤ 0 := by
      have h2 : a ^ 2 * a = a ^ 3 := by ring
      nlinarith
    calc Real.exp (a ^ 3) * Real.exp (-N' * a)
        = Real.exp (a ^ 3 - N' * a) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hsmall
      _ = 1 := Real.exp_zero
      _ ≤ max 1 (Real.exp (b ^ 3) * Real.exp (-N' * b)) := le_max_left _ _

/-- Small values of `primeWeight k - 1 / log k`. -/
private theorem prime_weight_small : ∀ k : ℕ, k ≤ 4 →
    |primeWeight k - 1 / Real.log (k : ℝ)| ≤ 3 := by
  intro k hk
  have hpk1 : primeWeight k ≤ 1 := by unfold primeWeight; split_ifs <;> norm_num
  have hpk0 : 0 ≤ primeWeight k := by unfold primeWeight; split_ifs <;> norm_num
  have hlog : |1 / Real.log (k : ℝ)| ≤ 2 := by
    interval_cases k
    · simp
    · simp
    · have h1 : (0.5 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have h2 : 0 < Real.log 2 := by linarith
      have h3 : (Real.log 2)⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ h2]; nlinarith
      rw [abs_of_pos (by positivity), one_div]
      exact h3
    · have h1 : (1 : ℝ) ≤ Real.log 3 := by
        rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 3)]
        have := Real.exp_one_lt_d9; linarith
      have h2 : 0 < Real.log 3 := by linarith
      have h3 : 1 / Real.log (3 : ℝ) ≤ 2 := (div_le_iff₀ h2).mpr (by nlinarith)
      rw [abs_of_pos (by positivity)]
      simpa using h3
    · have h1 : (1 : ℝ) ≤ Real.log 4 := by
        rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 4)]
        have := Real.exp_one_lt_d9; linarith
      have h2 : 0 < Real.log 4 := by linarith
      have h3 : 1 / Real.log (4 : ℝ) ≤ 2 := (div_le_iff₀ h2).mpr (by nlinarith)
      rw [abs_of_pos (by positivity)]
      simpa using h3
  calc |primeWeight k - 1 / Real.log (k : ℝ)| ≤ |primeWeight k| + |1 / Real.log (k : ℝ)| :=
        abs_sub _ _
    _ ≤ 1 + 2 := by
        have : |primeWeight k| = primeWeight k := abs_of_nonneg hpk0
        rw [this]; linarith
    _ = 3 := by norm_num

set_option maxHeartbeats 2000000 in
/-- The prime number theorem with a stretched exponential error, in the discrete logarithmic
integral form, uniformly on integer intervals. -/
private theorem prime_prefix_level_exp {c : ℝ} (hc : 0 < c) (N : ℝ) (hN : 0 < N) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ X : ℝ, Cq ≤ X → ∀ Y : ℝ, X ^ c ≤ Y → Y ≤ X →
      ∀ L i : ℕ, L ≤ i → (i : ℝ) ≤ Y →
        |∑ k ∈ Finset.Ioc L i, (primeWeight k - 1 / Real.log (k : ℝ))| ≤
          Cq * Y * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  set N' := N / c ^ (1 / 3 : ℝ) + 1 with hN'def
  have hc3 : 0 < c ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc _
  have hN'pos : 0 < N' := by positivity
  have hN'c : N ≤ N' * c ^ (1 / 3 : ℝ) := by
    have h1 : (N / c ^ (1 / 3 : ℝ)) * c ^ (1 / 3 : ℝ) = N := by field_simp
    nlinarith [h1, hc3]
  obtain ⟨C1, X1, hC1, hθ⟩ := theta_error_sharp N'
  set K : ℝ := 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) + Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1))
    with hK
  refine ⟨K, by positivity, fun X hX Y hY hYX L i hLi hiY => ?_⟩
  have hXe : Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) ≤ X := by
    have h1 : Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) ≤ K := by
      rw [hK]
      have h2 : (0 : ℝ) ≤ 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) := by positivity
      linarith
    linarith
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXe
  have hL1 : 1 ≤ Real.log X := by
    have h1 : Real.exp 1 ≤ Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) :=
      Real.exp_le_exp.mpr (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left (2 : ℝ) _))
    have h2 := Real.log_le_log (Real.exp_pos 1) (h1.trans hXe)
    rwa [Real.log_exp] at h2
  have hX3 : (3 : ℝ) ≤ X := by
    have h2 : (2 : ℝ) ≤ Real.log X := by
      have h2' : (2 : ℝ) ≤ max 2 ((|N| / c + 1) ^ 3 + 1) := le_max_left (2 : ℝ) _
      have h3 : Real.exp 2 ≤ Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) :=
        Real.exp_le_exp.mpr h2'
      have h4 : Real.exp 2 ≤ X := le_trans h3 hXe
      have h5 := Real.log_le_log (Real.exp_pos 2) h4
      rwa [Real.log_exp] at h5
    have h3 : (7 : ℝ) ≤ Real.exp 2 := by
      have h4 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have h4 : X = Real.exp (Real.log X) := (Real.exp_log hX0).symm
    rw [h4]
    calc (3 : ℝ) ≤ Real.exp 2 := by linarith
      _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr h2
  set E := Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 c) hY
  have hY1 : 1 ≤ Y := le_trans (Real.one_le_rpow (by linarith) hc.le) hY
  -- `Y * E ≥ 1`
  have hLc : N * Real.log X ^ (1 / 3 : ℝ) ≤ c * Real.log X := by
    have hM : |N| / c + 1 ≤ Real.log X ^ (1 / 3 : ℝ) := by
      have h1 : max 2 ((|N| / c + 1) ^ 3 + 1) ≤ Real.log X := by
        have h2 : Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) ≤ X := hXe
        have h3 := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at h3
      have h3 : (|N| / c + 1) ^ 3 ≤ max 2 ((|N| / c + 1) ^ 3 + 1) := by
        have h4 : (|N| / c + 1) ^ 3 + 1 ≤ max 2 ((|N| / c + 1) ^ 3 + 1) := le_max_right _ _
        linarith
      have h4 : (|N| / c + 1) ^ 3 ≤ Real.log X := le_trans h3 h1
      have h5 : ((|N| / c + 1) ^ 3) ^ (1 / 3 : ℝ) ≤ Real.log X ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ |N| / c + 1),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h5
      exact h5
    set M := Real.log X ^ (1 / 3 : ℝ) with hMdef
    have hM0 : 0 ≤ M := by positivity
    have hM1 : 1 ≤ M := by
      have habs : (0 : ℝ) ≤ |N| / c := by positivity
      linarith
    have hcM : |N| ≤ c * M := by
      have h1 : |N| / c ≤ M := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hc.le
      have h3 : |N| / c * c = |N| := div_mul_cancel₀ _ hc.ne'
      rw [h3] at h2
      nlinarith
    have hcube : M ^ 3 = Real.log X := by
      rw [hMdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have habs : N * M ≤ |N| * M := by
      have := le_abs_self N
      nlinarith
    have h1 : |N| * M ≤ (c * M) * M := mul_le_mul_of_nonneg_right hcM hM0
    have h2 : (c * M) * M ≤ c * M ^ 3 := by
      have h3 : M * M ≤ M ^ 3 := by nlinarith
      calc (c * M) * M = c * (M * M) := by ring
        _ ≤ c * M ^ 3 := by
            exact mul_le_mul_of_nonneg_left h3 hc.le
    calc N * M ≤ |N| * M := habs
      _ ≤ (c * M) * M := h1
      _ ≤ c * M ^ 3 := h2
      _ = c * Real.log X := by rw [hcube]
  have hYE : 1 ≤ Y * E := by
    have h1 : Real.exp (c * Real.log X) ≤ Y := by
      rw [← Real.log_rpow hX0, Real.exp_log (Real.rpow_pos_of_pos hX0 c)]
      exact hY
    have h2 : Real.exp (-(c * Real.log X)) ≤ E := by
      rw [hE]
      apply Real.exp_le_exp.mpr
      linarith
    calc (1 : ℝ) = Real.exp (c * Real.log X) * Real.exp (-(c * Real.log X)) := by
          rw [← Real.exp_add]; ring_nf; simp
      _ ≤ Y * E := by
          refine mul_le_mul h1 h2 (by positivity) (by positivity)

  -- the sharp error at scale `Y`
  set EY := Real.exp (-N' * Real.log Y ^ (1 / 3 : ℝ)) with hEY
  have hEYE : EY ≤ E := by
    rw [hEY, hE]
    apply Real.exp_le_exp.mpr
    have hlogY : c * Real.log X ≤ Real.log Y := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX0 c) hY
      rwa [Real.log_rpow hX0] at h1
    have h2 : c ^ (1 / 3 : ℝ) * Real.log X ^ (1 / 3 : ℝ) ≤ Real.log Y ^ (1 / 3 : ℝ) := by
      rw [← Real.mul_rpow hc.le (by linarith : (0:ℝ) ≤ Real.log X)]
      exact Real.rpow_le_rpow (by positivity) hlogY (by norm_num)
    have h3 : N * Real.log X ^ (1 / 3 : ℝ) ≤ N' * Real.log Y ^ (1 / 3 : ℝ) := by
      have h4 : N' * (c ^ (1 / 3 : ℝ) * Real.log X ^ (1 / 3 : ℝ)) ≤
          N' * Real.log Y ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left h2 hN'pos.le
      have h5 : N' * (c ^ (1 / 3 : ℝ) * Real.log X ^ (1 / 3 : ℝ)) =
          (N' * c ^ (1 / 3 : ℝ)) * Real.log X ^ (1 / 3 : ℝ) := by ring
      have h6 : N * Real.log X ^ (1 / 3 : ℝ) ≤
          (N' * c ^ (1 / 3 : ℝ)) * Real.log X ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hN'c (by positivity)
      linarith
    linarith
  -- the theta error bound
  set BB := C1 * (Y * E) + (Real.log 4 + 5) * (|X1| + 1) + 3 with hBB
  have hBB0 : 0 ≤ BB := by positivity
  have hth : ∀ t : ℝ, 0 ≤ t → t ≤ Y →
      |Chebyshev.theta t - t| ≤ BB := by
    intro t ht0 htY
    have hBB3 : (3 : ℝ) ≤ BB := by
      rw [hBB]
      have h1 : (0 : ℝ) ≤ C1 * (Y * E) := by positivity
      have h2 : (0 : ℝ) ≤ (Real.log 4 + 5) * (|X1| + 1) := by positivity
      linarith
    rcases le_or_gt 1 t with h1t | h1t
    · rcases le_or_gt X1 t with hcase | hcase
      · -- sharp branch
        have h1 := hθ t hcase
        have h3 : t * Real.exp (-N' * Real.log t ^ (1 / 3 : ℝ)) ≤ max 1 (Y * EY) :=
          mul_exp_rpow_le_max hN'pos h1t htY
        have h4 : max 1 (Y * EY) ≤ Y * E := by
          rw [max_le_iff]
          exact ⟨hYE, mul_le_mul_of_nonneg_left hEYE hY0.le⟩
        calc |Chebyshev.theta t - t| ≤ C1 * t * Real.exp (-N' * Real.log t ^ (1 / 3 : ℝ)) := h1
          _ = C1 * (t * Real.exp (-N' * Real.log t ^ (1 / 3 : ℝ))) := by ring
          _ ≤ C1 * (Y * E) := by
              exact mul_le_mul_of_nonneg_left (h3.trans h4) hC1.le
          _ ≤ BB := by
              rw [hBB]
              have hp : (0 : ℝ) ≤ (Real.log 4 + 5) * (|X1| + 1) := by positivity
              linarith
      · -- coarse branch
        have htX : t ≤ |X1| + 1 := by
          have h5 : X1 ≤ |X1| := le_abs_self X1
          linarith
        have hlog4 : (0:ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have h1 : Chebyshev.theta t ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x ht0
        have hK0 : (0 : ℝ) ≤ (Real.log 4 + 5) * (|X1| + 1) := by positivity
        have h2 : Chebyshev.theta t - t ≤ (Real.log 4 + 5) * (|X1| + 1) := by nlinarith
        have h3 : |Chebyshev.theta t - t| ≤ (Real.log 4 + 5) * (|X1| + 1) := by
          rw [abs_le]
          refine ⟨?_, h2⟩
          have h6 : (0:ℝ) ≤ Chebyshev.theta t := Chebyshev.theta_nonneg t
          have h7 : |X1| + 1 ≤ (Real.log 4 + 5) * (|X1| + 1) := by nlinarith
          linarith
        calc |Chebyshev.theta t - t| ≤ (Real.log 4 + 5) * (|X1| + 1) := h3
          _ ≤ BB := by
              rw [hBB]
              have hp : (0 : ℝ) ≤ C1 * (Y * E) := by positivity
              linarith
    · -- `t < 1`
      have h1 : Chebyshev.theta t ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x ht0
      have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hlog42 : Real.log 4 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 4)]
        have h5 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have h3 : (Real.log 4 + 1) * t ≤ 3 := by nlinarith
      have h4 : |Chebyshev.theta t - t| ≤ (Real.log 4 + 1) * t := by
        rw [abs_le]
        constructor
        · have h6 : (0:ℝ) ≤ Chebyshev.theta t := Chebyshev.theta_nonneg t
          nlinarith
        · nlinarith
      linarith
  rcases le_or_gt i 2 with hi2 | hi2
  · -- at most two terms
    have hb : |∑ k ∈ Finset.Ioc L i, (primeWeight k - 1 / Real.log (k : ℝ))| ≤ 6 := by
      have hsub : Finset.Ioc L i ⊆ Finset.Ioc L 2 := fun k hk => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
        exact Finset.mem_Ioc.mpr ⟨h1, by omega⟩
      have h1 : |∑ k ∈ Finset.Ioc L i, (primeWeight k - 1 / Real.log (k : ℝ))| ≤
          ∑ k ∈ Finset.Ioc L 2, |primeWeight k - 1 / Real.log (k : ℝ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => abs_nonneg _))
      have h2 : ∀ k ∈ Finset.Ioc L 2, |primeWeight k - 1 / Real.log (k : ℝ)| ≤ 3 := by
        intro k hk
        exact prime_weight_small k (by have := (Finset.mem_Ioc.mp hk).2; omega)
      calc |_| ≤ ∑ k ∈ Finset.Ioc L 2, |primeWeight k - 1 / Real.log (k : ℝ)| := h1
        _ ≤ ∑ _k ∈ Finset.Ioc L 2, (3 : ℝ) := Finset.sum_le_sum h2
        _ ≤ 6 := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
            have hc2 : (2 - L : ℕ) ≤ 2 := by omega
            have h : ((2 - L : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hc2
            nlinarith
    refine hb.trans ?_
    have h1 : (6 : ℝ) ≤ K * Y * E := by
      have h4 : (6 : ℝ) ≤ 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) := by
        have : (0:ℝ) ≤ C1 + (Real.log 4 + 5) * (|X1| + 1) := by positivity
        linarith
      have h5 : 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) ≤ K := by
        rw [hK]; linarith [Real.exp_pos (max 2 ((|N| / c + 1) ^ 3 + 1))]
      have h6 : (1 : ℝ) ≤ Y * E := hYE
      calc (6 : ℝ) ≤ 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) * (Y * E) := by
            nlinarith [h4, h6]
        _ ≤ K * (Y * E) := by gcongr
        _ = K * Y * E := by ring
    exact h1
  -- the general case
  have hi3 : 3 ≤ i := by omega
  set a := max L 3 with ha
  have hLa : L ≤ a := le_max_left _ _
  have hai : a ≤ i := max_le hLi hi3
  have ha3 : 3 ≤ a := le_max_right _ _
  have hsplit : ∑ k ∈ Finset.Ioc L i, (primeWeight k - 1 / Real.log (k : ℝ)) =
      ∑ k ∈ Finset.Ioc L a, (primeWeight k - 1 / Real.log (k : ℝ)) +
        ∑ k ∈ Finset.Ioc a i, (primeWeight k - 1 / Real.log (k : ℝ)) :=
    (Finset.sum_Ioc_consecutive _ hLa hai).symm
  have hsmall : |∑ k ∈ Finset.Ioc L a, (primeWeight k - 1 / Real.log (k : ℝ))| ≤ 9 := by
    rcases le_or_gt a 3 with ha3' | ha3'
    · have h1 : |∑ k ∈ Finset.Ioc L a, (primeWeight k - 1 / Real.log (k : ℝ))| ≤
          ∑ k ∈ Finset.Ioc L 3, |primeWeight k - 1 / Real.log (k : ℝ)| := by
        have hsub : Finset.Ioc L a ⊆ Finset.Ioc L 3 := fun k hk => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
          exact Finset.mem_Ioc.mpr ⟨h1, by omega⟩
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => abs_nonneg _))
      have h2 : ∑ k ∈ Finset.Ioc L 3, |primeWeight k - 1 / Real.log (k : ℝ)| ≤ 9 := by
        have h3 : ∀ k ∈ Finset.Ioc L 3, |primeWeight k - 1 / Real.log (k : ℝ)| ≤ 3 := by
          intro k hk
          exact prime_weight_small k (by have := (Finset.mem_Ioc.mp hk).2; omega)
        refine (Finset.sum_le_sum h3).trans ?_
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        have hc2 : (3 - L : ℕ) ≤ 3 := by omega
        have h : ((3 - L : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hc2
        nlinarith
      linarith
    · have hemp : Finset.Ioc L a = ∅ := by
        rw [Finset.Ioc_eq_empty]
        omega
      rw [hemp, Finset.sum_empty, abs_zero]
      norm_num

  -- Abel summation on `(a, i]`
  have hR : ∀ j : ℕ, a ≤ j → j ≤ i →
      |∑ n ∈ Finset.Ioc a j, (primeWeight n * Real.log (n : ℝ) - 1)| ≤ 2 * BB := by
    intro j haj hji
    have hjY : (j : ℝ) ≤ Y := le_trans (by exact_mod_cast hji) hiY
    have hja : (a : ℝ) ≤ j := by exact_mod_cast haj
    have hpref : ∑ n ∈ Finset.Ioc a j, (primeWeight n * Real.log (n : ℝ) - 1) =
        (Chebyshev.theta (j : ℝ) - Chebyshev.theta (a : ℝ)) - ((j : ℝ) - (a : ℝ)) := by
      have hsum : ∑ n ∈ Finset.Ioc a j, primeWeight n * Real.log (n : ℝ) =
          Chebyshev.theta (j : ℝ) - Chebyshev.theta (a : ℝ) := by
        have hc := Finset.sum_Ioc_consecutive (fun n => primeWeight n * Real.log (n : ℝ))
          (Nat.zero_le a) haj
        rw [theta_sum_eq j, theta_sum_eq a, ← hc]
        ring
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one,
        Nat.cast_sub haj]
    rw [hpref]
    have h3a := hth (a : ℝ) (by positivity) (by
      have : (a : ℝ) ≤ i := by exact_mod_cast hai
      linarith)
    have h3j := hth (j : ℝ) (by positivity) hjY
    rw [show (Chebyshev.theta (j : ℝ) - Chebyshev.theta (a : ℝ)) - ((j : ℝ) - (a : ℝ))
        = (Chebyshev.theta (j : ℝ) - (j : ℝ)) - (Chebyshev.theta (a : ℝ) - (a : ℝ)) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have habel := abel_Ioc_bound (fun k : ℕ => 1 / Real.log (k : ℝ))
    (fun k : ℕ => primeWeight k * Real.log (k : ℝ) - 1) hai hR
  -- convert the Abel sum to the prime sum
  have hconv : ∑ k ∈ Finset.Ioc a i,
        (1 / Real.log (k : ℝ)) * (primeWeight k * Real.log (k : ℝ) - 1) =
      ∑ k ∈ Finset.Ioc a i, (primeWeight k - 1 / Real.log (k : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, -⟩ := Finset.mem_Ioc.mp hk
    have hk3 : 3 ≤ k := le_trans ha3 hk1.le
    have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    field_simp
  have hfi : |1 / Real.log (i : ℝ)| ≤ 1 := by
    have hi3' : (3 : ℝ) ≤ i := by exact_mod_cast hi3
    have h1 : 1 ≤ Real.log (i : ℝ) := by
      rw [← Real.log_exp 1]
      refine Real.log_le_log (Real.exp_pos 1) ?_
      have := Real.exp_one_lt_d9; linarith
    rw [abs_of_pos (by positivity)]
    rw [div_le_one (by linarith)]; exact h1
  have hvar : ∑ k ∈ Finset.Ico a i, |1 / Real.log ((k + 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ)| ≤ 1 :=
    variation_inv_log a i ha3 hai
  have hbound : |∑ k ∈ Finset.Ioc a i,
      (1 / Real.log (k : ℝ)) * (primeWeight k * Real.log (k : ℝ) - 1)| ≤
        (1 + 1) * (2 * BB) := by
    refine habel.trans ?_
    have : (|1 / Real.log (i : ℝ)| + ∑ k ∈ Finset.Ico a i,
        |1 / Real.log ((k + 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ)|) ≤ 1 + 1 := by
      linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [hsplit, hconv] at *
  have htot : |∑ k ∈ Finset.Ioc L a, (primeWeight k - 1 / Real.log (k : ℝ)) +
      ∑ k ∈ Finset.Ioc a i, (primeWeight k - 1 / Real.log (k : ℝ))| ≤ 9 + 2 * (2 * BB) := by
    refine (abs_add_le _ _).trans ?_
    linarith
  refine htot.trans ?_
  -- the final arithmetic
  have hBBE : BB ≤ (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) * (Y * E) := by
    rw [hBB]
    have hp : (0 : ℝ) ≤ (Real.log 4 + 5) * (|X1| + 1) := by positivity
    have h1 : (Real.log 4 + 5) * (|X1| + 1) + 3 ≤ ((Real.log 4 + 5) * (|X1| + 1) + 3) * (Y * E) := by
      have h2 : ((Real.log 4 + 5) * (|X1| + 1) + 3) * 1 ≤
          ((Real.log 4 + 5) * (|X1| + 1) + 3) * (Y * E) :=
        mul_le_mul_of_nonneg_left hYE (by positivity)
      linarith
    have h3 : C1 * (Y * E) ≤ C1 * (Y * E) * (Y * E) := by
      have h0 : (0 : ℝ) < C1 * (Y * E) := by positivity
      have h4 : C1 * (Y * E) * 1 ≤ C1 * (Y * E) * (Y * E) :=
        mul_le_mul_of_nonneg_left hYE h0.le
      linarith
    nlinarith
  have hfin : 9 + 2 * (2 * BB) ≤ K * Y * E := by
    have h6 : (1 : ℝ) ≤ Y * E := hYE
    have h7 : 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) ≤ K := by
      rw [hK]; linarith [Real.exp_pos (max 2 ((|N| / c + 1) ^ 3 + 1))]
    have h8 : 9 + 2 * (2 * BB) ≤ 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) * (Y * E) := by
      have hp : (0 : ℝ) ≤ (Real.log 4 + 5) * (|X1| + 1) := by positivity
      have h9 := hBBE
      have h10 := hYE
      nlinarith
    calc 9 + 2 * (2 * BB) ≤ 16 * (C1 + (Real.log 4 + 5) * (|X1| + 1) + 3) * (Y * E) := h8
      _ ≤ K * (Y * E) := by gcongr
      _ = K * Y * E := by ring
  exact hfin

set_option maxHeartbeats 1000000 in
/-- `1 / z` is below a stretched exponential in the ambient scale, once `z ≥ X ^ c`. -/
private theorem inv_le_scale_exp {c : ℝ} (hc : 0 < c) (N : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) →
      1 / (z : ℝ) ≤ Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  refine ⟨Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) + 2, by positivity, fun X hX z hzX => ?_⟩
  have hXe : Real.exp (max 2 ((|N| / c + 1) ^ 3 + 1)) ≤ X := by
    have h1 : (0:ℝ) ≤ 2 := by norm_num
    linarith
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXe
  have h2 : (2 : ℝ) ≤ Real.log X := by
    have h3 : max 2 ((|N| / c + 1) ^ 3 + 1) ≤ Real.log X := by
      rw [← Real.log_exp (max 2 ((|N| / c + 1) ^ 3 + 1))]
      exact Real.log_le_log (Real.exp_pos _) hXe
    have h5 : (2 : ℝ) ≤ max 2 ((|N| / c + 1) ^ 3 + 1) := le_max_left (2:ℝ) _
    linarith
  set L := Real.log X with hL
  have hL0 : 0 < L := by linarith
  -- `N * L ^ (1/3) ≤ c * L`
  have hNL : N * L ^ (1 / 3 : ℝ) ≤ c * L := by
    have hM : |N| / c + 1 ≤ L ^ (1 / 3 : ℝ) := by
      have h3 : (|N| / c + 1) ^ 3 ≤ max 2 ((|N| / c + 1) ^ 3 + 1) := by
        have h4 : (|N| / c + 1) ^ 3 + 1 ≤ max 2 ((|N| / c + 1) ^ 3 + 1) := le_max_right _ _
        linarith
      have h4 : (|N| / c + 1) ^ 3 ≤ L := by
        have h5 : max 2 ((|N| / c + 1) ^ 3 + 1) ≤ L := by
          rw [hL, ← Real.log_exp (max 2 ((|N| / c + 1) ^ 3 + 1))]
          exact Real.log_le_log (Real.exp_pos _) hXe
        linarith
      have h5 : ((|N| / c + 1) ^ 3) ^ (1 / 3 : ℝ) ≤ L ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ |N| / c + 1),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h5
      exact h5
    set M := L ^ (1 / 3 : ℝ) with hMdef
    have hM0 : 0 ≤ M := by positivity
    have hM1 : 1 ≤ M := by
      have habs : (0 : ℝ) ≤ |N| / c := by positivity
      linarith
    have hcM : |N| ≤ c * M := by
      have h1 : |N| / c ≤ M := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hc.le
      have h3 : |N| / c * c = |N| := div_mul_cancel₀ _ hc.ne'
      rw [h3] at h2
      nlinarith
    have hcube : M ^ 3 = L := by
      rw [hMdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    have habs : N * M ≤ |N| * M := by
      have := le_abs_self N; nlinarith
    have h1 : |N| * M ≤ (c * M) * M := mul_le_mul_of_nonneg_right hcM hM0
    have h2 : (c * M) * M ≤ c * M ^ 3 := by
      have h3 : M * M ≤ M ^ 3 := by nlinarith
      calc (c * M) * M = c * (M * M) := by ring
        _ ≤ c * M ^ 3 := mul_le_mul_of_nonneg_left h3 hc.le
    calc N * M ≤ |N| * M := habs
      _ ≤ (c * M) * M := h1
      _ ≤ c * M ^ 3 := h2
      _ = c * L := by rw [hcube]
  have h1 : 1 / (z : ℝ) ≤ X ^ (-c) := by
    rw [Real.rpow_neg hX0.le, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hX0 c) hzX
  have hNL' : N * Real.log X ^ (1 / 3 : ℝ) ≤ c * Real.log X := by
    rw [hL] at hNL
    exact hNL
  have h3c : c * Real.log X = Real.log X * c := by ring
  have hexpX : Real.exp (N * Real.log X ^ (1 / 3 : ℝ)) ≤ X ^ c := by
    rw [Real.rpow_def_of_pos hX0]
    apply Real.exp_le_exp.mpr
    linarith
  have hEinv : Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) =
      (Real.exp (N * Real.log X ^ (1 / 3 : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  calc 1 / (z : ℝ) ≤ X ^ (-c) := h1
    _ = (X ^ c)⁻¹ := Real.rpow_neg hX0.le c
    _ ≤ (Real.exp (N * Real.log X ^ (1 / 3 : ℝ)))⁻¹ :=
        inv_anti₀ (Real.exp_pos _) hexpX
    _ = Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := hEinv.symm

set_option maxHeartbeats 2000000 in
/-- Page 51 display 5.17: the continuous Buchstab identity, at stretched exponential precision. -/
private theorem buchstab_telescope_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {c : ℝ} (hc : 0 < c) (N : ℝ) (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) →
      ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X →
        |∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log z) / Real.log z -
          ∑ n ∈ Finset.Ioc a b, ((if z ≤ n then 1 / Real.log n else 0) +
            ∑ k ∈ Finset.Ico z n, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2))| ≤
          C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  obtain ⟨Cz, hCz, hzX⟩ := inv_le_scale_exp (c := c) hc N
  have hc6 : 0 < 2 * (1 / c) + 6 := by positivity
  refine ⟨max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2, by positivity,
    fun X hX z hzX0 a b ha hb => ?_⟩
  have hK2 : 0 < 2 * (1 / c) + 6 := hc6
  have hX3 : 3 ≤ X := by
    have h1 : (3:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := le_max_right _ _
    have h2 : max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 ≤ X := by
      have h3 : max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 ≤
          max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 := le_rfl
      linarith
    linarith
  have hXc : (3 : ℝ) ^ (1 / c) ≤ X := by
    have h1 : ((3 : ℝ) ^ (1 / c)) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := le_max_left _ _
    have h2 : max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 ≤ X := by
      have h3 : max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 ≤
          max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 := le_rfl
      linarith
    linarith
  have hX0 : 0 < X := by linarith
  have hCzX : Cz ≤ X := by
    have : Cz ≤ max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 := by
      have h1 : (0:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := by positivity
      have h2 : (0:ℝ) ≤ 2 * (1 / c) + 6 := by positivity
      linarith
    linarith
  have h3z : (3 : ℝ) ≤ z := by
    calc (3 : ℝ) = ((3 : ℝ) ^ (1 / c)) ^ c := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hc.ne', Real.rpow_one]
      _ ≤ X ^ c := Real.rpow_le_rpow (by positivity) hXc hc.le
      _ ≤ z := hzX0
  have hz3 : 3 ≤ z := by exact_mod_cast h3z
  have hz0 : (0 : ℝ) < z := by linarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogz : Real.log X ≤ 1 / c * Real.log z := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX0 c) hzX0
    rw [Real.log_rpow hX0] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / c)
    have e : 1 / c * (c * Real.log X) = Real.log X := by field_simp
    linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Ioc a b, |ω (Real.log n / Real.log z) / Real.log z -
      ((if z ≤ n then 1 / Real.log n else 0) +
        ∑ k ∈ Finset.Ico z n, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2))| ≤
      (2 * (1 / c) + 6) / (z : ℝ) := by
    intro n hn
    obtain ⟨hna, hnb⟩ := Finset.mem_Ioc.mp hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    by_cases hzn : z ≤ n
    · rw [ite_eq_left hzn]
      refine buchstab_telescope_term hω hz hz3 hzn ?_
      exact (Real.log_le_log hn0 (le_trans (by exact_mod_cast hnb) hb)).trans hlogz
    · rw [ite_eq_right hzn, Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, add_zero,
        sub_zero]
      have hu : Real.log n / Real.log z < 1 := by
        rw [div_lt_one hlz]
        exact Real.log_lt_log hn0 (by exact_mod_cast (by omega : n < z))
      rw [hz _ hu, zero_div, abs_zero]
      positivity
  have hzinv : 1 / (z : ℝ) ≤ Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) :=
    hzX X hCzX z hzX0
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hEpos : 0 < Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := Real.exp_pos _
  calc _ ≤ ∑ n ∈ Finset.Ioc a b, |ω (Real.log n / Real.log z) / Real.log z -
      ((if z ≤ n then 1 / Real.log n else 0) +
        ∑ k ∈ Finset.Ico z n, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2))| :=
        Finset.abs_sum_le_sum_abs _ _ 
    _ ≤ ∑ _n ∈ Finset.Ioc a b, (2 * (1 / c) + 6) / (z : ℝ) := Finset.sum_le_sum hterm
    _ = ((b - a : ℕ) : ℝ) * ((2 * (1 / c) + 6) * (1 / (z : ℝ))) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        ring
    _ ≤ (b : ℝ) * ((2 * (1 / c) + 6) * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) := by
        have h1 : ((b - a : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b a
        have h2 : (2 * (1 / c) + 6) * (1 / (z : ℝ)) ≤
            (2 * (1 / c) + 6) * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hzinv hc6.le
        have hp0 : (0 : ℝ) ≤ (2 * (1 / c) + 6) * (1 / (z : ℝ)) := by positivity
        calc ((b - a : ℕ) : ℝ) * ((2 * (1 / c) + 6) * (1 / (z : ℝ)))
            ≤ b * ((2 * (1 / c) + 6) * (1 / (z : ℝ))) := mul_le_mul_of_nonneg_right h1 hp0
          _ ≤ b * ((2 * (1 / c) + 6) * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left h2 hb0
    _ = (2 * (1 / c) + 6) * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by ring
    _ ≤ (max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2) * b *
        Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
        have h1 : (2 * (1 / c) + 6) ≤ max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2 := by
          have h2 : (0:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := by positivity
          have h3 : (0:ℝ) ≤ Cz := hCz.le
          linarith
        have h4 : (0:ℝ) ≤ b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by positivity
        calc (2 * (1 / c) + 6) * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))
            = (2 * (1 / c) + 6) * (b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) := by ring
          _ ≤ (max ((3 : ℝ) ^ (1 / c)) 3 + (2 * (1 / c) + 6) + Cz + 2) *
              (b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 h4
          _ = _ := by ring

/-- A fixed power of `log X` is absorbed by the stretched exponential. -/
private theorem log_pow_mul_exp_le (N : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X →
      Real.log X ^ k * Real.exp (-(N + k + 1) * Real.log X ^ (1 / 3 : ℝ)) ≤
        Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  refine ⟨Real.exp 100000, by positivity, fun X hX => ?_⟩
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 100000) hX
  set L := Real.log X with hLdef
  have hL100 : 100000 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos 100000) hX
    rwa [Real.log_exp] at h1
  have hL0 : 0 < L := by linarith
  set u := L ^ (1 / 3 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hL0 _
  have hu3 : u ^ 3 = L := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  -- `k log L ≤ (k+1) u`
  have hlog : (k : ℝ) * Real.log L ≤ ((k : ℝ) + 1) * u := by
    have h1 : Real.log L ≤ 6 * L ^ (1 / 6 : ℝ) := by
      have h2 := Real.log_le_rpow_div hL0.le (by norm_num : (0:ℝ) < 1 / 6)
      have h3 : L ^ (1 / 6 : ℝ) / (1 / 6) = 6 * L ^ (1 / 6 : ℝ) := by
        field_simp
      linarith [h2, h3]
    have h4 : L ^ (1 / 6 : ℝ) ≤ u := by
      rw [hu]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h6 : L ^ (1 / 6 : ℝ) ≥ 6 := by
      have h7 : (46656 : ℝ) ≤ L := by linarith
      calc (6 : ℝ) = (46656 : ℝ) ^ (1 / 6 : ℝ) := by
            rw [show (46656 : ℝ) = 6 ^ 6 by norm_num]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ L ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by norm_num) h7 (by norm_num)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h7 : 6 * (k : ℝ) ≤ ((k : ℝ) + 1) * L ^ (1 / 6 : ℝ) := by nlinarith
    have h8 : (k : ℝ) * Real.log L ≤ (k : ℝ) * (6 * L ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hk0
    have h9 : (k : ℝ) * (6 * L ^ (1 / 6 : ℝ)) = 6 * (k : ℝ) * L ^ (1 / 6 : ℝ) := by ring
    have h10 : 6 * (k : ℝ) * L ^ (1 / 6 : ℝ) ≤ ((k : ℝ) + 1) * L ^ (1 / 6 : ℝ) * L ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_right h7 (by positivity)
    have h11 : L ^ (1 / 6 : ℝ) * L ^ (1 / 6 : ℝ) = L ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    have h12 : ((k : ℝ) + 1) * L ^ (1 / 6 : ℝ) * L ^ (1 / 6 : ℝ) = ((k : ℝ) + 1) * u := by
      rw [mul_assoc, h11, hu]
    linarith
  -- exponentiate
  have hexp : L ^ k = Real.exp ((k : ℝ) * Real.log L) := by
    rw [← Real.log_pow L k, Real.exp_log (by positivity)]
  have hkey : L ^ k * Real.exp (-(N + k + 1) * u) ≤ Real.exp (-N * u) := by
    rw [hexp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk1 : ((k : ℝ) + 1) * u = (k : ℝ) * u + u := by ring
    nlinarith
  have hEu : Real.exp (-(N + k + 1) * Real.log X ^ (1 / 3 : ℝ)) = Real.exp (-(N + k + 1) * u) := by
    rw [hu]
  have hEN : Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) = Real.exp (-N * u) := by rw [hu]
  rw [hEu, hEN]
  exact hkey

set_option maxHeartbeats 2000000 in
/-- Page 51 display 5.17: the lattice half of the Buchstab identity, at stretched exponential
precision. -/
private theorem lattice_abel_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {c : ℝ} (hc : 0 < c) (N : ℝ) (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) →
      ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X →
        |∑ n ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ico z n,
            ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) -
          ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
            (∑ m ∈ Finset.Ioc (max (a / k) 1) (b / k),
              ω (Real.log m / Real.log k) / Real.log k) / Real.log k| ≤
          C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  obtain ⟨Cz, hCz, hzX⟩ := inv_le_scale_exp (c := c) hc (N + 2)
  obtain ⟨CL, hCL, hLX⟩ := log_pow_mul_exp_le N 1
  refine ⟨max ((3 : ℝ) ^ (1 / c)) 3 + 8 + Cz + CL + 30, by positivity,
    fun X hX z hzX0 a b ha hb => ?_⟩
  have hX3 : 3 ≤ X := by
    have h1 : (3:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := le_max_right _ _
    have h0 : (0:ℝ) ≤ 8 + Cz + CL + 30 := by positivity
    linarith
  have hXc : (3 : ℝ) ^ (1 / c) ≤ X := by
    have h1 : ((3 : ℝ) ^ (1 / c)) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := le_max_left _ _
    have h0 : (0:ℝ) ≤ 8 + Cz + CL + 30 := by positivity
    linarith
  have hX0 : 0 < X := by linarith
  have hCzX : Cz ≤ X := by
    have h1 : (0:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := by positivity
    have h2 : (0:ℝ) ≤ CL + 30 := by positivity
    linarith
  have hCLX : CL ≤ X := by
    have h1 : (0:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := by positivity
    have h2 : (0:ℝ) ≤ 8 + Cz := by positivity
    linarith
  have hz3 : 3 ≤ z := three_le_level hc hXc hzX0
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hlog1 : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hX0).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < Real.log X := by linarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hlogk : ∀ k : ℕ, 3 ≤ k → 1 ≤ Real.log k := by
    intro k hk
    have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hswap : ∑ n ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ico z n,
        ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) =
      ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k), ∑ n ∈ Finset.Ioc a b,
        ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) := by
    calc _ = ∑ n ∈ Finset.Ioc a b, ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
          ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) := by
          refine Finset.sum_congr rfl fun n hn => Finset.sum_subset ?_ ?_
          · intro k hk
            have h1 := Finset.mem_Ico.mp hk
            have h2 := Finset.mem_Ioc.mp hn
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1.1⟩
          · intro k hk hnot
            obtain ⟨hk1, hzk⟩ := Finset.mem_filter.mp hk
            have hnk : n ≤ k := by
              by_contra h
              exact hnot (Finset.mem_Ico.mpr ⟨hzk, by omega⟩)
            have hn0 : (0 : ℝ) < n := by
              exact_mod_cast (by have := (Finset.mem_Ioc.mp hn).1; omega : 0 < n)
            have hl := hlogk k (by omega)
            have hu : Real.log n / Real.log k - 1 < 1 := by
              have h3 : Real.log n / Real.log k ≤ 1 :=
                (div_le_one (by linarith)).mpr (Real.log_le_log hn0 (by exact_mod_cast hnk))
              linarith
            rw [hz _ hu, zero_div]
      _ = _ := Finset.sum_comm
  have hlevel : ∀ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
      (∑ m ∈ Finset.Ioc (max (a / k) 1) (b / k),
          ω (Real.log m / Real.log k) / Real.log k) / Real.log k =
        ∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
          (if k ∣ n then (k : ℝ) else 0) := by
    intro k hk
    obtain ⟨hk1, hzk⟩ := Finset.mem_filter.mp hk
    have hkb : k ≤ b := (Finset.mem_Icc.mp hk1).2
    have hk3 : 3 ≤ k := by omega
    have hl := hlogk k hk3
    have hκ0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 : ∀ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
          (if k ∣ n then (k : ℝ) else 0) =
        if k ∣ n then ω (Real.log ((k * (n / k) : ℕ) : ℝ) / Real.log k - 1) /
          (k * Real.log k ^ 2) * k else 0 := by
      intro n _
      by_cases hd : k ∣ n
      · simp only [hd, ite_true]
        rw [Nat.mul_div_cancel' hd]
      · simp [hd]
    rw [Finset.sum_congr rfl h1, sum_dvd_reindex_real (by omega : 1 ≤ k) a b
      (fun m : ℕ => ω (Real.log ((k * m : ℕ) : ℝ) / Real.log k - 1) /
          (k * Real.log k ^ 2) * k),
      cofactor_one_split (by omega : 2 ≤ k) hkb]
    have h0 : ω (Real.log ((k * 1 : ℕ) : ℝ) / Real.log k - 1) / (k * Real.log k ^ 2) * k = 0 := by
      rw [mul_one, div_self (by linarith), sub_self, hz 0 (by norm_num), zero_div, zero_mul]
    rw [h0, ite_self, zero_add, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : (0 : ℝ) < m := by
      exact_mod_cast (by have := (Finset.mem_Ioc.mp hm).1; omega : 0 < m)
    have e : Real.log ((k * m : ℕ) : ℝ) / Real.log k - 1 = Real.log m / Real.log k := by
      push_cast
      rw [Real.log_mul hκ0.ne' hm0.ne']
      field_simp
      ring
    rw [e]
    field_simp
  rw [hswap, Finset.sum_congr rfl hlevel, ← Finset.sum_sub_distrib]
  have hkbound : ∀ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
      |∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) -
        ∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
          (if k ∣ n then (k : ℝ) else 0)| ≤
        4 * Real.log X * (b * (1 / (k : ℝ) ^ 2)) := by
    intro k hk
    obtain ⟨hk1, hzk⟩ := Finset.mem_filter.mp hk
    have hk3 : 3 ≤ k := by omega
    have hl := hlogk k hk3
    have hκ0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hrhs : 0 ≤ 4 * Real.log X * (b * (1 / (k : ℝ) ^ 2)) := by positivity
    have e : ∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) -
        ∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
          (if k ∣ n then (k : ℝ) else 0) =
        -∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
          ((if k ∣ n then (k : ℝ) else 0) - 1) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e, abs_neg]
    by_cases hkb : k ^ 2 ≤ b
    · have hab : a ≤ b ∨ b < a := le_or_gt a b
      rcases hab with hab | hab
      · have hkb' : (k : ℝ) ^ 2 ≤ b := by exact_mod_cast hkb
        have hbpos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hkb'
        have h1 : 1 ≤ (b : ℝ) * (1 / (k : ℝ) ^ 2) := by
          rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
          exact hkb'
        have h2 : Real.log b ≤ Real.log X := Real.log_le_log hbpos hb
        calc _ ≤ 3 + Real.log b := lattice_level_bound hω hz hk3 ha hab
          _ ≤ 4 * Real.log X * 1 := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      · rw [Finset.Ioc_eq_empty_of_le hab.le, Finset.sum_empty, abs_zero]
        exact hrhs
    · have hzero : ∑ n ∈ Finset.Ioc a b,
          ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
            ((if k ∣ n then (k : ℝ) else 0) - 1) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        obtain ⟨hna, hnb⟩ := Finset.mem_Ioc.mp hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hu : Real.log n / Real.log k - 1 < 1 := by
          have h2l : Real.log n < 2 * Real.log k := by
            have := Real.log_lt_log hn0
              (by exact_mod_cast (by omega : n < k ^ 2) : (n : ℝ) < (k : ℝ) ^ 2)
            rw [Real.log_pow] at this
            push_cast at this
            linarith
          have : Real.log n / Real.log k < 2 := (div_lt_iff₀ (by linarith)).mpr h2l
          linarith
        rw [hz _ hu, zero_div, zero_mul]
      rw [hzero, abs_zero]
      exact hrhs
  have hsum : ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k), 1 / (k : ℝ) ^ 2 ≤ 2 / (z : ℝ) := by
    refine le_trans ?_ (sum_inv_sq_Ico (by omega : 2 ≤ z) (max z (b + 1)) (le_max_left _ _))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
    intro k hk
    obtain ⟨hk1, hzk⟩ := Finset.mem_filter.mp hk
    have hkb : k ≤ b := (Finset.mem_Icc.mp hk1).2
    exact Finset.mem_Ico.mpr ⟨hzk, lt_of_lt_of_le (by omega : k < b + 1) (le_max_right _ _)⟩
  have hzinv : 1 / (z : ℝ) ≤ Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) :=
    hzX X hCzX z hzX0
  have hE2pos : 0 < Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := Real.exp_pos _
  have habsorb : Real.log X * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) ≤
      Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
    have h := hLX X hCLX
    rw [pow_one] at h
    have he : (-(N + (1:ℕ) + 1) : ℝ) = -(N + 2) := by push_cast; ring
    rwa [he] at h
  calc _ ≤ ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
        |∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) -
          ∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) *
            (if k ∣ n then (k : ℝ) else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
        4 * Real.log X * (b * (1 / (k : ℝ) ^ 2)) := Finset.sum_le_sum hkbound
    _ = 4 * Real.log X * b * ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
        1 / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ 4 * Real.log X * b * (2 * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ))) := by
        have h2 : 2 / (z : ℝ) = 2 * (1 / (z : ℝ)) := by ring
        have h3 : 2 / (z : ℝ) ≤ 2 * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_left hzinv (by norm_num)
        exact mul_le_mul_of_nonneg_left (hsum.trans h3) (by positivity)
    _ = 8 * (Real.log X * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ))) * b := by ring
    _ ≤ 8 * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) * b := by
        have h8 : (0:ℝ) ≤ 8 := by norm_num
        have h9 : (0:ℝ) ≤ b := Nat.cast_nonneg b
        have := habsorb
        nlinarith
    _ ≤ (max ((3 : ℝ) ^ (1 / c)) 3 + 8 + Cz + CL + 30) * b *
        Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
        have h1 : 8 ≤ max ((3 : ℝ) ^ (1 / c)) 3 + 8 + Cz + CL + 30 := by
          have h2 : (0:ℝ) ≤ max ((3 : ℝ) ^ (1 / c)) 3 := by positivity
          have h3 : (0:ℝ) ≤ Cz := hCz.le
          have h4 : (0:ℝ) ≤ CL := hCL.le
          linarith
        have h5 : (0:ℝ) ≤ b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by positivity
        calc 8 * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) * b
            = 8 * (b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) := by ring
          _ ≤ (max ((3 : ℝ) ^ (1 / c)) 3 + 8 + Cz + CL + 30) *
              (b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 h5
          _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- Page 51 display 5.17: the prime number theorem applied to the least prime factor in the
Buchstab recursion, at stretched exponential precision. -/
private theorem prime_weight_transfer_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {c : ℝ} (hc : 0 < c) (N : ℝ) (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) →
      ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X →
        |∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
            ((if a < p then (1 : ℝ) else 0) +
              ∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p),
                ω (Real.log m / Real.log p) / Real.log p) -
          ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
            ((if a < k then (1 : ℝ) else 0) +
              ∑ m ∈ Finset.Ioc (max (a / k) 1) (b / k),
                ω (Real.log m / Real.log k) / Real.log k) / Real.log k| ≤
          C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  obtain ⟨Cq, hCq, hpnt⟩ := prime_prefix_level_exp (c := c) hc (N + 3) (by linarith)
  obtain ⟨CL, hCL, hLX⟩ := log_pow_mul_exp_le N 2
  have hE0 : (0 : ℝ) ≤ 2 / c + 1 := by positivity
  set K := max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) *
      ((3 + 4 * (2 / c + 1)) + 4) + 4 with hK
  refine ⟨K, by positivity, fun X hX z hzX a b ha hb => ?_⟩
  have hA0 : (0 : ℝ) ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := by
    have h1 : (0 : ℝ) ≤ max ((4 : ℝ) ^ (1 / c)) 4 :=
      le_trans (by norm_num : (0:ℝ) ≤ 4) (le_max_right _ _)
    have h2 : (0 : ℝ) ≤ Cq + 4 := by linarith
    have h3 : (0 : ℝ) ≤ max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4) :=
      le_trans h1 (le_max_left _ _)
    exact le_trans h3 (le_max_left _ _)
  have hB1 : (1 : ℝ) ≤ (3 + 4 * (2 / c + 1)) + 4 := by
    have h0 : (0 : ℝ) < 2 / c + 1 := by positivity
    linarith
  have hAcq : Cq ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := by
    have ha1 : Cq ≤ Cq + 4 := by linarith
    have hb1 : Cq + 4 ≤ max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4) := le_max_right _ _
    exact le_trans (le_trans ha1 hb1) (le_max_left _ _)
  have hAc : (4 : ℝ) ^ (1 / c) ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := by
    have hb1 : ((4 : ℝ) ^ (1 / c)) ≤ max ((4 : ℝ) ^ (1 / c)) 4 := le_max_left _ _
    exact le_trans (le_trans hb1 (le_max_left _ _)) (le_max_left _ _)
  have hAl : CL ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := by
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hK4 : (4 : ℝ) ≤ K := by
    rw [hK]
    have h0 : (0 : ℝ) ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) *
        (3 + 4 * (2 / c + 1) + 4) := mul_nonneg hA0 (by positivity)
    linarith
  have hX4 : 4 ≤ X := hK4.trans hX
  have hXc : (4 : ℝ) ^ (1 / c) ≤ X := by
    rw [hK] at hX
    have h1 : (4 : ℝ) ^ (1 / c) ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) *
        ((3 + 4 * (2 / c + 1)) + 4) := by
      have h2 : (4 : ℝ) ^ (1 / c) * 1 ≤
          max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) * ((3 + 4 * (2 / c + 1)) + 4) :=
        mul_le_mul hAc hB1 (by norm_num) hA0
      linarith
    linarith
  have hXq : Cq ≤ X := by
    rw [hK] at hX
    have h1 : Cq ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) *
        ((3 + 4 * (2 / c + 1)) + 4) := by
      have h2 : Cq * 1 ≤
          max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) * ((3 + 4 * (2 / c + 1)) + 4) :=
        mul_le_mul hAcq hB1 (by norm_num) hA0
      linarith
    linarith
  have hXl : CL ≤ X := by
    rw [hK] at hX
    have h1 : CL ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) *
        ((3 + 4 * (2 / c + 1)) + 4) := by
      have h2 : CL * 1 ≤
          max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) * ((3 + 4 * (2 / c + 1)) + 4) :=
        mul_le_mul hAl hB1 (by norm_num) hA0
      linarith
    linarith
  have hX0 : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hX0).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < Real.log X := by linarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h4z : (4 : ℝ) ≤ z := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (1 / c)) ^ c := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hc.ne', Real.rpow_one]
      _ ≤ X ^ c := Real.rpow_le_rpow (by positivity) hXc hc.le
      _ ≤ z := hzX
  have hz4 : 4 ≤ z := by exact_mod_cast h4z
  have hz0 : (0 : ℝ) < z := by linarith
  have hlogz : Real.log X ≤ 1 / c * Real.log z := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX0 c) hzX
    rw [Real.log_rpow hX0] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / c)
    have e : 1 / c * (c * Real.log X) = Real.log X := by field_simp
    linarith
  have hlogk : ∀ k : ℕ, 3 ≤ k → 1 ≤ Real.log k := by
    intro k hk
    have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  set E := Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  by_cases hzb : z ≤ b
  swap
  · have hK : (Finset.Icc 1 b).filter (fun k => z ≤ k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun k hk => by
        have := (Finset.mem_Icc.mp hk).2
        omega)
    have hP : (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun k hk => by
        have := (Finset.mem_Icc.mp hk).2
        omega)
    rw [hK, hP, Finset.sum_empty, Finset.sum_empty, sub_zero, abs_zero]
    positivity
  have hmain := prime_transfer_abstract
    (fun m k : ℕ => ω (Real.log m / Real.log k) / Real.log k) (a := a)
    (E := 2 / c + 1) (R := Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)))
    (by omega : 2 ≤ z) hzb hE0 (by positivity)
    (by
      intro m k hm hmk
      have hl := hlogk k (by omega)
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hu : Real.log m / Real.log k < 1 := by
        rw [div_lt_one (by linarith)]
        exact Real.log_lt_log hm0 (by exact_mod_cast hmk)
      rw [hz _ hu, zero_div])
    (by
      intro m i hzi him hmb
      have hi3 : 3 ≤ i := by omega
      have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hi2 : i + 1 ≤ i ^ 2 := by nlinarith
      have hzi2 : z ≤ i ^ 2 := le_trans (by omega) hi2
      have h1 : Real.log z ≤ 2 * Real.log i := by
        have := Real.log_le_log hz0 (by exact_mod_cast hzi2 : (z : ℝ) ≤ (i : ℝ) ^ 2)
        rw [Real.log_pow] at this
        push_cast at this
        linarith
      have h2 : Real.log m ≤ Real.log X :=
        Real.log_le_log hm0 (le_trans (by exact_mod_cast hmb) hb)
      have h3 : 1 / c * Real.log z ≤ 1 / c * (2 * Real.log i) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hM : Real.log m ≤ 2 / c * Real.log i := by
        have e : 1 / c * (2 * Real.log i) = 2 / c * Real.log i := by ring
        linarith
      exact density_level_step hω hz hi3 him hM)
    (by
      intro m k hzk
      have hl := hlogk k (by omega)
      rw [abs_div, abs_of_pos (by linarith : 0 < Real.log k)]
      exact (div_le_one (by linarith)).mpr ((abs_buchstab_le_one hω hz _).trans hl))
    (by
      intro Y hzY hYb L i hLi hiY
      have h1 := hpnt X hXq Y (hzX.trans hzY) (hYb.trans hb) L i hLi hiY
      calc |∑ k ∈ Finset.Ioc L i, (primeWeight k - 1 / Real.log (k : ℝ))|
          ≤ Cq * Y * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) := h1
        _ = Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * Y := by ring)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hlb0 : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  have hlb : Real.log b ≤ Real.log X := Real.log_le_log hbpos hb
  have h1 : 1 + Real.log b ≤ 2 * Real.log X := by linarith
  have h2 : 1 + (2 / c + 1) * (1 + Real.log b) ≤ (1 + 2 * (2 / c + 1)) * Real.log X := by
    nlinarith
  have h3 : (1 + (2 / c + 1) * (1 + Real.log b)) * (1 + Real.log b) ≤
      ((1 + 2 * (2 / c + 1)) * Real.log X) * (2 * Real.log X) :=
    mul_le_mul h2 h1 (by linarith) (by positivity)
  have h4 : 1 ≤ Real.log X ^ 2 := by nlinarith
  have hCb : 0 ≤ Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b := by positivity
  have hCqE : Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b *
      (1 + (1 + (2 / c + 1) * (1 + Real.log b)) * (1 + Real.log b)) ≤
      Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b *
        ((3 + 4 * (2 / c + 1)) * Real.log X ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hCb
    nlinarith
  have habs : Real.log X ^ 2 * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) ≤
      Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
    have h := hLX X hXl
    have he : (-(N + (2:ℕ) + 1) : ℝ) = -(N + 3) := by push_cast; ring
    rwa [he] at h
  calc _ ≤ Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b +
        (1 + (2 / c + 1) * (1 + Real.log b)) *
          (Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b * (1 + Real.log b)) := hmain
    _ = Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b *
        (1 + (1 + (2 / c + 1) * (1 + Real.log b)) * (1 + Real.log b)) := by ring
    _ ≤ Cq * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ)) * b *
        ((3 + 4 * (2 / c + 1)) * Real.log X ^ 2) := hCqE
    _ = (3 + 4 * (2 / c + 1)) * Cq * b *
        (Real.log X ^ 2 * Real.exp (-(N + 3) * Real.log X ^ (1 / 3 : ℝ))) := by ring
    _ ≤ (3 + 4 * (2 / c + 1)) * Cq * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
        have h5 : (0:ℝ) ≤ (3 + 4 * (2 / c + 1)) * Cq * b := by positivity
        exact mul_le_mul_of_nonneg_left habs h5
    _ ≤ K * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
        have h6 : (3 + 4 * (2 / c + 1)) * Cq ≤ K := by
          rw [hK]
          have h7 : (0:ℝ) ≤ (3 + 4 * (2 / c + 1)) := by positivity
          have h8 : (0:ℝ) ≤ Cq := hCq.le
          have h9 : Cq ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := by
            have ha1 : Cq ≤ Cq + 4 := by linarith
            have hb1 : Cq + 4 ≤ max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4) := le_max_right _ _
            have hc1 : max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4) ≤
                max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := le_max_left _ _
            linarith
          have h10 : (0:ℝ) ≤ max (max (max ((4 : ℝ) ^ (1 / c)) 4) (Cq + 4)) (max CL (max Cq 2)) := by positivity
          nlinarith
        have h7 : (0:ℝ) ≤ Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
        calc (3 + 4 * (2 / c + 1)) * Cq * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))
            = ((3 + 4 * (2 / c + 1)) * Cq) * (b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) := by ring
          _ ≤ K * (b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith
          _ = K * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by ring

set_option maxHeartbeats 2000000 in
/-- Page 51 display 5.17: the one-level Buchstab step, at stretched exponential precision. -/
private theorem buchstab_main_term_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {c : ℝ} (hc : 0 < c) (N : ℝ) (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) →
      ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X →
        |∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log z) / Real.log z -
          ∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
            ((if a < p then (1 : ℝ) else 0) +
              ∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p),
                ω (Real.log m / Real.log p) / Real.log p)| ≤
          C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  obtain ⟨CA, hCA, hA'⟩ := prime_weight_transfer_exp ω hω hz hc (N + 2) (by linarith)
  obtain ⟨C1, hC1, h1'⟩ := buchstab_telescope_exp ω hω hz hc (N + 2) (by linarith)
  obtain ⟨C2, hC2, h2'⟩ := lattice_abel_exp ω hω hz hc (N + 2) (by linarith)
  refine ⟨CA + C1 + C2 + 3, by positivity, fun X hX z hzX a b ha hb => ?_⟩
  have hAb := hA' X (by linarith) z hzX a b ha hb
  have h1 := h1' X (by linarith) z hzX a b ha hb
  have h2 := h2' X (by linarith) z hzX a b ha hb
  have hid : ∑ n ∈ Finset.Ioc a b, (if z ≤ n then 1 / Real.log (n : ℝ) else 0) =
      ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
        (if a < k then (1 : ℝ) else 0) / Real.log k := by
    have hI : Finset.Ioc a b = (Finset.Icc 1 b).filter (fun k => a < k) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hI, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : a < k <;> by_cases h2 : z ≤ k <;> simp [h1, h2]
  have e1 : ∑ n ∈ Finset.Ioc a b, ((if z ≤ n then 1 / Real.log (n : ℝ) else 0) +
        ∑ k ∈ Finset.Ico z n, ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2)) =
      ∑ n ∈ Finset.Ioc a b, (if z ≤ n then 1 / Real.log (n : ℝ) else 0) +
        ∑ n ∈ Finset.Ioc a b, ∑ k ∈ Finset.Ico z n,
          ω (Real.log n / Real.log k - 1) / (k * Real.log k ^ 2) := Finset.sum_add_distrib
  have e2 : ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
        ((if a < k then (1 : ℝ) else 0) +
          ∑ m ∈ Finset.Ioc (max (a / k) 1) (b / k),
            ω (Real.log m / Real.log k) / Real.log k) / Real.log k =
      ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
          (if a < k then (1 : ℝ) else 0) / Real.log k +
        ∑ k ∈ (Finset.Icc 1 b).filter (fun k => z ≤ k),
          (∑ m ∈ Finset.Ioc (max (a / k) 1) (b / k),
            ω (Real.log m / Real.log k) / Real.log k) / Real.log k := by
    simp only [add_div, Finset.sum_add_distrib]
  rw [e1, hid] at h1
  rw [e2] at hAb
  obtain ⟨hA1, hA2⟩ := abs_le.mp hAb
  obtain ⟨h11, h12⟩ := abs_le.mp h1
  obtain ⟨h21, h22⟩ := abs_le.mp h2
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hE0 : 0 < Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := Real.exp_pos _
  have hX3 : (3 : ℝ) ≤ X := by
    have h1 : (0 : ℝ) ≤ CA + C1 + C2 := by positivity
    linarith
  have hlog1 : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hu0 : 0 ≤ Real.log X ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hEE : Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) ≤
      Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hstep : (CA + C1 + C2) * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) ≤
      (CA + C1 + C2 + 3) * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := by
    have h0 : (0 : ℝ) ≤ b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := by positivity
    have h1 : CA + C1 + C2 ≤ CA + C1 + C2 + 3 := by linarith
    calc (CA + C1 + C2) * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ))
        = (CA + C1 + C2) * (b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ))) := by ring
      _ ≤ (CA + C1 + C2 + 3) * (b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 h0
      _ = _ := by ring
  refine le_trans ?_ ((le_trans hstep (mul_le_mul_of_nonneg_left hEE (by positivity))))
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
/-- Page 51 display 5.17: the induction on the number of prime factors, at stretched exponential
precision. -/
private theorem rough_density_strip_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {c : ℝ} (hc : 0 < c) (k : ℕ) : ∀ N : ℝ, 0 < N →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) →
      ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X → b < z ^ (k + 1) →
        |∑ n ∈ Finset.Ioc a b, (Task308.roughIndicator n z -
            ω (Real.log n / Real.log z) / Real.log z)| ≤
          C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  induction k with
  | zero =>
    intro N hN
    refine ⟨1, one_pos, fun X hX z hzX a b ha hb hbz => ?_⟩
    rw [zero_add, pow_one] at hbz
    have hzero : ∑ n ∈ Finset.Ioc a b, (Task308.roughIndicator n z -
        ω (Real.log n / Real.log z) / Real.log z) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      obtain ⟨hna, hnb⟩ := Finset.mem_Ioc.mp hn
      have hnz : n < z := lt_of_le_of_lt hnb hbz
      have hr : Task308.roughIndicator n z = 0 := by
        unfold Task308.roughIndicator
        rw [ite_eq_right]
        rintro (h | h)
        · omega
        · have := Nat.minFac_le (by omega : 0 < n)
          omega
      have hlz : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
      have hu : Real.log n / Real.log z < 1 := by
        rw [div_lt_one hlz]
        exact Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnz)
      rw [hr, hz _ hu]
      simp
    rw [hzero, abs_zero]
    positivity
  | succ k ih =>
    intro N hN
    obtain ⟨C1, hC1, h1⟩ := ih (N + 2) (by linarith)
    obtain ⟨C2, hC2, h2⟩ := buchstab_main_term_exp ω hω hz hc N hN
    obtain ⟨CL, hCL, hLX⟩ := log_pow_mul_exp_le N 1
    refine ⟨max (max (max C1 C2) 3) CL + 2 * C1 + C2 + 10, by positivity,
      fun X hX z hzX a b ha hb hbz => ?_⟩
    have hC1le : C1 ≤ max (max (max C1 C2) 3) CL :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have hC2le : C2 ≤ max (max (max C1 C2) 3) CL :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    have hCLle : CL ≤ max (max (max C1 C2) 3) CL := le_max_right _ _
    have hX1 : C1 ≤ X := by linarith
    have hX2 : C2 ≤ X := by linarith
    have hXL : CL ≤ X := by linarith
    have hX3 : 3 ≤ X := by
      have h3 : (3:ℝ) ≤ max (max (max C1 C2) 3) CL :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have hlog1 : 1 ≤ Real.log X :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
    have hlog0 : 0 < Real.log X := by linarith
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hsplit : ∀ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
        ∑ m ∈ Finset.Ioc (a / p) (b / p), Task308.roughIndicator m p =
          (if a < p then (1 : ℝ) else 0) +
            ∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p), Task308.roughIndicator m p := by
      intro p hp
      obtain ⟨hpI, hpp, -⟩ := Finset.mem_filter.mp hp
      rw [cofactor_one_split hpp.two_le (Finset.mem_Icc.mp hpI).2 (fun m => Task308.roughIndicator m p)]
      simp [Task308.roughIndicator]
    have key : ∑ n ∈ Finset.Ioc a b, (Task308.roughIndicator n z -
          ω (Real.log n / Real.log z) / Real.log z) =
        ∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
          ∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p),
            (Task308.roughIndicator m p - ω (Real.log m / Real.log p) / Real.log p) -
        (∑ n ∈ Finset.Ioc a b, ω (Real.log n / Real.log z) / Real.log z -
          ∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
            ((if a < p then (1 : ℝ) else 0) +
              ∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p),
                ω (Real.log m / Real.log p) / Real.log p)) := by
      rw [Finset.sum_sub_distrib, rough_sum_decomp z a b ha, Finset.sum_congr rfl hsplit]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    have hinner : ∀ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
        |∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p),
            (Task308.roughIndicator m p - ω (Real.log m / Real.log p) / Real.log p)| ≤
          C1 * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) * (p : ℝ)⁻¹ := by
      intro p hp
      obtain ⟨hpI, hpp, hzp⟩ := Finset.mem_filter.mp hp
      have hp0 : 0 < p := hpp.pos
      have hbp : b / p < p ^ (k + 1) := by
        rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]
        exact lt_of_lt_of_le hbz (Nat.pow_le_pow_left hzp _)
      have hcast : ((b / p : ℕ) : ℝ) ≤ (b : ℝ) / p := Nat.cast_div_le
      have hbpX : ((b / p : ℕ) : ℝ) ≤ X :=
        le_trans (by exact_mod_cast Nat.div_le_self b p) hb
      have h := h1 X hX1 p (hzX.trans (by exact_mod_cast hzp)) (max (a / p) 1) (b / p)
        (le_max_right _ _) hbpX hbp
      calc _ ≤ C1 * ((b / p : ℕ) : ℝ) * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := h
        _ ≤ C1 * ((b : ℝ) / p) * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := by gcongr
        _ = _ := by rw [div_eq_mul_inv]; ring
    have hharm : ∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p), ((p : ℝ))⁻¹ ≤
        2 * Real.log X := by
      have hs : ∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p), ((p : ℝ))⁻¹ ≤
          ∑ p ∈ Finset.Icc 1 b, ((p : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => by positivity)
      have hh : ∑ p ∈ Finset.Icc 1 b, ((p : ℝ))⁻¹ = (harmonic b : ℝ) := by
        simp [harmonic_eq_sum_Icc]
      have hl : Real.log b ≤ Real.log X := by
        rcases Nat.eq_zero_or_pos b with h0 | h0
        · subst h0
          simpa using hlog0.le
        · exact Real.log_le_log (by exact_mod_cast h0) hb
      have := harmonic_le_one_add_log b
      linarith
    have hleaf := h2 X hX2 z hzX a b ha hb
    have habs : Real.log X ^ 1 * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) ≤
        Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
      have h := hLX X hXL
      have he : (-(N + (1:ℕ) + 1) : ℝ) = -(N + 2) := by push_cast; ring
      rwa [he] at h
    rw [pow_one] at habs
    have hbound1 : C1 * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) * (2 * Real.log X) ≤
        2 * C1 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
      have h1' : Real.log X * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) ≤
          Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := habs
      have h2' : (0:ℝ) ≤ 2 * C1 * b := by positivity
      calc C1 * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) * (2 * Real.log X)
          = 2 * C1 * b * (Real.log X * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ))) := by ring
        _ ≤ 2 * C1 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1' h2'
    have hEE : Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) ≤
        Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
      refine le_trans ?_ habs
      have h1' : (0:ℝ) ≤ Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
      have h2' : (1:ℝ) ≤ Real.log X := hlog1
      nlinarith
    rw [key]
    calc _ ≤ |∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
              ∑ m ∈ Finset.Ioc (max (a / p) 1) (b / p),
                (Task308.roughIndicator m p - ω (Real.log m / Real.log p) / Real.log p)| +
            C2 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := (abs_sub _ _).trans (by gcongr)
      _ ≤ ∑ p ∈ (Finset.Icc 1 b).filter (fun p => p.Prime ∧ z ≤ p),
              C1 * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) * (p : ℝ)⁻¹ +
            C2 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hinner)
      _ ≤ C1 * b * Real.exp (-(N + 2) * Real.log X ^ (1 / 3 : ℝ)) * (2 * Real.log X) +
            C2 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
          rw [← Finset.mul_sum]
          gcongr
      _ ≤ 2 * C1 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) +
            C2 * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by linarith
      _ ≤ (max (max (max C1 C2) 3) CL + 2 * C1 + C2 + 10) * b *
            Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
          have hcoef : 2 * C1 + C2 ≤ max (max (max C1 C2) 3) CL + 2 * C1 + C2 + 10 := by linarith
          have hpos : (0:ℝ) ≤ b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hcoef hpos]

set_option maxHeartbeats 2000000 in
/-- Page 51 display 5.17 in the form of the leaf of this file: the Buchstab local density of the
integers of `(a, b]` free of prime factors below `z ≥ X ^ c`, with a stretched exponential
error. -/
private theorem rough_interval_density_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {c : ℝ} (hc : 0 < c) (N : ℝ) (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ c ≤ (z : ℝ) →
      ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X →
        |∑ n ∈ Finset.Ioc a b, (Task308.roughIndicator n z -
            ω (Real.log n / Real.log z) / Real.log z)| ≤
          C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := rough_density_strip_exp ω hω hz hc ⌈1 / c⌉₊ N hN
  refine ⟨C + 2, by linarith, fun X hX z hzX a b ha hb => ?_⟩
  have hX1 : 1 < X := by linarith
  have hk : 1 < c * ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) := by
    have h1 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hc] at h1
    push_cast
    nlinarith
  have hbz : b < z ^ (⌈1 / c⌉₊ + 1) := by
    have h3 : X < (z : ℝ) ^ (⌈1 / c⌉₊ + 1) := by
      calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
        _ < X ^ (c * ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hX1 hk
        _ = (X ^ c) ^ (⌈1 / c⌉₊ + 1) := by
            rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
        _ ≤ (z : ℝ) ^ (⌈1 / c⌉₊ + 1) :=
            pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hzX _
    exact_mod_cast lt_of_le_of_lt hb h3
  calc _ ≤ C * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) :=
        h X (by linarith) z hzX a b ha hb hbz
    _ ≤ (C + 2) * b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by
        have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        have hE : (0:ℝ) ≤ Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
        have hcb : (0:ℝ) ≤ b * Real.exp (-N * Real.log X ^ (1 / 3 : ℝ)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 2) hcb]



end DensityExp

/-! ### The two LEAFs -/

/-- LEAF: P0069 page 51 display 5.17, the rough cofactor `n5` of the E4 term, "a
straightforward consequence of the prime number theorem, with error term `Y exp(-ε L^(1/2))`".
Class HARD. The integers of `(a, b]`, `b ≤ 2Y`, with no prime factor below `z ≥ (2Y)^(1/10)`
have local density `ω(log n / log z) / log z` with error `b T0^(-6)`: each such integer is a
product of at most ten primes, the prime number theorem with error `exp(-ε L^(1/2))` is applied
to each prime and the Buchstab identity sums the densities. Since `exp(-ε L^(1/2))` beats every
power of `T0 = exp(L^(1/3))` the exponent 6 is one admissible choice. This is the `T0` power form
of the proved log power statement `LowerShortC165.leaf_rough_interval_density`. -/
theorem leaf_rough_window (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C ≤ x → ∀ z : ℕ,
      (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) ≤ (z : ℝ) →
      ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ n ∈ Finset.Ioc a b, (Task308.roughIndicator n z -
            ω (Real.log n / Real.log z) / Real.log z)| ≤
          C * b * (perronT0 x ^ 6)⁻¹ := by
  obtain ⟨C0, hC0, h⟩ := rough_interval_density_exp ω hω hz (c := 1 / 10) (N := 8)
    (by norm_num) (by norm_num)
  refine ⟨max (max C0 ((max C0 1) ^ (20 / 11 : ℝ))) 8, by positivity,
    fun x hx z hz a b ha hb => ?_⟩
  have hx8 : (8 : ℝ) ≤ x :=
    (le_max_right (max C0 ((max C0 1) ^ (20 / 11 : ℝ))) 8).trans hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  have hYpos : (0 : ℝ) < Y := by rw [hY]; exact Real.rpow_pos_of_pos hx0 _
  have hY1 : (1 : ℝ) ≤ Y := by
    rw [hY]
    calc (1 : ℝ) = x ^ (0 : ℝ) := (Real.rpow_zero x).symm
      _ ≤ x ^ (11 / 20 + ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hCx : (max C0 1) ^ (20 / 11 : ℝ) ≤ x :=
    (le_max_right C0 ((max C0 1) ^ (20 / 11 : ℝ))).trans
      ((le_max_left (max C0 ((max C0 1) ^ (20 / 11 : ℝ))) 8).trans hx)
  have hX11 : x ^ (11 / 20 : ℝ) ≤ Y := by
    rw [hY]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hCX : C0 ≤ 2 * Y := by
    have h4 : ((max C0 1) ^ (20 / 11 : ℝ)) ^ (11 / 20 : ℝ) = max C0 1 := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ max C0 1)]
      norm_num
    have h3 : ((max C0 1) ^ (20 / 11 : ℝ)) ^ (11 / 20 : ℝ) ≤ x ^ (11 / 20 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hCx (by norm_num)
    have h5 : C0 ≤ x ^ (11 / 20 : ℝ) := by rw [h4] at h3; exact (le_max_left _ _).trans h3
    linarith [h5.trans hX11]
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hbY : (b : ℝ) ≤ 2 * Y := by rw [hY] at hb ⊢; exact hb
  have hzY : (2 * Y) ^ (1 / 10 : ℝ) ≤ (z : ℝ) := by rw [hY] at hz ⊢; exact hz
  have hmain := h (2 * Y) (by linarith) z hzY a b ha hbY
  have hT0pos : (0 : ℝ) < perronT0 x := by unfold perronT0; positivity
  have hTpow : (perronT0 x ^ 6)⁻¹ = Real.exp (-6 * Real.log x ^ (1 / 3 : ℝ)) := by
    unfold perronT0
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlogY : Real.log Y = (11 / 20 + ε) * Real.log x := by
    rw [hY]; exact Real.log_rpow hx0 _
  have hlog2Y : Real.log (2 * Y) = Real.log 2 + (11 / 20 + ε) * Real.log x := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hYpos), hlogY]
  have h27 : (27 / 64 : ℝ) * Real.log x ≤ Real.log (2 * Y) := by
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [hlog2Y]
    nlinarith
  have hr : ((27 / 64 : ℝ) * Real.log x) ^ (1 / 3 : ℝ) ≤ Real.log (2 * Y) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h27 (by norm_num)
  have hr2 : ((27 / 64 : ℝ) * Real.log x) ^ (1 / 3 : ℝ) = (3 / 4) * Real.log x ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hlogx0]
    have h34 : ((27 : ℝ) / 64) ^ (1 / 3 : ℝ) = 3 / 4 := by
      have hcube : ((27 : ℝ) / 64) = (3 / 4) ^ 3 := by norm_num
      rw [hcube, ← Real.rpow_natCast ((3 : ℝ) / 4) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h34]
  have hexp_le : Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ)) ≤
      Real.exp (-6 * Real.log x ^ (1 / 3 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h2 : (3 / 4) * Real.log x ^ (1 / 3 : ℝ) ≤ Real.log (2 * Y) ^ (1 / 3 : ℝ) := by
      rw [← hr2]
      exact hr
    have h1 : (6 : ℝ) * Real.log x ^ (1 / 3 : ℝ) ≤
        8 * Real.log (2 * Y) ^ (1 / 3 : ℝ) := by linarith
    linarith
  rw [hTpow]
  have hK : (0 : ℝ) ≤ C0 * b := mul_nonneg hC0.le hb0
  have hK2 : (0 : ℝ) ≤ b * Real.exp (-6 * Real.log x ^ (1 / 3 : ℝ)) := by positivity
  have hCle : C0 ≤ max (max C0 ((max C0 1) ^ (20 / 11 : ℝ))) 8 :=
    (le_max_left _ _).trans (le_max_left _ _)
  calc |∑ n ∈ Finset.Ioc a b, (Task308.roughIndicator n z -
        ω (Real.log n / Real.log z) / Real.log z)|
      ≤ C0 * b * Real.exp (-8 * Real.log (2 * Y) ^ (1 / 3 : ℝ)) := hmain
    _ ≤ C0 * b * Real.exp (-6 * Real.log x ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_le hK
    _ ≤ max (max C0 ((max C0 1) ^ (20 / 11 : ℝ))) 8 * b *
          Real.exp (-6 * Real.log x ^ (1 / 3 : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_right hCle hK2]


/-! ### The four-prime step: first structural lemmas

`leaf_four_main_window` is the four-prime analogue of the two-prime chain of
`DQ517Window.leaf_two_main_window`, which is fully developed (at this error strength) on branch
`omos/BHP1997-DQ517WindowLeaves-b` lines 1547-7532 as `two_density_main_exp`. The dimension
independent first steps of the four-prime version are below: the Buchstab argument of a quadruple
in the exponent variables, and the consequences of `lowerFourRegion` that any cell decomposition
needs. -/

/-- The Buchstab argument of the E4 sum in the exponent variables `α = log a / log Z`, ..., i.e.
`(s - α - β1 - β2 - β3) / β3 = log (m / (a b c d)) / log d` at `s = log m / log Z`: the
four-prime form of `two_pair_arg_eq`. -/
private theorem four_arg_eq {Z m a b c d : ℝ} (hZ : 0 < Real.log Z) (hm : 0 < m)
    (ha : 0 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d) :
    (Real.log m / Real.log Z - Real.log a / Real.log Z - Real.log b / Real.log Z -
        Real.log c / Real.log Z - Real.log d / Real.log Z) / (Real.log d / Real.log Z) =
      Real.log (m / (a * b * c * d)) / Real.log d := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have hld : 0 < Real.log d := Real.log_pos hd
  have hab : 0 < a * b := by positivity
  have habc : 0 < a * b * c := by positivity
  have habcd : 0 < a * b * c * d := by positivity
  have hnum : Real.log (m / (a * b * c * d)) =
      Real.log m - Real.log a - Real.log b - Real.log c - Real.log d := by
    rw [Real.log_div hm.ne' habcd.ne', Real.log_mul habc.ne' hd0.ne',
      Real.log_mul hab.ne' hc0.ne', Real.log_mul ha.ne' hb0.ne']
    ring
  rw [hnum]
  field_simp

/-- `lowerFourRegion` gives the chain `d ≤ c ≤ b ≤ a` and the lower bound `d ≥ c1 - ε`, which
are the only order facts the E4 cell decomposition uses. -/
private theorem four_region_bounds {ε a b c d : ℝ} (h : lowerFourRegion ε a b c d) :
    (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ d ∧ d ≤ c ∧ c ≤ b ∧ b ≤ a := by
  unfold lowerFourRegion at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- On `E4` the fourth exponent is positive: `d > 1/9` once `0 ≤ ε ≤ 1/10^8`, since the region's
lower bound is `c1 = 124990/1000000`. This is the four-prime form of `lowerTwo_beta_gt`, and it is
what makes `log d` nonzero in the density. -/
private theorem four_region_d_pos {ε a b c d : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8)
    (h : lowerFourRegion ε a b c d) : (1 / 9 : ℝ) < d := by
  have h1 := (four_region_bounds h).1
  have hc : (1 / 9 : ℝ) ≤ (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 := by norm_num
  linarith


/-- A nonzero E4 summand forces `p4 ≥ Z ^ (c1 - ε)` for `c1 = 124990/1000000`: the region's lower
bound on the fourth exponent, read back through `expo`. The four-prime form of `support_ge`; it is
what bounds the fourth prime away from one in the density sum. -/
private theorem four_support_ge {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hx : 1 ≤ x)
    {p4 : ℕ} {a b c : ℝ} (h : lowerFourRegion ε a b c (expo ε x p4)) :
    scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) ≤ (p4 : ℝ) := by
  have hZ1 : 1 < scaleZ ε x := by
    unfold scaleZ shortY
    have hy : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
    nlinarith
  have hZ0 : 0 < scaleZ ε x := by linarith
  have hlogZ : 0 < Real.log (scaleZ ε x) := Real.log_pos hZ1
  have hc := (four_region_bounds h).1
  have hexp : expo ε x p4 = Real.log (p4 : ℝ) / Real.log (scaleZ ε x) := rfl
  rw [hexp] at hc
  have h1 : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) * Real.log (scaleZ ε x) ≤
      Real.log (p4 : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_right hc hlogZ.le
    rwa [div_mul_cancel₀ _ (ne_of_gt hlogZ)] at h2
  have hcoef : 0 < ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) := by
    have hc1 : (1 / 9 : ℝ) ≤ (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 := by norm_num
    linarith
  have hlogb : 0 < Real.log (p4 : ℝ) := by
    have h3 : 0 < ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) *
        Real.log (scaleZ ε x) := by positivity
    linarith
  have hp4pos : (0 : ℝ) < (p4 : ℝ) := by
    rcases Nat.eq_zero_or_pos p4 with h0 | h0
    · rw [h0] at hlogb; simp at hlogb
    · exact_mod_cast h0
  have hZc : 0 < scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) :=
    Real.rpow_pos_of_pos hZ0 _
  rw [← Real.log_rpow (x := scaleZ ε x)
    (y := (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) hZ0] at h1
  exact (Real.log_le_log_iff hZc hp4pos).mp h1


/-- A fixed power of `x` is below any stretched exponential `exp (-N (log x)^(1/3))` beyond a
threshold: `x ^ (-δ) = exp (-δ log x)` and `δ log x >= N (log x)^(1/3)` once
`log x >= (N / δ)^(3/2)`. This is the conversion that makes the quadrature's power saving
`x ^ (-(1/100))` of `four_exponent_quadrature_power` deliver the leaf's error form. -/
private theorem rpow_neg_le_exp_cbrt {δ N : ℝ} (hδ : 0 < δ) (hN : 0 < N) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → x ^ (-δ) ≤ Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) := by
  refine ⟨Real.exp (max ((N / δ) ^ (3 / 2 : ℝ)) 1), fun x hx => ?_⟩
  have hX1 : (1 : ℝ) ≤ Real.exp (max ((N / δ) ^ (3 / 2 : ℝ)) 1) :=
    Real.one_le_exp (le_trans zero_le_one (le_max_right _ _))
  have hx1 : (1 : ℝ) ≤ x := hX1.trans hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hK0 : 0 ≤ (N / δ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hLK : (N / δ) ^ (3 / 2 : ℝ) ≤ Real.log x := by
    have h1 : Real.log (Real.exp (max ((N / δ) ^ (3 / 2 : ℝ)) 1)) ≤ Real.log x :=
      Real.log_le_log (Real.exp_pos _) hx
    rw [Real.log_exp] at h1
    exact (le_max_left _ _).trans h1
  have hpow : N / δ ≤ Real.log x ^ (2 / 3 : ℝ) := by
    have h1 : ((N / δ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤ (Real.log x) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hK0 hLK (by norm_num)
    have h2 : ((N / δ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = N / δ := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N / δ)]
      norm_num
    rwa [h2] at h1
  have hA : N ≤ δ * Real.log x ^ (2 / 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hpow hδ.le
    rw [div_mul_cancel₀ _ (ne_of_gt hδ)] at h1
    linarith [h1]
  have hL1 : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hlog0 _
  have hlogpos : 0 < Real.log x :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < N / δ) _) hLK
  have h3 : Real.log x ^ (2 / 3 : ℝ) * Real.log x ^ (1 / 3 : ℝ) = Real.log x := by
    rw [← Real.rpow_add hlogpos]
    norm_num
  have harg : N * Real.log x ^ (1 / 3 : ℝ) ≤ δ * Real.log x := by
    calc N * Real.log x ^ (1 / 3 : ℝ) ≤
        (δ * Real.log x ^ (2 / 3 : ℝ)) * Real.log x ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hA hL1
      _ = δ * Real.log x := by rw [mul_assoc, h3]
  have hexp : x ^ (-δ) = Real.exp (-δ * Real.log x) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    ring
  rw [hexp]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem four_exponent_riemann_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ N : ℝ, 0 < N → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m : ℕ, ⌊x ^ (11 / 20 + ε)⌋₊ < m →
      m ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ →
      |(∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          (if (Real.log (m : ℝ) / Real.log (scaleZ ε x) - expo ε x i.1 - expo ε x i.2.1 - expo ε x i.2.2.1 -
                expo ε x i.2.2.2) / expo ε x i.2.2.2 < 1 then 0
            else ω ((Real.log (m : ℝ) / Real.log (scaleZ ε x) - expo ε x i.1 - expo ε x i.2.1 - expo ε x i.2.2.1 -
                expo ε x i.2.2.2) / expo ε x i.2.2.2) /
              (expo ε x i.1 * expo ε x i.2.1 * expo ε x i.2.2.1 * expo ε x i.2.2.2 ^ 2)) *
          (1 / ((i.1 : ℝ) * Real.log (scaleZ ε x)) * (1 / ((i.2.1 : ℝ) * Real.log (scaleZ ε x))) *
            (1 / ((i.2.2.1 : ℝ) * Real.log (scaleZ ε x))) * (1 / ((i.2.2.2 : ℝ) * Real.log (scaleZ ε x))))) -
        lowerFourDensityAt ω ε (Real.log (m : ℝ) / Real.log (scaleZ ε x))| ≤ C * Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) := by
  intro N hN
  obtain ⟨C0, hC0, hp⟩ := four_exponent_quadrature_power ω hω hz hε hε8
  obtain ⟨X, hX⟩ := rpow_neg_le_exp_cbrt (δ := 1 / 100) (N := N) (by norm_num) hN
  refine ⟨max C0 X, fun x hx m hm1 hm2 => ?_⟩
  have hxC0 : C0 ≤ x := (le_max_left _ _).trans hx
  have hxX : X ≤ x := (le_max_right _ _).trans hx
  have hfin : |fourExponentMixed ω ε x (Real.log (m : ℝ) / Real.log (scaleZ ε x)) 0 -
      lowerFourDensityAt ω ε (Real.log (m : ℝ) / Real.log (scaleZ ε x))| ≤
        max C0 X * Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) := by
    have hp' := hp x hxC0 m hm1 hm2
    have h1 : C0 * x ^ (-(1 / 100) : ℝ) ≤ C0 * Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hX x hxX) (le_trans zero_le_one hC0)
    have h2 : C0 * Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) ≤
        max C0 X * Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    linarith [hp', h1, h2]
  convert hfin using 2
  congr 1
  unfold fourExponentMixed
  dsimp only
  refine Finset.sum_congr rfl fun i hi => ?_
  have hr := (Finset.mem_filter.mp hi).2.2.2.2
  simp only [fourExponentKernel, if_pos hr]

private theorem four_integer_riemann_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ N : ℝ, 0 < N → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m : ℕ, ⌊x ^ (11 / 20 + ε)⌋₊ < m →
      m ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ →
      |(∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          1 / Real.log (i.1 : ℝ) * (1 / Real.log (i.2.1 : ℝ)) * (1 / Real.log (i.2.2.1 : ℝ)) * (1 / Real.log (i.2.2.2 : ℝ)) *
          (ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
              (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
            Real.log (i.2.2.2 : ℝ) /
              ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ)))) -
        lowerFourDensityAt ω ε (Real.log (m : ℝ) / Real.log (scaleZ ε x)) /
          Real.log (scaleZ ε x)| ≤ C * Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) := by
  intro N hN
  obtain ⟨C, hC⟩ := four_exponent_riemann_exp ω hω hz hε hε8 N hN
  refine ⟨max C 1, fun x hx m hm1 hm2 => ?_⟩
  have hxC : C ≤ x := (le_max_left _ _).trans hx
  have hx1 : (1 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hL : 0 ≤ Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
  have hZ4 : (4 : ℝ) ≤ scaleZ ε x := by
    have h1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
    unfold scaleZ shortY
    linarith
  have hlZ1 : 1 ≤ Real.log (scaleZ ε x) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlZ0 : 0 < Real.log (scaleZ ε x) := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hm1
  have hv : ∀ n : ℕ, 1 / 10 ≤ expo ε x n →
      (0 : ℝ) < (n : ℝ) ∧ Real.log (n : ℝ) = expo ε x n * Real.log (scaleZ ε x) ∧ 0 < expo ε x n := by
    intro n h
    have e : Real.log (n : ℝ) = expo ε x n * Real.log (scaleZ ε x) := by
      unfold expo
      rw [div_mul_cancel₀ _ hlZ0.ne']
    have hlog : 0 < Real.log (n : ℝ) := by
      rw [e]
      exact mul_pos (by linarith) hlZ0
    have hn : n ≠ 0 := by
      rintro rfl
      simp at hlog
    exact ⟨by exact_mod_cast Nat.pos_of_ne_zero hn, e, by linarith⟩
  have gen : ∀ W a b c d n1 n2 n3 n4 l : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → n1 ≠ 0 → n2 ≠ 0 →
      n3 ≠ 0 → n4 ≠ 0 → l ≠ 0 →
      1 / (a * l) * (1 / (b * l)) * (1 / (c * l)) * (1 / (d * l)) *
          (W / (d * l) / (n1 * n2 * n3 * n4)) =
        W / (a * b * c * d ^ 2) *
          (1 / (n1 * l) * (1 / (n2 * l)) * (1 / (n3 * l)) * (1 / (n4 * l))) / l := by
    intro W a b c d n1 n2 n3 n4 l ha hb hc hd h1 h2 h3 h4 hl
    field_simp
  have key : ∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          1 / Real.log (i.1 : ℝ) * (1 / Real.log (i.2.1 : ℝ)) * (1 / Real.log (i.2.2.1 : ℝ)) * (1 / Real.log (i.2.2.2 : ℝ)) *
          (ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
              (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
            Real.log (i.2.2.2 : ℝ) /
              ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ))) =
      (∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          (if (Real.log (m : ℝ) / Real.log (scaleZ ε x) - expo ε x i.1 - expo ε x i.2.1 - expo ε x i.2.2.1 -
                expo ε x i.2.2.2) / expo ε x i.2.2.2 < 1 then 0
            else ω ((Real.log (m : ℝ) / Real.log (scaleZ ε x) - expo ε x i.1 - expo ε x i.2.1 - expo ε x i.2.2.1 -
                expo ε x i.2.2.2) / expo ε x i.2.2.2) /
              (expo ε x i.1 * expo ε x i.2.1 * expo ε x i.2.2.1 * expo ε x i.2.2.2 ^ 2)) *
          (1 / ((i.1 : ℝ) * Real.log (scaleZ ε x)) * (1 / ((i.2.1 : ℝ) * Real.log (scaleZ ε x))) *
            (1 / ((i.2.2.1 : ℝ) * Real.log (scaleZ ε x))) * (1 / ((i.2.2.2 : ℝ) * Real.log (scaleZ ε x))))) / Real.log (scaleZ ε x) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨-, -, -, -, hR⟩ := Finset.mem_filter.mp hi
    obtain ⟨hd, hdc, hcb, hba, -, -⟩ := Decomp514a.four_density_region_box hε hε8 hR
    obtain ⟨p1, l1, q1⟩ := hv i.1 (by linarith)
    obtain ⟨p2, l2, q2⟩ := hv i.2.1 (by linarith)
    obtain ⟨p3, l3, q3⟩ := hv i.2.2.1 (by linarith)
    obtain ⟨p4, l4, q4⟩ := hv i.2.2.2 (by linarith)
    have hlogq : Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
        (i.2.2.2 : ℝ))) =
        (Real.log (m : ℝ) / Real.log (scaleZ ε x) - expo ε x i.1 - expo ε x i.2.1 - expo ε x i.2.2.1 -
          expo ε x i.2.2.2) * Real.log (scaleZ ε x) := by
      rw [Real.log_div hm0.ne' (by positivity), Real.log_mul (by positivity) p4.ne',
        Real.log_mul (by positivity) p3.ne', Real.log_mul p1.ne' p2.ne', l1, l2, l3, l4]
      field_simp
      ring
    have hu : Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
        (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ) =
        (Real.log (m : ℝ) / Real.log (scaleZ ε x) - expo ε x i.1 - expo ε x i.2.1 - expo ε x i.2.2.1 -
                expo ε x i.2.2.2) / expo ε x i.2.2.2 := by
      rw [hlogq, l4, mul_div_mul_right _ _ hlZ0.ne']
    rw [hu, l1, l2, l3, l4]
    by_cases hlt : (Real.log (m : ℝ) / Real.log (scaleZ ε x) - expo ε x i.1 - expo ε x i.2.1 - expo ε x i.2.2.1 -
                expo ε x i.2.2.2) / expo ε x i.2.2.2 < 1
    · rw [if_pos hlt, hz _ hlt]
      simp
    · rw [if_neg hlt]
      exact gen _ _ _ _ _ _ _ _ _ _ q1.ne' q2.ne' q3.ne' q4.ne' p1.ne' p2.ne' p3.ne' p4.ne'
        hlZ0.ne'
  rw [key, ← sub_div, abs_div, abs_of_pos hlZ0]
  have h := hC x hxC m hm1 hm2
  calc _ ≤ |(∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          (if (Real.log (m : ℝ) / Real.log (scaleZ ε x) - expo ε x i.1 - expo ε x i.2.1 - expo ε x i.2.2.1 -
                expo ε x i.2.2.2) / expo ε x i.2.2.2 < 1 then 0
            else ω ((Real.log (m : ℝ) / Real.log (scaleZ ε x) - expo ε x i.1 - expo ε x i.2.1 - expo ε x i.2.2.1 -
                expo ε x i.2.2.2) / expo ε x i.2.2.2) /
              (expo ε x i.1 * expo ε x i.2.1 * expo ε x i.2.2.1 * expo ε x i.2.2.2 ^ 2)) *
          (1 / ((i.1 : ℝ) * Real.log (scaleZ ε x)) * (1 / ((i.2.1 : ℝ) * Real.log (scaleZ ε x))) *
            (1 / ((i.2.2.1 : ℝ) * Real.log (scaleZ ε x))) * (1 / ((i.2.2.2 : ℝ) * Real.log (scaleZ ε x))))) -
        lowerFourDensityAt ω ε (Real.log (m : ℝ) / Real.log (scaleZ ε x))| := div_le_self (abs_nonneg _) hlZ1
    _ ≤ C * Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) := h
    _ ≤ max C 1 * Real.exp (-N * Real.log x ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hL


/-! ### The stretched exponential error versions of the outer-prime transfers

`four_density_main` and its pointwise input `four_quad_density_pointwise` are proved in
`FourDensityMain517.lean` with a log power error `log x ^ (-A)`, from the log power prime number
theorem `pnt_interval_nat` of `PrimeWeighted517.lean`. The leaf `leaf_four_main_window` needs the
stretched exponential error `b exp(-N (log x)^(1/3))` of `DQ517StrongPNTInput.psi_error_stretched`
instead, which no log power implies. The prime number theorem in that form is
`prime_prefix_level_exp` above; what is missing is the partial summation in the four outer
primes at that strength. The lemmas below redo `four_pnt_reciprocal`, `four_fibre_fixed_level`,
`four_fibre_level`, `four_transfer_iterated`, `four_transfer_iterated_level` and
`four_transfer_scales` of `FourDensityMain517a.lean` with `Real.log L ^ (-A)` replaced by
`Real.exp (-N * Real.log L ^ (1/3))`. The geometric part of every argument is unchanged, so the
bodies are transcriptions with the monotonicity of the exponential in place of the monotonicity of
the log power. All declarations are private. -/

/-- The prime number theorem with partial summation and the stretched exponential error: the
analogue of `four_pnt_reciprocal` for the window chain, with `log L ^ (-A)` replaced by
`exp (-N (log L)^(1/3))`. -/
private theorem four_pnt_reciprocal_exp (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C : ℝ, ∀ L U : ℕ, C ≤ (L : ℝ) → L ≤ U → ∀ (f : ℕ → ℝ) (M V : ℝ), 0 ≤ M →
      (∀ n ∈ Finset.Icc (L + 1) U, |f n| ≤ M) →
      ∑ i ∈ Finset.Ico (L + 1) U, |f (i + 1) - f i| ≤ V →
      |∑ n ∈ Finset.Ioc L U, (primeWeight n - 1 / Real.log (n : ℝ)) * (f n / n)| ≤
        C * (M * (2 + Real.log U) + V) * Real.exp (-N₀ * Real.log (L : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨C1, hC1, h⟩ := prime_prefix_level_exp (c := 1) (N := N₀) (by norm_num) hN₀
  refine ⟨max C1 3, fun L U hCL hLU f M V hM0 hf hV => ?_⟩
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := (le_max_right _ _).trans hCL
  have hLC : C1 ≤ (L : ℝ) := (le_max_left _ _).trans hCL
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hlL : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hV
  have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hL1.trans hLU
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU1
  have hE0 : 0 ≤ Real.exp (-N₀ * Real.log (L : ℝ) ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
  have hR : ∀ i : ℕ, L ≤ i → i ≤ U →
      |∑ m ∈ Finset.Ioc L i, (primeWeight m - 1 / Real.log (m : ℝ))| ≤
        C1 * Real.exp (-N₀ * Real.log (L : ℝ) ^ (1 / 3 : ℝ)) * i := by
    intro i hLi _
    have hLi' : (L : ℝ) ≤ (i : ℝ) := by exact_mod_cast hLi
    have hiC1 : C1 ≤ (i : ℝ) := hLC.trans hLi'
    have h1 := h (i : ℝ) hiC1 (i : ℝ) (by rw [Real.rpow_one]) le_rfl L i hLi le_rfl
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := (by linarith : (1 : ℝ) ≤ (L : ℝ)).trans hLi'
    have hlogi : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg hi1
    have hlogle : Real.log (L : ℝ) ≤ Real.log (i : ℝ) := Real.log_le_log (by linarith) hLi'
    have hpow : Real.log (L : ℝ) ^ (1 / 3 : ℝ) ≤ Real.log (i : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hlogle (by norm_num)
    have hexp : Real.exp (-N₀ * Real.log (i : ℝ) ^ (1 / 3 : ℝ)) ≤
        Real.exp (-N₀ * Real.log (L : ℝ) ^ (1 / 3 : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    calc _ ≤ C1 * (i : ℝ) * Real.exp (-N₀ * Real.log (i : ℝ) ^ (1 / 3 : ℝ)) := h1
      _ ≤ C1 * (i : ℝ) * Real.exp (-N₀ * Real.log (L : ℝ) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (by linarith) hi0)
      _ = C1 * Real.exp (-N₀ * Real.log (L : ℝ) ^ (1 / 3 : ℝ)) * i := by ring
  have key := four_abel_reciprocal (fun m => primeWeight m - 1 / Real.log (m : ℝ)) f hL1 hLU
    hM0 (mul_nonneg (by linarith) hE0) hf hV hR
  refine key.trans ?_
  have hK : 0 ≤ M * (2 + Real.log U) + V := by positivity
  calc C1 * Real.exp (-N₀ * Real.log (L : ℝ) ^ (1 / 3 : ℝ)) * (M * (2 + Real.log U) + V)
      = C1 * ((M * (2 + Real.log U) + V) *
          Real.exp (-N₀ * Real.log (L : ℝ) ^ (1 / 3 : ℝ))) := by ring
    _ ≤ max C1 3 * ((M * (2 + Real.log U) + V) *
          Real.exp (-N₀ * Real.log (L : ℝ) ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hK hE0)
    _ = _ := by ring

/-- The fibre of the E4 sum along one outer prime which is not the level, with the stretched
exponential error: the analogue of `four_fibre_fixed_level`, error `exp (-N (log L0)^(1/3))`. -/
private theorem four_fibre_fixed_level_exp (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L0 N : ℕ, C ≤ (L0 : ℝ) → L0 ≤ N → ∀ ω : ℝ → ℝ,
      LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω →
      LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω →
      ∀ (P : ℕ → Prop) [DecidablePred P] (J t lq Dr : ℝ), 0 < lq → 0 < Dr →
      (∀ n : ℕ, n ≤ L0 → ¬ P n) →
      ∑ i ∈ Finset.Ico (L0 + 1) N,
        |(if P (i + 1) then (1 : ℝ) else 0) - (if P i then (1 : ℝ) else 0)| ≤ J →
      |∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
          (if P n then ω ((t - Real.log (n : ℝ)) / lq) / lq / (Dr * (n : ℝ)) else 0)| ≤
        C * ((2 + J + Real.log (N : ℝ) / lq) / (lq * Dr)) * (2 + Real.log (N : ℝ)) *
          Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨C0, hC0⟩ := four_pnt_reciprocal_exp N₀ hN₀
  refine ⟨max C0 3, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro L0 N hCL hLN ω hω hz P _ J t lq Dr hlq hDr hlow hJ
  have hL3 : (3 : ℝ) ≤ (L0 : ℝ) := (le_max_right _ _).trans hCL
  have hL1 : 1 ≤ L0 := by
    have : (1 : ℝ) ≤ (L0 : ℝ) := by linarith
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hL1.trans hLN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hJ0 : 0 ≤ J := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hJ
  have hκ : 0 < lq * Dr := mul_pos hlq hDr
  have hE0 : 0 ≤ Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ n, u n = (t - Real.log (n : ℝ)) / lq := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ n, G n = ω (max (u n) 1) / (lq * Dr) := ⟨_, fun _ => rfl⟩
  have hω0 : ∀ v : ℝ, 0 ≤ ω v := Decomp514a.four_density_buchstab_nonneg hω hz
  have hω1 : ∀ v : ℝ, ω v ≤ 1 :=
    LeanLab.ChenDoubleSieve.Wu04Functional.extended_buchstab_le_one hω hz
  have hGM : ∀ n : ℕ, |G n| ≤ 1 / (lq * Dr) := fun n => by
    rw [hG, abs_div, abs_of_pos hκ, abs_of_nonneg (hω0 _)]
    exact div_le_div_of_nonneg_right (hω1 _) hκ.le
  have hlogmono : ∀ i : ℕ, Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · exact Real.log_le_log (by exact_mod_cast hi) (by push_cast; linarith)
  have hustep : ∀ i : ℕ, u (i + 1) ≤ u i := fun i => by
    rw [hu, hu]
    exact div_le_div_of_nonneg_right (by linarith [hlogmono i]) hlq.le
  have hsub : Finset.Ioc L0 N ⊆ Finset.Icc 1 N := fun n hn => by
    have := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hsplit : ∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
        (if P n then ω ((t - Real.log (n : ℝ)) / lq) / lq / (Dr * (n : ℝ)) else 0) =
      ∑ n ∈ Finset.Ioc L0 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
        ((G n * (if (P n ∧ 1 ≤ u n) then (1 : ℝ) else 0)) / (n : ℝ)) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      congr 1
      by_cases hP : P n
      · by_cases hQ : 1 ≤ u n
        · rw [if_pos hP, if_pos ⟨hP, hQ⟩, hG, max_eq_left hQ, hu]
          field_simp
        · rw [if_pos hP, if_neg (fun h => hQ h.2), ← hu, hz _ (not_le.mp hQ)]
          simp
      · rw [if_neg hP, if_neg (fun h => hP h.1)]
        simp
    · intro n hn hn'
      have hn1 := Finset.mem_Icc.mp hn
      have hnL : n ≤ L0 := by
        by_contra h
        exact hn' (Finset.mem_Ioc.mpr ⟨by omega, hn1.2⟩)
      rw [if_neg (hlow n hnL)]
      simp
  rw [hsplit]
  have hVG : ∑ i ∈ Finset.Ico (L0 + 1) N, |G (i + 1) - G i| ≤
      Real.log (N : ℝ) / lq / (lq * Dr) := by
    have hpt : ∀ i ∈ Finset.Ico (L0 + 1) N, |G (i + 1) - G i| ≤
        (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) / lq / (lq * Dr) := by
      intro i _
      rw [hG, hG, ← sub_div, abs_div, abs_of_pos hκ]
      refine div_le_div_of_nonneg_right ?_ hκ.le
      refine (Decomp514a.four_density_buchstab_lipschitz hω hz (le_max_right _ _)
        (le_max_right _ _)).trans ?_
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hustep i]), hu, hu, ← sub_div]
      exact le_of_eq (by ring)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_div, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hlq.le) hκ.le
    rcases Nat.lt_or_ge N (L0 + 1) with h | h
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      exact hlogN
    · rw [Finset.sum_Ico_sub (f := fun n : ℕ => Real.log (n : ℝ)) h]
      have : 0 ≤ Real.log ((L0 + 1 : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
      linarith
  have hQ := indicator_variation_anti_le_one (fun n : ℕ => 1 ≤ u n)
    (fun i h => h.trans (hustep i)) (L0 + 1) N
  have hS := (indicator_variation_and_le P (fun n : ℕ => 1 ≤ u n)
    (Finset.Ico (L0 + 1) N)).trans (add_le_add hJ hQ)
  have hM0 : (0 : ℝ) ≤ 1 / (lq * Dr) := by positivity
  have hV := variation_mul_le G (fun n : ℕ => if (P n ∧ 1 ≤ u n) then (1 : ℝ) else 0)
    (a := L0 + 1) (b := N) hM0 (fun n _ => hGM n)
    (fun n _ => by
      by_cases h : (P n ∧ 1 ≤ u n) <;> simp [h]) hVG hS
  have hfM : ∀ n ∈ Finset.Icc (L0 + 1) N,
      |G n * (if (P n ∧ 1 ≤ u n) then (1 : ℝ) else 0)| ≤ 1 / (lq * Dr) := by
    intro n _
    by_cases h : (P n ∧ 1 ≤ u n)
    · rw [if_pos h, mul_one]
      exact hGM n
    · rw [if_neg h, mul_zero, abs_zero]
      exact hM0
  have key := hC0 L0 N ((le_max_left _ _).trans hCL) hLN
    (fun n : ℕ => G n * (if (P n ∧ 1 ≤ u n) then (1 : ℝ) else 0)) (1 / (lq * Dr))
    (Real.log (N : ℝ) / lq / (lq * Dr) + 1 / (lq * Dr) * (J + 1)) hM0 hfM hV
  refine key.trans ?_
  have hr : 0 ≤ Real.log (N : ℝ) / lq := div_nonneg hlogN hlq.le
  have hbound : 1 / (lq * Dr) * (2 + Real.log (N : ℝ)) +
      (Real.log (N : ℝ) / lq / (lq * Dr) + 1 / (lq * Dr) * (J + 1)) ≤
      (2 + J + Real.log (N : ℝ) / lq) / (lq * Dr) * (2 + Real.log (N : ℝ)) := by
    have e1 : 1 / (lq * Dr) * (2 + Real.log (N : ℝ)) +
        (Real.log (N : ℝ) / lq / (lq * Dr) + 1 / (lq * Dr) * (J + 1)) =
        1 / (lq * Dr) * (2 + Real.log (N : ℝ) + Real.log (N : ℝ) / lq + J + 1) := by ring
    have e2 : (2 + J + Real.log (N : ℝ) / lq) / (lq * Dr) * (2 + Real.log (N : ℝ)) =
        1 / (lq * Dr) * ((2 + J + Real.log (N : ℝ) / lq) * (2 + Real.log (N : ℝ))) := by ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    nlinarith [mul_nonneg hJ0 hlogN, mul_nonneg hr hlogN]
  have hK0 : 0 ≤ max C0 3 := le_trans (by norm_num) (le_max_right _ _)
  have hC0nn : 0 ≤ 1 / (lq * Dr) * (2 + Real.log (N : ℝ)) +
      (Real.log (N : ℝ) / lq / (lq * Dr) + 1 / (lq * Dr) * (J + 1)) := by positivity
  calc C0 * (1 / (lq * Dr) * (2 + Real.log (N : ℝ)) +
        (Real.log (N : ℝ) / lq / (lq * Dr) + 1 / (lq * Dr) * (J + 1))) *
        Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ))
      ≤ max C0 3 * (1 / (lq * Dr) * (2 + Real.log (N : ℝ)) +
        (Real.log (N : ℝ) / lq / (lq * Dr) + 1 / (lq * Dr) * (J + 1))) *
        Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hC0nn) hE0
    _ ≤ max C0 3 * ((2 + J + Real.log (N : ℝ) / lq) / (lq * Dr) * (2 + Real.log (N : ℝ))) *
        Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hK0) hE0
    _ = _ := by ring

/-- The fibre of `four_fibre_fixed_level` summed over the other three outer variables, with the
stretched exponential error: the analogue of `four_transfer_iterated`. -/
private theorem four_transfer_iterated_exp (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L0 N : ℕ, C ≤ (L0 : ℝ) → L0 ≤ N → ∀ ω : ℝ → ℝ,
      LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω →
      LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω →
      ∀ (cond : ℕ → ℕ → ℕ → ℕ → Prop) [∀ o1 o2 q n, Decidable (cond o1 o2 q n)]
        (J lam μ : ℝ), 0 < lam →
      (∀ o1 o2 q n, cond o1 o2 q n → L0 < n ∧ lam ≤ Real.log (q : ℝ)) →
      (∀ o1 o2 q, ∑ i ∈ Finset.Ico (L0 + 1) N,
        |(if cond o1 o2 q (i + 1) then (1 : ℝ) else 0) -
          (if cond o1 o2 q i then (1 : ℝ) else 0)| ≤ J) →
      ∑ o1 ∈ Finset.Icc 1 N, ∑ o2 ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 N,
        |∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
          (if cond o1 o2 q n then
            ω ((Real.log (μ / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) - Real.log (n : ℝ)) /
                Real.log (q : ℝ)) / Real.log (q : ℝ) /
              ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ) * (n : ℝ)) else 0)| ≤
        C * ((2 + J + Real.log (N : ℝ) / lam) / lam) * (2 + Real.log (N : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 3 * Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := four_fibre_fixed_level_exp N₀ hN₀
  refine ⟨max C 1, le_trans hC0 (le_max_left _ _), ?_⟩
  intro L0 N hCL hLN ω hω hz cond _ J lam μ hlam h1 hJ
  have hL1 : (1 : ℝ) ≤ (L0 : ℝ) := (le_max_right _ _).trans hCL
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := hL1.trans (by exact_mod_cast hLN)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hJ0 : 0 ≤ J := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hJ 1 1 1)
  have hE0 : 0 ≤ Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
  have hR0 : 0 ≤ (2 + J + Real.log (N : ℝ) / lam) / lam :=
    div_nonneg (by have := div_nonneg hlogN hlam.le; linarith) hlam.le
  have hW0 : 0 ≤ 2 + Real.log (N : ℝ) := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C * ((2 + J + Real.log (N : ℝ) / lam) / lam) *
      (2 + Real.log (N : ℝ)) * Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC0 hR0) hW0) hE0
  have hfib : ∀ o1 ∈ Finset.Icc 1 N, ∀ o2 ∈ Finset.Icc 1 N, ∀ q ∈ Finset.Icc 1 N,
      |∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
          (if cond o1 o2 q n then
            ω ((Real.log (μ / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) - Real.log (n : ℝ)) /
                Real.log (q : ℝ)) / Real.log (q : ℝ) /
              ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ) * (n : ℝ)) else 0)| ≤
        K * (1 / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) := by
    intro o1 ho1 o2 ho2 q hq
    have ho1' : (0 : ℝ) < (o1 : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ho1).1
    have ho2' : (0 : ℝ) < (o2 : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ho2).1
    have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
    have hDr : 0 < (o1 : ℝ) * (o2 : ℝ) * (q : ℝ) := by positivity
    by_cases hex : ∃ n, cond o1 o2 q n
    · obtain ⟨n0, hn0⟩ := hex
      have hlq := (h1 _ _ _ _ hn0).2
      have hlq0 : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hlam hlq
      have key := hC L0 N ((le_max_left _ _).trans hCL) hLN ω hω hz
        (fun n => cond o1 o2 q n) J (Real.log (μ / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))))
        (Real.log (q : ℝ)) ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ)) hlq0 hDr
        (fun n hn hc => by
          have := (h1 _ _ _ _ hc).1
          omega) (hJ o1 o2 q)
      refine key.trans ?_
      have h2 : Real.log (N : ℝ) / Real.log (q : ℝ) ≤ Real.log (N : ℝ) / lam :=
        div_le_div_of_nonneg_left hlogN hlam hlq
      have hfrac : (2 + J + Real.log (N : ℝ) / Real.log (q : ℝ)) /
          (Real.log (q : ℝ) * ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) ≤
          (2 + J + Real.log (N : ℝ) / lam) / lam *
            (1 / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) := by
        rw [div_mul_div_comm, mul_one]
        exact div_le_div₀ (by have := div_nonneg hlogN hlam.le; linarith) (by linarith)
          (mul_pos hlam hDr) (mul_le_mul_of_nonneg_right hlq hDr.le)
      calc C * ((2 + J + Real.log (N : ℝ) / Real.log (q : ℝ)) /
              (Real.log (q : ℝ) * ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ)))) *
            (2 + Real.log (N : ℝ)) * Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ))
          ≤ C * ((2 + J + Real.log (N : ℝ) / lam) / lam *
              (1 / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ)))) *
            (2 + Real.log (N : ℝ)) * Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfrac hC0) hW0) hE0
        _ = K * (1 / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) := by
            rw [hK]
            ring
    · have hex' : ∀ n, ¬ cond o1 o2 q n := fun n hn => hex ⟨n, hn⟩
      rw [Finset.sum_eq_zero fun n _ => by rw [if_neg (hex' n), mul_zero], abs_zero]
      exact mul_nonneg hK0 (by positivity)
  have hT0 : 0 ≤ (1 + Real.log (N : ℝ)) ^ 3 := by positivity
  calc _ ≤ ∑ o1 ∈ Finset.Icc 1 N, ∑ o2 ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 N,
          K * (1 / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) :=
        Finset.sum_le_sum fun o1 ho1 => Finset.sum_le_sum fun o2 ho2 =>
          Finset.sum_le_sum fun q hq => hfib o1 ho1 o2 ho2 q hq
    _ = K * ∑ o1 ∈ Finset.Icc 1 N, ∑ o2 ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 N,
          1 / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ)) := by
        simp only [Finset.mul_sum]
    _ ≤ K * (1 + Real.log (N : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left (four_triple_reciprocal N) hK0
    _ = C * (((2 + J + Real.log (N : ℝ) / lam) / lam) * (2 + Real.log (N : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 3 * Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ))) := by
        rw [hK]
        ring
    _ ≤ max C 1 * (((2 + J + Real.log (N : ℝ) / lam) / lam) * (2 + Real.log (N : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 3 * Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (mul_nonneg (mul_nonneg hR0 hW0) hT0) hE0)
    _ = _ := by ring

/-- The fibre of the E4 sum along the level `p4`, with the stretched exponential error: the
analogue of `four_fibre_level`. -/
private theorem four_fibre_level_exp (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L0 N : ℕ, C ≤ (L0 : ℝ) → L0 ≤ N → ∀ ω : ℝ → ℝ,
      LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω →
      LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω →
      ∀ (P : ℕ → Prop) [DecidablePred P] (J t τ Dr : ℝ), 0 < Dr → |t| ≤ τ →
      (∀ n : ℕ, n ≤ L0 → ¬ P n) →
      ∑ i ∈ Finset.Ico (L0 + 1) N,
        |(if P (i + 1) then (1 : ℝ) else 0) - (if P i then (1 : ℝ) else 0)| ≤ J →
      |∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
          (if P n then ω ((t - Real.log (n : ℝ)) / Real.log (n : ℝ)) / Real.log (n : ℝ) /
            (Dr * (n : ℝ)) else 0)| ≤
        C * ((3 + J + τ / Real.log (L0 : ℝ)) / (Real.log (L0 : ℝ) * Dr)) *
          (2 + Real.log (N : ℝ)) * Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨C0, hC0⟩ := four_pnt_reciprocal_exp N₀ hN₀
  refine ⟨max C0 3, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro L0 N hCL hLN ω hω hz P _ J t τ Dr hDr hτ hlow hJ
  have hL3 : (3 : ℝ) ≤ (L0 : ℝ) := (le_max_right _ _).trans hCL
  have hL1 : 1 ≤ L0 := by
    have : (1 : ℝ) ≤ (L0 : ℝ) := by linarith
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hL1.trans hLN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hJ0 : 0 ≤ J := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hJ
  have hτ0 : 0 ≤ τ := (abs_nonneg t).trans hτ
  have hlL : 0 < Real.log (L0 : ℝ) := Real.log_pos (by linarith)
  have hκ : 0 < Real.log (L0 : ℝ) * Dr := mul_pos hlL hDr
  have hE0 : 0 ≤ Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
  have hlogge : ∀ n : ℕ, L0 + 1 ≤ n → Real.log (L0 : ℝ) ≤ Real.log (n : ℝ) := fun n hn =>
    Real.log_le_log (by linarith) (by exact_mod_cast (Nat.le_succ L0).trans hn)
  have hlogmono : ∀ i : ℕ, Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · exact Real.log_le_log (by exact_mod_cast hi) (by push_cast; linarith)
  obtain ⟨g2, hg2⟩ : ∃ g2 : ℕ → ℝ, ∀ n, g2 n = 1 / Real.log (n : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ n, u n = (t - Real.log (n : ℝ)) / Real.log (n : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ → ℝ, ∀ n, g1 n = ω (max (u n) 1) := ⟨_, fun _ => rfl⟩
  have hω0 : ∀ v : ℝ, 0 ≤ ω v := Decomp514a.four_density_buchstab_nonneg hω hz
  have hω1 : ∀ v : ℝ, ω v ≤ 1 :=
    LeanLab.ChenDoubleSieve.Wu04Functional.extended_buchstab_le_one hω hz
  have hg2pos : ∀ n : ℕ, L0 + 1 ≤ n → 0 < g2 n := fun n hn => by
    rw [hg2]
    exact one_div_pos.mpr (lt_of_lt_of_le hlL (hlogge n hn))
  have hg2le : ∀ n : ℕ, L0 + 1 ≤ n → g2 n ≤ 1 / Real.log (L0 : ℝ) := fun n hn => by
    rw [hg2]
    exact one_div_le_one_div_of_le hlL (hlogge n hn)
  have hg2step : ∀ i : ℕ, L0 + 1 ≤ i → g2 (i + 1) ≤ g2 i := fun i hi => by
    rw [hg2, hg2]
    exact one_div_le_one_div_of_le (lt_of_lt_of_le hlL (hlogge i hi)) (hlogmono i)
  have hueq : ∀ n : ℕ, L0 + 1 ≤ n → u n = t * g2 n - 1 := fun n hn => by
    have h0 : Real.log (n : ℝ) ≠ 0 := (lt_of_lt_of_le hlL (hlogge n hn)).ne'
    rw [hu, hg2]
    field_simp
  have hVg2 : ∑ i ∈ Finset.Ico (L0 + 1) N, |g2 (i + 1) - g2 i| ≤ 1 / Real.log (L0 : ℝ) := by
    have hpt : ∀ i ∈ Finset.Ico (L0 + 1) N, |g2 (i + 1) - g2 i| =
        (fun n : ℕ => -g2 n) (i + 1) - (fun n : ℕ => -g2 n) i := by
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      rw [abs_of_nonpos (by linarith [hg2step i hi'.1])]
      ring
    rw [Finset.sum_congr rfl hpt]
    rcases Nat.lt_or_ge N (L0 + 1) with h | h
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      positivity
    · rw [Finset.sum_Ico_sub (f := fun n : ℕ => -g2 n) h]
      have h1 := hg2pos N h
      have h2 := hg2le (L0 + 1) le_rfl
      linarith
  have hVg1 : ∑ i ∈ Finset.Ico (L0 + 1) N, |g1 (i + 1) - g1 i| ≤
      τ * (1 / Real.log (L0 : ℝ)) := by
    have hpt : ∀ i ∈ Finset.Ico (L0 + 1) N, |g1 (i + 1) - g1 i| ≤
        τ * |g2 (i + 1) - g2 i| := by
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      rw [hg1, hg1]
      refine (Decomp514a.four_density_buchstab_lipschitz hω hz (le_max_right _ _)
        (le_max_right _ _)).trans ?_
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [hueq i hi'.1, hueq (i + 1) (by omega)]
      have e : t * g2 (i + 1) - 1 - (t * g2 i - 1) = t * (g2 (i + 1) - g2 i) := by ring
      rw [e, abs_mul]
      exact mul_le_mul_of_nonneg_right hτ (abs_nonneg _)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hVg2 hτ0
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ n, G n = g2 n / Dr := ⟨_, fun _ => rfl⟩
  have hM0 : (0 : ℝ) ≤ 1 / (Real.log (L0 : ℝ) * Dr) := by positivity
  have hGM : ∀ n ∈ Finset.Icc (L0 + 1) N, |G n| ≤ 1 / (Real.log (L0 : ℝ) * Dr) := by
    intro n hn
    have hn' := (Finset.mem_Icc.mp hn).1
    rw [hG, abs_div, abs_of_pos hDr, abs_of_pos (hg2pos n hn'), ← div_div]
    exact div_le_div_of_nonneg_right (hg2le n hn') hDr.le
  have hVG : ∑ i ∈ Finset.Ico (L0 + 1) N, |G (i + 1) - G i| ≤
      1 / Real.log (L0 : ℝ) / Dr := by
    have hpt : ∀ i ∈ Finset.Ico (L0 + 1) N, |G (i + 1) - G i| = |g2 (i + 1) - g2 i| / Dr := by
      intro i _
      rw [hG, hG, ← sub_div, abs_div, abs_of_pos hDr]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right hVg2 hDr.le
  have hg1le : ∀ n : ℕ, |g1 n| ≤ 1 := fun n => by
    rw [hg1, abs_of_nonneg (hω0 _)]
    exact hω1 _
  have hV1 := variation_mul_le G g1 (a := L0 + 1) (b := N) hM0 hGM (fun n _ => hg1le n)
    hVG hVg1
  have hGg1M : ∀ n ∈ Finset.Icc (L0 + 1) N, |G n * g1 n| ≤ 1 / (Real.log (L0 : ℝ) * Dr) := by
    intro n hn
    rw [abs_mul]
    calc |G n| * |g1 n| ≤ 1 / (Real.log (L0 : ℝ) * Dr) * 1 :=
          mul_le_mul (hGM n hn) (hg1le n) (abs_nonneg _) hM0
      _ = _ := mul_one _
  have hQ := indicator_variation_anti_le_one (fun n : ℕ => 2 * Real.log (n : ℝ) ≤ t)
    (fun i h => by
      have := hlogmono i
      linarith) (L0 + 1) N
  have hS := (indicator_variation_and_le P (fun n : ℕ => 2 * Real.log (n : ℝ) ≤ t)
    (Finset.Ico (L0 + 1) N)).trans (add_le_add hJ hQ)
  have hV2 := variation_mul_le (fun n : ℕ => G n * g1 n)
    (fun n : ℕ => if (P n ∧ 2 * Real.log (n : ℝ) ≤ t) then (1 : ℝ) else 0)
    (a := L0 + 1) (b := N) hM0 hGg1M
    (fun n _ => by
      by_cases h : (P n ∧ 2 * Real.log (n : ℝ) ≤ t) <;> simp [h]) hV1 hS
  have hfM : ∀ n ∈ Finset.Icc (L0 + 1) N,
      |G n * g1 n * (if (P n ∧ 2 * Real.log (n : ℝ) ≤ t) then (1 : ℝ) else 0)| ≤
        1 / (Real.log (L0 : ℝ) * Dr) := by
    intro n hn
    by_cases h : (P n ∧ 2 * Real.log (n : ℝ) ≤ t)
    · rw [if_pos h, mul_one]
      exact hGg1M n hn
    · rw [if_neg h, mul_zero, abs_zero]
      exact hM0
  have hsub : Finset.Ioc L0 N ⊆ Finset.Icc 1 N := fun n hn => by
    have := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hsplit : ∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
        (if P n then ω ((t - Real.log (n : ℝ)) / Real.log (n : ℝ)) / Real.log (n : ℝ) /
          (Dr * (n : ℝ)) else 0) =
      ∑ n ∈ Finset.Ioc L0 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
        ((G n * g1 n * (if (P n ∧ 2 * Real.log (n : ℝ) ≤ t) then (1 : ℝ) else 0)) /
          (n : ℝ)) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_Ioc.mp hn
      have hln : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlL (hlogge n (by omega))
      have hQiff : 2 * Real.log (n : ℝ) ≤ t ↔ 1 ≤ u n := by
        rw [hu, le_div_iff₀ hln]
        constructor <;> intro h <;> linarith
      congr 1
      by_cases hP : P n
      · by_cases hQ : 2 * Real.log (n : ℝ) ≤ t
        · rw [if_pos hP, if_pos ⟨hP, hQ⟩, hG, hg1, hg2, max_eq_left (hQiff.mp hQ), hu]
          field_simp
        · have hu1 : u n < 1 := not_le.mp (fun h => hQ (hQiff.mpr h))
          rw [if_pos hP, if_neg (fun h => hQ h.2), ← hu, hz _ hu1]
          simp
      · rw [if_neg hP, if_neg (fun h => hP h.1)]
        simp
    · intro n hn hn'
      have hn1 := Finset.mem_Icc.mp hn
      have hnL : n ≤ L0 := by
        by_contra h
        exact hn' (Finset.mem_Ioc.mpr ⟨by omega, hn1.2⟩)
      rw [if_neg (hlow n hnL)]
      simp
  rw [hsplit]
  have key := hC0 L0 N ((le_max_left _ _).trans hCL) hLN
    (fun n : ℕ => G n * g1 n * (if (P n ∧ 2 * Real.log (n : ℝ) ≤ t) then (1 : ℝ) else 0))
    (1 / (Real.log (L0 : ℝ) * Dr))
    (1 / Real.log (L0 : ℝ) / Dr + 1 / (Real.log (L0 : ℝ) * Dr) * (τ * (1 / Real.log (L0 : ℝ))) +
      1 / (Real.log (L0 : ℝ) * Dr) * (J + 1)) hM0 hfM hV2
  refine key.trans ?_
  have hr : 0 ≤ τ / Real.log (L0 : ℝ) := div_nonneg hτ0 hlL.le
  have hbound : 1 / (Real.log (L0 : ℝ) * Dr) * (2 + Real.log (N : ℝ)) +
      (1 / Real.log (L0 : ℝ) / Dr +
        1 / (Real.log (L0 : ℝ) * Dr) * (τ * (1 / Real.log (L0 : ℝ))) +
        1 / (Real.log (L0 : ℝ) * Dr) * (J + 1)) ≤
      (3 + J + τ / Real.log (L0 : ℝ)) / (Real.log (L0 : ℝ) * Dr) *
        (2 + Real.log (N : ℝ)) := by
    have e1 : 1 / (Real.log (L0 : ℝ) * Dr) * (2 + Real.log (N : ℝ)) +
        (1 / Real.log (L0 : ℝ) / Dr +
          1 / (Real.log (L0 : ℝ) * Dr) * (τ * (1 / Real.log (L0 : ℝ))) +
          1 / (Real.log (L0 : ℝ) * Dr) * (J + 1)) =
        1 / (Real.log (L0 : ℝ) * Dr) *
          (2 + Real.log (N : ℝ) + 1 + τ / Real.log (L0 : ℝ) + J + 1) := by
      field_simp
      ring
    have e2 : (3 + J + τ / Real.log (L0 : ℝ)) / (Real.log (L0 : ℝ) * Dr) *
        (2 + Real.log (N : ℝ)) =
        1 / (Real.log (L0 : ℝ) * Dr) *
          ((3 + J + τ / Real.log (L0 : ℝ)) * (2 + Real.log (N : ℝ))) := by ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    nlinarith [mul_nonneg hJ0 hlogN, mul_nonneg hr hlogN]
  have hK0 : 0 ≤ max C0 3 := le_trans (by norm_num) (le_max_right _ _)
  have hC0nn : 0 ≤ 1 / (Real.log (L0 : ℝ) * Dr) * (2 + Real.log (N : ℝ)) +
      (1 / Real.log (L0 : ℝ) / Dr +
        1 / (Real.log (L0 : ℝ) * Dr) * (τ * (1 / Real.log (L0 : ℝ))) +
        1 / (Real.log (L0 : ℝ) * Dr) * (J + 1)) := by positivity
  calc C0 * (1 / (Real.log (L0 : ℝ) * Dr) * (2 + Real.log (N : ℝ)) +
        (1 / Real.log (L0 : ℝ) / Dr +
          1 / (Real.log (L0 : ℝ) * Dr) * (τ * (1 / Real.log (L0 : ℝ))) +
          1 / (Real.log (L0 : ℝ) * Dr) * (J + 1))) *
        Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ))
      ≤ max C0 3 * (1 / (Real.log (L0 : ℝ) * Dr) * (2 + Real.log (N : ℝ)) +
        (1 / Real.log (L0 : ℝ) / Dr +
          1 / (Real.log (L0 : ℝ) * Dr) * (τ * (1 / Real.log (L0 : ℝ))) +
          1 / (Real.log (L0 : ℝ) * Dr) * (J + 1))) *
        Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hC0nn) hE0
    _ ≤ max C0 3 * ((3 + J + τ / Real.log (L0 : ℝ)) / (Real.log (L0 : ℝ) * Dr) *
        (2 + Real.log (N : ℝ))) * Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hK0) hE0
    _ = _ := by ring

/-- The fibre of `four_fibre_level` summed over the other three outer variables, with the
stretched exponential error: the analogue of `four_transfer_iterated_level`. -/
private theorem four_transfer_iterated_level_exp (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L0 N : ℕ, C ≤ (L0 : ℝ) → L0 ≤ N → ∀ ω : ℝ → ℝ,
      LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω →
      LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω →
      ∀ (cond : ℕ → ℕ → ℕ → ℕ → Prop) [∀ o1 o2 o3 n, Decidable (cond o1 o2 o3 n)]
        (J μ : ℝ), 1 ≤ μ → μ ≤ (N : ℝ) →
      (∀ o1 o2 o3 n, cond o1 o2 o3 n → L0 < n) →
      (∀ o1 o2 o3, ∑ i ∈ Finset.Ico (L0 + 1) N,
        |(if cond o1 o2 o3 (i + 1) then (1 : ℝ) else 0) -
          (if cond o1 o2 o3 i then (1 : ℝ) else 0)| ≤ J) →
      ∑ o1 ∈ Finset.Icc 1 N, ∑ o2 ∈ Finset.Icc 1 N, ∑ o3 ∈ Finset.Icc 1 N,
        |∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
          (if cond o1 o2 o3 n then
            ω ((Real.log (μ / ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ))) - Real.log (n : ℝ)) /
                Real.log (n : ℝ)) / Real.log (n : ℝ) /
              ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ) * (n : ℝ)) else 0)| ≤
        C * ((3 + J + 4 * Real.log (N : ℝ) / Real.log (L0 : ℝ)) / Real.log (L0 : ℝ)) *
          (2 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 3 *
          Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := four_fibre_level_exp N₀ hN₀
  refine ⟨max C 3, le_trans hC0 (le_max_left _ _), ?_⟩
  intro L0 N hCL hLN ω hω hz cond _ J μ hμ1 hμN h1 hJ
  have hL3 : (3 : ℝ) ≤ (L0 : ℝ) := (le_max_right _ _).trans hCL
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlL : 0 < Real.log (L0 : ℝ) := Real.log_pos (by linarith)
  have hJ0 : 0 ≤ J := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hJ 1 1 1)
  have hE0 : 0 ≤ Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
  have hR0 : 0 ≤ (3 + J + 4 * Real.log (N : ℝ) / Real.log (L0 : ℝ)) / Real.log (L0 : ℝ) :=
    div_nonneg (by
      have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hlogN) hlL.le
      linarith) hlL.le
  have hW0 : 0 ≤ 2 + Real.log (N : ℝ) := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C *
      ((3 + J + 4 * Real.log (N : ℝ) / Real.log (L0 : ℝ)) / Real.log (L0 : ℝ)) *
      (2 + Real.log (N : ℝ)) * Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC0 hR0) hW0) hE0
  have hlogμ0 : 0 ≤ Real.log μ := Real.log_nonneg hμ1
  have hlogμN : Real.log μ ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hμN
  have hfib : ∀ o1 ∈ Finset.Icc 1 N, ∀ o2 ∈ Finset.Icc 1 N, ∀ o3 ∈ Finset.Icc 1 N,
      |∑ n ∈ Finset.Icc 1 N, (primeWeight n - 1 / Real.log (n : ℝ)) *
          (if cond o1 o2 o3 n then
            ω ((Real.log (μ / ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ))) - Real.log (n : ℝ)) /
                Real.log (n : ℝ)) / Real.log (n : ℝ) /
              ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ) * (n : ℝ)) else 0)| ≤
        K * (1 / ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ))) := by
    intro o1 ho1 o2 ho2 o3 ho3
    have hb : ∀ o ∈ Finset.Icc 1 N, (1 : ℝ) ≤ (o : ℝ) ∧ Real.log (o : ℝ) ≤ Real.log (N : ℝ) ∧
        0 ≤ Real.log (o : ℝ) := fun o ho => by
      have ho' := Finset.mem_Icc.mp ho
      have h1o : (1 : ℝ) ≤ (o : ℝ) := by exact_mod_cast ho'.1
      exact ⟨h1o, Real.log_le_log (by linarith) (by exact_mod_cast ho'.2), Real.log_nonneg h1o⟩
    obtain ⟨p1, q1, r1⟩ := hb o1 ho1
    obtain ⟨p2, q2, r2⟩ := hb o2 ho2
    obtain ⟨p3, q3, r3⟩ := hb o3 ho3
    have hDr : 0 < (o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ) := by positivity
    have ht : |Real.log (μ / ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ)))| ≤ 4 * Real.log (N : ℝ) := by
      rw [Real.log_div (by linarith) hDr.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), abs_le]
      constructor <;> linarith
    have key := hC L0 N ((le_max_left _ _).trans hCL) hLN ω hω hz
      (fun n => cond o1 o2 o3 n) J (Real.log (μ / ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ))))
      (4 * Real.log (N : ℝ)) ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ)) hDr ht
      (fun n hn hc => by
        have := h1 _ _ _ _ hc
        omega) (hJ o1 o2 o3)
    refine key.trans (le_of_eq ?_)
    rw [hK]
    field_simp
  have hT0 : 0 ≤ (1 + Real.log (N : ℝ)) ^ 3 := by positivity
  calc _ ≤ ∑ o1 ∈ Finset.Icc 1 N, ∑ o2 ∈ Finset.Icc 1 N, ∑ o3 ∈ Finset.Icc 1 N,
          K * (1 / ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ))) :=
        Finset.sum_le_sum fun o1 ho1 => Finset.sum_le_sum fun o2 ho2 =>
          Finset.sum_le_sum fun o3 ho3 => hfib o1 ho1 o2 ho2 o3 ho3
    _ = K * ∑ o1 ∈ Finset.Icc 1 N, ∑ o2 ∈ Finset.Icc 1 N, ∑ o3 ∈ Finset.Icc 1 N,
          1 / ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ)) := by
        simp only [Finset.mul_sum]
    _ ≤ K * (1 + Real.log (N : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left (four_triple_reciprocal N) hK0
    _ = C * (((3 + J + 4 * Real.log (N : ℝ) / Real.log (L0 : ℝ)) / Real.log (L0 : ℝ)) *
          (2 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 3 *
          Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ))) := by
        rw [hK]
        ring
    _ ≤ max C 3 * (((3 + J + 4 * Real.log (N : ℝ) / Real.log (L0 : ℝ)) / Real.log (L0 : ℝ)) *
          (2 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 3 *
          Real.exp (-N₀ * Real.log (L0 : ℝ) ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (mul_nonneg (mul_nonneg hR0 hW0) hT0) hE0)
    _ = _ := by ring

/-- `(27 L)^(1/3) = 3 L^(1/3)`, the cube root form used to convert `log x ≤ 27 log L0`. -/
private theorem rpow_three_cube {L : ℝ} (hL : 0 ≤ L) :
    ((3 : ℝ) ^ (3 : ℕ) * L) ^ (1 / 3 : ℝ) = 3 * L ^ (1 / 3 : ℝ) := by
  have h3 : ((3 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [Real.mul_rpow (by positivity) hL, h3]

/-- If `λ ≤ 27 L` then `exp (-(N+5) λ^(1/3))` is at most `exp (-(3(N+5)) L^(1/3))`: the
trade of a power of the scale for the cube root exponent. -/
private theorem exp_cbrt_absorb {lam L N₀ : ℝ} (hl : 0 ≤ lam) (hL : 0 ≤ L) (h : lam ≤ 27 * L)
    (hN : 0 ≤ N₀) :
    Real.exp (-(3 * (N₀ + 5)) * L ^ (1 / 3 : ℝ)) ≤
      Real.exp (-(N₀ + 5) * lam ^ (1 / 3 : ℝ)) := by
  refine Real.exp_le_exp.mpr ?_
  have h1 : lam ^ (1 / 3 : ℝ) ≤ 3 * L ^ (1 / 3 : ℝ) := by
    have h2 : lam ^ (1 / 3 : ℝ) ≤ (27 * L) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hl h (by norm_num)
    have h3 : (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h3, rpow_three_cube hL] at h2
    exact h2
  have h4 : ((N₀ + 5) : ℝ) * lam ^ (1 / 3 : ℝ) ≤ 3 * (N₀ + 5) * L ^ (1 / 3 : ℝ) := by
    have h5 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ N₀ + 5)
    linarith
  linarith

/-- `exp (-log x / 20)` is at most `exp (-(N+5) (log x)^(1/3))` beyond a threshold: the power
saving `Y^(-1/10)` of `four_cofactor_block` dominates the cube root exponent. -/
private theorem exp_linear_absorb (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, C ≤ x →
      Real.exp (-(Real.log x) / 20) ≤
        Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ)) := by
  refine ⟨Real.exp (max 2 (((20 * (N₀ + 5)) ^ (3 / 2 : ℝ)) + 1)), by positivity, fun x hx => ?_⟩
  have hX0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL2 : 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx
    rw [Real.log_exp] at h
    have h2 : (2 : ℝ) ≤ max 2 (((20 * (N₀ + 5)) ^ (3 / 2 : ℝ)) + 1) := le_max_left _ _
    linarith
  have hL0 : 0 < Real.log x := by linarith
  have hLk : (20 * (N₀ + 5)) ^ (3 / 2 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx
    rw [Real.log_exp] at h
    have h2 : ((20 * (N₀ + 5)) ^ (3 / 2 : ℝ)) + 1 ≤
        max 2 (((20 * (N₀ + 5)) ^ (3 / 2 : ℝ)) + 1) := le_max_right _ _
    linarith
  have hbase : (0 : ℝ) ≤ 20 * (N₀ + 5) := by linarith
  have hpow : 20 * (N₀ + 5) ≤ Real.log x ^ (2 / 3 : ℝ) := by
    have h1 : ((20 * (N₀ + 5)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
        (Real.log x) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hLk (by norm_num)
    have h2 : ((20 * (N₀ + 5)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = 20 * (N₀ + 5) := by
      rw [← Real.rpow_mul hbase]
      norm_num
    rwa [h2] at h1
  have h3 : Real.log x ^ (2 / 3 : ℝ) * Real.log x ^ (1 / 3 : ℝ) = Real.log x := by
    rw [← Real.rpow_add hL0]
    norm_num
  refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hL0.le (1 / 3 : ℝ))
  rw [h3] at hmul
  linarith

set_option maxHeartbeats 2000000 in
/-- The scales of the partial summation in one outer prime, at the stretched exponential
strength: the analogue of `four_transfer_scales`, with `log x ^ (-A)` replaced by
`exp (-N (log x)^(1/3))`. The geometric facts are those of `four_transfer_scales`; the two
absorption inequalities trade the fixed log powers of `N` and the weaker exponent at `L0` for the
exponent at `x`, `exp (-(3(N+5)) (log L0)^(1/3)) ≤ exp (-(N+5) (log x)^(1/3))` by
`log L0 ≥ log x / 20` and `exp_cbrt_absorb`. -/
private theorem four_transfer_scales_exp {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    (N₀ : ℝ) (hN₀ : 0 < N₀) (K : ℝ) (hK0 : 0 ≤ K) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      1 ≤ x ∧ K ≤ ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ∧
      ⌊x ^ (11 / 200 : ℝ) / 2⌋₊ ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ ∧
      10 ≤ Real.log (scaleZ ε x) ∧
      (∀ n : ℕ, Real.log (scaleZ ε x) / 10 ≤ Real.log (n : ℝ) →
        ⌊x ^ (11 / 200 : ℝ) / 2⌋₊ < n) ∧
      8 * (K * ((2 + 603 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) /
              (Real.log (scaleZ ε x) / 10)) / (Real.log (scaleZ ε x) / 10)) *
          (2 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) *
          (1 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) ^ 3 *
          Real.exp (-(3 * (N₀ + 5)) *
            Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ))) ≤
        C * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) ∧
      8 * (K * ((3 + 603 + 4 * Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) /
              Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ)) /
            Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ)) *
          (2 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) *
          (1 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) ^ 3 *
          Real.exp (-(3 * (N₀ + 5)) *
            Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ))) ≤
        C * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
  obtain ⟨CL, hCL, hLX⟩ := log_pow_mul_exp_le N₀ 4
  set Cbig : ℝ := max (max (max (max ((4 : ℝ) ^ 200) (K ^ 20)) (max (Real.exp 20) CL))
      (Real.exp (((20 * (N₀ + 5)) ^ (3 / 2 : ℝ)) + 2))) (5488 * K + 1) with hCbig
  have hC4 : (4 : ℝ) ^ 200 ≤ Cbig := by
    rw [hCbig]
    exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))
  have hCK20 : K ^ 20 ≤ Cbig := by
    rw [hCbig]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))
  have hCxe : Real.exp 20 ≤ Cbig := by
    rw [hCbig]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))
  have hCCL : CL ≤ Cbig := by
    rw [hCbig]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))
  have hCf : 5488 * K + 1 ≤ Cbig := by
    rw [hCbig]
    exact le_max_right _ _
  refine ⟨Cbig, fun x hx => ?_⟩
  have h4 : (4 : ℝ) ^ 200 ≤ x := hC4.trans hx
  have hK20 : K ^ 20 ≤ x := hCK20.trans hx
  have hxe : Real.exp 20 ≤ x := hCxe.trans hx
  have hCLx : CL ≤ x := hCCL.trans hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (one_le_pow₀ (by norm_num)) h4
  have hxpos : 0 < x := by linarith
  have hl20 : 20 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hlpos : 0 < Real.log x := by linarith
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hlY : Real.log (x ^ (11 / 20 + ε)) = (11 / 20 + ε) * Real.log x := Real.log_rpow hxpos _
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlZ : Real.log (scaleZ ε x) = Real.log 4 + (11 / 20 + ε) * Real.log x := by
    unfold scaleZ shortY
    rw [Real.log_mul (by norm_num) hYpos.ne', hlY]
  have hprod : (11 / 20 + ε) * Real.log x = 11 / 20 * Real.log x + ε * Real.log x := by ring
  have hεl : 0 ≤ ε * Real.log x := mul_nonneg hε.le hlpos.le
  have hεl2 : ε * Real.log x ≤ 1 / 20 * Real.log x :=
    mul_le_mul_of_nonneg_right (by norm_num at hε8 ⊢; linarith) hlpos.le
  have hlZ10 : 10 ≤ Real.log (scaleZ ε x) := by
    rw [hlZ]
    linarith
  have hlZpos : 0 < Real.log (scaleZ ε x) := by linarith
  have hx200 : (4 : ℝ) ≤ x ^ (1 / 200 : ℝ) := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (200 : ℕ)) ^ (1 / 200 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ x ^ (1 / 200 : ℝ) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
  have hx20 : (1 : ℝ) ≤ x ^ (1 / 20 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hPsplit : x ^ (11 / 200 : ℝ) = x ^ (1 / 20 : ℝ) * x ^ (1 / 200 : ℝ) := by
    rw [← Real.rpow_add hxpos]
    norm_num
  have hP4 : 4 * x ^ (1 / 20 : ℝ) ≤ x ^ (11 / 200 : ℝ) := by
    rw [hPsplit]
    nlinarith
  have hPpos : 0 < x ^ (11 / 200 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hL0le : ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ≤ x ^ (11 / 200 : ℝ) / 2 :=
    Nat.floor_le (by positivity)
  have hL0gt : x ^ (11 / 200 : ℝ) / 2 < ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hL0big : x ^ (1 / 20 : ℝ) ≤ ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) := by linarith
  have hKx : K ≤ x ^ (1 / 20 : ℝ) := by
    by_contra h
    have h' := not_le.mp h
    have h1 : (x ^ (1 / 20 : ℝ)) ^ (20 : ℕ) < K ^ 20 :=
      pow_lt_pow_left₀ h' (by positivity) (by norm_num)
    have e : (x ^ (1 / 20 : ℝ)) ^ (20 : ℕ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      norm_num
    linarith
  clear h4 hK20 hx hxe
  have hPY : x ^ (11 / 200 : ℝ) ≤ x ^ (11 / 20 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hL0N : ⌊x ^ (11 / 200 : ℝ) / 2⌋₊ ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ :=
    Nat.floor_mono (by linarith)
  have hNle : ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
    Nat.floor_le (by positivity)
  have hN1 : (1 : ℝ) ≤ ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) :=
    (hx20.trans hL0big).trans (by exact_mod_cast hL0N)
  have hlogN0 : 0 ≤ Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) := Real.log_nonneg hN1
  have hlogNZ : Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) ≤ Real.log (scaleZ ε x) := by
    refine Real.log_le_log (by linarith) ?_
    unfold scaleZ shortY
    linarith
  have hlogNx : Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) ≤
      Real.log 2 + (11 / 20 + ε) * Real.log x := by
    have h1 := Real.log_le_log (by linarith) hNle
    rwa [Real.log_mul (by norm_num) hYpos.ne', hlY] at h1
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hW : 2 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) ≤ Real.log x := by linarith
  have hT : 1 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) ≤ Real.log x := by linarith
  refine ⟨hx1, hKx.trans hL0big, hL0N, hlZ10, ?_, ?_, ?_⟩
  · intro n hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp only [Nat.cast_zero, Real.log_zero] at hn
      linarith
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hPn : x ^ (11 / 200 : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos, ← Real.exp_log hnpos]
      refine Real.exp_le_exp.mpr ?_
      rw [hlZ] at hn
      linarith
    have : ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  · have hlam : (1 : ℝ) ≤ Real.log (scaleZ ε x) / 10 := by linarith
    have hlam0 : (0 : ℝ) < Real.log (scaleZ ε x) / 10 := by linarith
    have hr : Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) / (Real.log (scaleZ ε x) / 10) ≤ 10 := by
      rw [div_le_iff₀ hlam0]
      linarith
    have hr0 : 0 ≤ Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) / (Real.log (scaleZ ε x) / 10) :=
      div_nonneg hlogN0 hlam0.le
    have hR : (2 + 603 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) /
        (Real.log (scaleZ ε x) / 10)) / (Real.log (scaleZ ε x) / 10) ≤ 615 := by
      rw [div_le_iff₀ hlam0]
      linarith
    have hR0 : 0 ≤ (2 + 603 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) /
        (Real.log (scaleZ ε x) / 10)) / (Real.log (scaleZ ε x) / 10) :=
      div_nonneg (by linarith) hlam0.le
    -- the trade of the exponent at `L0` for the exponent at `x`
    have hlogL0 : 1 / 20 * Real.log x ≤
        Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) := by
      have hg : Real.log (x ^ (1 / 20 : ℝ)) = 1 / 20 * Real.log x := Real.log_rpow hxpos _
      rw [← hg]
      exact Real.log_le_log (by linarith) hL0big
    have hLpos : 0 < Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) := by linarith
    have hSb : Real.exp (-(3 * (N₀ + 5)) *
          Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ≤
        Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ)) :=
      exp_cbrt_absorb hlpos.le hLpos.le (by linarith) hN₀.le
    have hE0 : 0 ≤ Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
    have hEM0 : 0 ≤ Real.exp (-(3 * (N₀ + 5)) *
        Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
    have hW0 : 0 ≤ 2 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) := by linarith
    have hT0 : 0 ≤ 1 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) := by linarith
    have hpow4 : Real.log x ^ (4 : ℕ) * Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ)) ≤
        Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
      have h := hLX x hCLx
      refine le_trans ?_ h
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.exp_le_exp.mpr ?_
      have hL3 : (0 : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hlpos.le _
      nlinarith
    have fin : ∀ R : ℝ, 0 ≤ R → R ≤ 615 →
        8 * (K * R * (2 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) *
          (1 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) ^ 3 *
          Real.exp (-(3 * (N₀ + 5)) *
            Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ))) ≤
          4920 * K * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
      intro R _ hR615
      have m1 := mul_le_mul_of_nonneg_left hR615 hK0
      have m2 := mul_le_mul m1 hW hW0 (mul_nonneg hK0 (by norm_num))
      have m3 := mul_le_mul m2 (pow_le_pow_left₀ hT0 hT 3) (pow_nonneg hT0 3)
        (mul_nonneg (mul_nonneg hK0 (by norm_num)) hlpos.le)
      have m4 := mul_le_mul m3 hSb hEM0
        (mul_nonneg (mul_nonneg (mul_nonneg hK0 (by norm_num)) hlpos.le) (pow_nonneg hlpos.le 3))
      have hgroup : K * 615 * Real.log x * Real.log x ^ 3 *
            Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ)) =
          K * 615 * (Real.log x ^ (4 : ℕ) * Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ))) := by
        ring
      have step : 8 * (K * R * (2 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) *
          (1 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) ^ 3 *
          Real.exp (-(3 * (N₀ + 5)) *
            Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ))) ≤
          8 * (K * 615 * (Real.log x ^ (4 : ℕ) *
            Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ)))) := by
        rw [← hgroup]
        exact mul_le_mul_of_nonneg_left m4 (by norm_num)
      refine step.trans ?_
      have m5 := mul_le_mul_of_nonneg_left hpow4 (by positivity : (0 : ℝ) ≤ K * 615)
      calc 8 * (K * 615 * (Real.log x ^ (4 : ℕ) *
            Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ))))
          ≤ 8 * (K * 615 * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ))) := by
            linarith [m5]
        _ = 4920 * K * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by ring
    have hCK : 4920 * K ≤ Cbig := by
      have := hCf
      nlinarith [hK0]
    exact (fin _ hR0 hR).trans (mul_le_mul_of_nonneg_right hCK hE0)
  · have hg20 : Real.log (x ^ (1 / 20 : ℝ)) = 1 / 20 * Real.log x := Real.log_rpow hxpos _
    have hlogL0 : 1 / 20 * Real.log x ≤
        Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) := by
      rw [← hg20]
      exact Real.log_le_log (by linarith) hL0big
    have hlam0 : (0 : ℝ) < Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) := by linarith
    have hr2 : 4 * Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) /
        Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ≤ 80 := by
      rw [div_le_iff₀ hlam0]
      linarith
    have hr20 : 0 ≤ 4 * Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) /
        Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) := div_nonneg (by linarith) hlam0.le
    have hR2 : (3 + 603 + 4 * Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) /
        Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ)) /
        Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ≤ 686 := by
      rw [div_le_iff₀ hlam0]
      linarith
    have hR20 : 0 ≤ (3 + 603 + 4 * Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) /
        Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ)) /
        Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) := div_nonneg (by linarith) hlam0.le
    have hLpos : 0 < Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) := hlam0
    have hSb : Real.exp (-(3 * (N₀ + 5)) *
          Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ≤
        Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ)) :=
      exp_cbrt_absorb hlpos.le hLpos.le (by linarith) hN₀.le
    have hE0 : 0 ≤ Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
    have hEM0 : 0 ≤ Real.exp (-(3 * (N₀ + 5)) *
        Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
    have hW0 : 0 ≤ 2 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) := by linarith
    have hT0 : 0 ≤ 1 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) := by linarith
    have hpow4 : Real.log x ^ (4 : ℕ) * Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ)) ≤
        Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
      have h := hLX x hCLx
      refine le_trans ?_ h
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.exp_le_exp.mpr ?_
      have hL3 : (0 : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hlpos.le _
      nlinarith
    have fin : ∀ R : ℝ, 0 ≤ R → R ≤ 686 →
        8 * (K * R * (2 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) *
          (1 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) ^ 3 *
          Real.exp (-(3 * (N₀ + 5)) *
            Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ))) ≤
          5488 * K * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
      intro R _ hR686
      have m1 := mul_le_mul_of_nonneg_left hR686 hK0
      have m2 := mul_le_mul m1 hW hW0 (mul_nonneg hK0 (by norm_num))
      have m3 := mul_le_mul m2 (pow_le_pow_left₀ hT0 hT 3) (pow_nonneg hT0 3)
        (mul_nonneg (mul_nonneg hK0 (by norm_num)) hlpos.le)
      have m4 := mul_le_mul m3 hSb hEM0
        (mul_nonneg (mul_nonneg (mul_nonneg hK0 (by norm_num)) hlpos.le) (pow_nonneg hlpos.le 3))
      have hgroup : K * 686 * Real.log x * Real.log x ^ 3 *
            Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ)) =
          K * 686 * (Real.log x ^ (4 : ℕ) * Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ))) := by
        ring
      have step : 8 * (K * R * (2 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) *
          (1 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) ^ 3 *
          Real.exp (-(3 * (N₀ + 5)) *
            Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ))) ≤
          8 * (K * 686 * (Real.log x ^ (4 : ℕ) *
            Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ)))) := by
        rw [← hgroup]
        exact mul_le_mul_of_nonneg_left m4 (by norm_num)
      refine step.trans ?_
      have m5 := mul_le_mul_of_nonneg_left hpow4 (by positivity : (0 : ℝ) ≤ K * 686)
      calc 8 * (K * 686 * (Real.log x ^ (4 : ℕ) *
            Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ))))
          ≤ 8 * (K * 686 * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ))) := by
            linarith [m5]
        _ = 5488 * K * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by ring
    have hCge : 5488 * K ≤ Cbig := by
      have := hCf
      linarith
    calc 8 * (K * ((3 + 603 + 4 * Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) /
            Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ)) /
          Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ)) *
        (2 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) *
        (1 + Real.log ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ)) ^ 3 *
        Real.exp (-(3 * (N₀ + 5)) *
          Real.log ((⌊x ^ (11 / 200 : ℝ) / 2⌋₊ : ℕ) : ℝ) ^ (1 / 3 : ℝ)))
        ≤ 5488 * K * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := fin _ hR20 hR2
      _ ≤ Cbig * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hCge hE0

/-- Partial summation in the outer prime `p1` of the E4 sum at one point `m` of `J` with the
stretched exponential error: the analogue of `four_transfer_p1`, obtained from
`four_transfer_iterated_exp` and `four_transfer_scales_exp` by the same telescoping. -/
private theorem four_transfer_p1_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    (N₀ : ℝ) → 0 < N₀ → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m : ℕ, ⌊x ^ (11 / 20 + ε)⌋₊ < m →
      m ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ →
      ∀ a2 a3 a4 : ℕ → ℝ, (∀ n, |a2 n| ≤ 2) → (∀ n, |a3 n| ≤ 2) → (∀ n, |a4 n| ≤ 2) →
      |∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          (primeWeight i.1 - 1 / Real.log (i.1 : ℝ)) * a2 i.2.1 * a3 i.2.2.1 * a4 i.2.2.2 *
          (ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
              (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
            Real.log (i.2.2.2 : ℝ) /
              ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ)))| ≤ C * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
  intro N₀ hN₀
  obtain ⟨K, hK0, happ⟩ := four_transfer_iterated_exp (3 * (N₀ + 5)) (by positivity)
  obtain ⟨C, hC⟩ := four_transfer_scales_exp hε hε8 N₀ hN₀ K hK0
  refine ⟨C, fun x hx m hm1 hm2 a2 a3 a4 hb1 hb2 hb3 => ?_⟩
  obtain ⟨hx1, s1, s2, s3, s4, sfin, -⟩ := hC x hx
  have hlZ0 : 0 < Real.log (scaleZ ε x) := by linarith
  have hZ1 : 1 < scaleZ ε x := (scaleZ_rpow_ge hε hε8 hx1).2
  have hmono : Monotone (expo ε x) := four_expo_monotone hZ1
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hm1
  have key := happ ⌊x ^ (11 / 200 : ℝ) / 2⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊ s1 s2 ω hω hz
    (fun o1 o2 q n : ℕ => o1 < n ∧ o2 < o1 ∧ q < o2 ∧
        lowerFourRegion ε (expo ε x n) (expo ε x o1) (expo ε x o2) (expo ε x q))
    603 (Real.log (scaleZ ε x) / 10) (m : ℝ) (by linarith)
    (fun o1 o2 q n hc => by
      obtain ⟨hd, hdc, hcb, hba, -, -⟩ := Decomp514a.four_density_region_box hε hε8 hc.2.2.2
      have hq' : 1 / 10 ≤ Real.log (q : ℝ) / Real.log (scaleZ ε x) := hd
      have hn' : 1 / 10 ≤ Real.log (n : ℝ) / Real.log (scaleZ ε x) := by
        have h1 : expo ε x n = Real.log (n : ℝ) / Real.log (scaleZ ε x) := rfl
        rw [← h1]
        linarith
      have hq2 := (le_div_iff₀ hlZ0).mp hq'
      have hn2 := (le_div_iff₀ hlZ0).mp hn'
      exact ⟨s4 n (by linarith), by linarith⟩)
    (fun o1 o2 q => by
      have r := four_region_jumps ε (expo ε x) hmono 0 1 (expo ε x o1) 0 (expo ε x o2) 0 (expo ε x q) 0
        (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      simp only [zero_add, one_mul, zero_mul, add_zero] at r
      have j1 := indicator_variation_mono_le_one (fun n : ℕ => o1 < n)
        (fun i h => by omega) (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      have j2 := indicator_variation_mono_le_one (fun _ : ℕ => o2 < o1)
        (fun _ h => h) (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      have j3 := indicator_variation_mono_le_one (fun _ : ℕ => q < o2)
        (fun _ h => h) (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      have k3 := (indicator_variation_and_le (fun n : ℕ => q < o2)
        (fun n : ℕ => lowerFourRegion ε (expo ε x n) (expo ε x o1) (expo ε x o2) (expo ε x q)) _).trans (add_le_add j3 r)
      have k2 := (indicator_variation_and_le (fun n : ℕ => o2 < o1)
        (fun n : ℕ => q < o2 ∧ lowerFourRegion ε (expo ε x n) (expo ε x o1) (expo ε x o2) (expo ε x q)) _).trans (add_le_add j2 k3)
      have k1 := (indicator_variation_and_le (fun n : ℕ => o1 < n)
        (fun n : ℕ => o2 < o1 ∧ q < o2 ∧ lowerFourRegion ε (expo ε x n) (expo ε x o1) (expo ε x o2) (expo ε x q)) _).trans (add_le_add j1 k2)
      exact k1.trans (by norm_num))
  have hre : ∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          (primeWeight i.1 - 1 / Real.log (i.1 : ℝ)) * a2 i.2.1 * a3 i.2.2.1 * a4 i.2.2.2 *
          (ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
              (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
            Real.log (i.2.2.2 : ℝ) /
              ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ))) =
      ∑ o1 ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊, ∑ o2 ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊, ∑ q ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊, a2 o1 * a3 o2 * a4 q *
          ((primeWeight n - 1 / Real.log (n : ℝ)) *
            (if o1 < n ∧ o2 < o1 ∧ q < o2 ∧
        lowerFourRegion ε (expo ε x n) (expo ε x o1) (expo ε x o2) (expo ε x q) then
              ω ((Real.log ((m : ℝ) / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) - Real.log (n : ℝ)) /
              Real.log (q : ℝ)) / Real.log (q : ℝ) /
            ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ) * (n : ℝ)) else 0)) := by
    rw [four_sum_filter_iter, four_rot_first]
    refine Finset.sum_congr rfl fun o1 ho1 => Finset.sum_congr rfl fun o2 ho2 =>
      Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun n hn => ?_
    have ho1' : (0 : ℝ) < (o1 : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ho1).1
    have ho2' : (0 : ℝ) < (o2 : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ho2).1
    have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hΦ : ω (Real.log ((m : ℝ) / ((n : ℝ) * (o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) / Real.log (q : ℝ)) /
            Real.log (q : ℝ) / ((n : ℝ) * (o1 : ℝ) * (o2 : ℝ) * (q : ℝ)) =
        ω ((Real.log ((m : ℝ) / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) - Real.log (n : ℝ)) /
              Real.log (q : ℝ)) / Real.log (q : ℝ) /
            ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ) * (n : ℝ)) := by
      have e : (n : ℝ) * (o1 : ℝ) * (o2 : ℝ) * (q : ℝ) = (o1 : ℝ) * (o2 : ℝ) * (q : ℝ) * (n : ℝ) := by ring
      rw [e, four_phi_split hm0 (by positivity) hn']
    dsimp only
    split_ifs with g1
    · rw [hΦ]
      ring
    · ring
  rw [hre]
  refine (four_iterated_abs_le _ a2 a3 a4 hb1 hb2 hb3 _).trans ?_
  exact (mul_le_mul_of_nonneg_left key (by norm_num)).trans sfin


/-- P0069 page 51, display 5.17, "a straightforward consequence of the prime number theorem",
partial summation in the outer prime `p2` of the E4 sum at one point `m` of J, the other
three outer variables held fixed with arbitrary weights bounded by 2: the statement of
`leaf_four_transfer_p2`. Replacing the prime indicator of `p2` by the density
`1 / log n` changes the sum by a stretched exponential error. Proved from `four_transfer_iterated`, the prime
number theorem with partial summation, and `four_region_jumps` of `FourDensityMain517b.lean`. -/
private theorem four_transfer_p2_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    (N₀ : ℝ) → 0 < N₀ → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m : ℕ, ⌊x ^ (11 / 20 + ε)⌋₊ < m →
      m ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ →
      ∀ a1 a3 a4 : ℕ → ℝ, (∀ n, |a1 n| ≤ 2) → (∀ n, |a3 n| ≤ 2) → (∀ n, |a4 n| ≤ 2) →
      |∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          a1 i.1 * (primeWeight i.2.1 - 1 / Real.log (i.2.1 : ℝ)) * a3 i.2.2.1 * a4 i.2.2.2 *
          (ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
              (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
            Real.log (i.2.2.2 : ℝ) /
              ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ)))| ≤ C * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
  intro N₀ hN₀
  obtain ⟨K, hK0, happ⟩ := four_transfer_iterated_exp (3 * (N₀ + 5)) (by positivity)
  obtain ⟨C, hC⟩ := four_transfer_scales_exp hε hε8 N₀ hN₀ K hK0
  refine ⟨C, fun x hx m hm1 hm2 a1 a3 a4 hb1 hb2 hb3 => ?_⟩
  obtain ⟨hx1, s1, s2, s3, s4, sfin, -⟩ := hC x hx
  have hlZ0 : 0 < Real.log (scaleZ ε x) := by linarith
  have hZ1 : 1 < scaleZ ε x := (scaleZ_rpow_ge hε hε8 hx1).2
  have hmono : Monotone (expo ε x) := four_expo_monotone hZ1
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hm1
  have key := happ ⌊x ^ (11 / 200 : ℝ) / 2⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊ s1 s2 ω hω hz
    (fun o1 o2 q n : ℕ => n < o1 ∧ o2 < n ∧ q < o2 ∧
        lowerFourRegion ε (expo ε x o1) (expo ε x n) (expo ε x o2) (expo ε x q))
    603 (Real.log (scaleZ ε x) / 10) (m : ℝ) (by linarith)
    (fun o1 o2 q n hc => by
      obtain ⟨hd, hdc, hcb, hba, -, -⟩ := Decomp514a.four_density_region_box hε hε8 hc.2.2.2
      have hq' : 1 / 10 ≤ Real.log (q : ℝ) / Real.log (scaleZ ε x) := hd
      have hn' : 1 / 10 ≤ Real.log (n : ℝ) / Real.log (scaleZ ε x) := by
        have h1 : expo ε x n = Real.log (n : ℝ) / Real.log (scaleZ ε x) := rfl
        rw [← h1]
        linarith
      have hq2 := (le_div_iff₀ hlZ0).mp hq'
      have hn2 := (le_div_iff₀ hlZ0).mp hn'
      exact ⟨s4 n (by linarith), by linarith⟩)
    (fun o1 o2 q => by
      have r := four_region_jumps ε (expo ε x) hmono (expo ε x o1) 0 0 1 (expo ε x o2) 0 (expo ε x q) 0
        (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      simp only [zero_add, one_mul, zero_mul, add_zero] at r
      have j1 := indicator_variation_anti_le_one (fun n : ℕ => n < o1)
        (fun i h => by omega) (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      have j2 := indicator_variation_mono_le_one (fun n : ℕ => o2 < n)
        (fun i h => by omega) (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      have j3 := indicator_variation_mono_le_one (fun _ : ℕ => q < o2)
        (fun _ h => h) (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      have k3 := (indicator_variation_and_le (fun n : ℕ => q < o2)
        (fun n : ℕ => lowerFourRegion ε (expo ε x o1) (expo ε x n) (expo ε x o2) (expo ε x q)) _).trans (add_le_add j3 r)
      have k2 := (indicator_variation_and_le (fun n : ℕ => o2 < n)
        (fun n : ℕ => q < o2 ∧ lowerFourRegion ε (expo ε x o1) (expo ε x n) (expo ε x o2) (expo ε x q)) _).trans (add_le_add j2 k3)
      have k1 := (indicator_variation_and_le (fun n : ℕ => n < o1)
        (fun n : ℕ => o2 < n ∧ q < o2 ∧ lowerFourRegion ε (expo ε x o1) (expo ε x n) (expo ε x o2) (expo ε x q)) _).trans (add_le_add j1 k2)
      exact k1.trans (by norm_num))
  have hre : ∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          a1 i.1 * (primeWeight i.2.1 - 1 / Real.log (i.2.1 : ℝ)) * a3 i.2.2.1 * a4 i.2.2.2 *
          (ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
              (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
            Real.log (i.2.2.2 : ℝ) /
              ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ))) =
      ∑ o1 ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊, ∑ o2 ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊, ∑ q ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊, a1 o1 * a3 o2 * a4 q *
          ((primeWeight n - 1 / Real.log (n : ℝ)) *
            (if n < o1 ∧ o2 < n ∧ q < o2 ∧
        lowerFourRegion ε (expo ε x o1) (expo ε x n) (expo ε x o2) (expo ε x q) then
              ω ((Real.log ((m : ℝ) / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) - Real.log (n : ℝ)) /
              Real.log (q : ℝ)) / Real.log (q : ℝ) /
            ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ) * (n : ℝ)) else 0)) := by
    rw [four_sum_filter_iter, four_rot_second]
    refine Finset.sum_congr rfl fun o1 ho1 => Finset.sum_congr rfl fun o2 ho2 =>
      Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun n hn => ?_
    have ho1' : (0 : ℝ) < (o1 : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ho1).1
    have ho2' : (0 : ℝ) < (o2 : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ho2).1
    have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hΦ : ω (Real.log ((m : ℝ) / ((o1 : ℝ) * (n : ℝ) * (o2 : ℝ) * (q : ℝ))) / Real.log (q : ℝ)) /
            Real.log (q : ℝ) / ((o1 : ℝ) * (n : ℝ) * (o2 : ℝ) * (q : ℝ)) =
        ω ((Real.log ((m : ℝ) / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) - Real.log (n : ℝ)) /
              Real.log (q : ℝ)) / Real.log (q : ℝ) /
            ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ) * (n : ℝ)) := by
      have e : (o1 : ℝ) * (n : ℝ) * (o2 : ℝ) * (q : ℝ) = (o1 : ℝ) * (o2 : ℝ) * (q : ℝ) * (n : ℝ) := by ring
      rw [e, four_phi_split hm0 (by positivity) hn']
    dsimp only
    split_ifs with g1
    · rw [hΦ]
      ring
    · ring
  rw [hre]
  refine (four_iterated_abs_le _ a1 a3 a4 hb1 hb2 hb3 _).trans ?_
  exact (mul_le_mul_of_nonneg_left key (by norm_num)).trans sfin


/-- P0069 page 51, display 5.17, "a straightforward consequence of the prime number theorem",
partial summation in the outer prime `p3` of the E4 sum at one point `m` of J, the other
three outer variables held fixed with arbitrary weights bounded by 2: the statement of
`leaf_four_transfer_p3`. Replacing the prime indicator of `p3` by the density
`1 / log n` changes the sum by a stretched exponential error. Proved from `four_transfer_iterated`, the prime
number theorem with partial summation, and `four_region_jumps` of `FourDensityMain517b.lean`. -/
private theorem four_transfer_p3_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    (N₀ : ℝ) → 0 < N₀ → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m : ℕ, ⌊x ^ (11 / 20 + ε)⌋₊ < m →
      m ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ →
      ∀ a1 a2 a4 : ℕ → ℝ, (∀ n, |a1 n| ≤ 2) → (∀ n, |a2 n| ≤ 2) → (∀ n, |a4 n| ≤ 2) →
      |∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          a1 i.1 * a2 i.2.1 * (primeWeight i.2.2.1 - 1 / Real.log (i.2.2.1 : ℝ)) * a4 i.2.2.2 *
          (ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
              (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
            Real.log (i.2.2.2 : ℝ) /
              ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ)))| ≤ C * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
  intro N₀ hN₀
  obtain ⟨K, hK0, happ⟩ := four_transfer_iterated_exp (3 * (N₀ + 5)) (by positivity)
  obtain ⟨C, hC⟩ := four_transfer_scales_exp hε hε8 N₀ hN₀ K hK0
  refine ⟨C, fun x hx m hm1 hm2 a1 a2 a4 hb1 hb2 hb3 => ?_⟩
  obtain ⟨hx1, s1, s2, s3, s4, sfin, -⟩ := hC x hx
  have hlZ0 : 0 < Real.log (scaleZ ε x) := by linarith
  have hZ1 : 1 < scaleZ ε x := (scaleZ_rpow_ge hε hε8 hx1).2
  have hmono : Monotone (expo ε x) := four_expo_monotone hZ1
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hm1
  have key := happ ⌊x ^ (11 / 200 : ℝ) / 2⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊ s1 s2 ω hω hz
    (fun o1 o2 q n : ℕ => o2 < o1 ∧ n < o2 ∧ q < n ∧
        lowerFourRegion ε (expo ε x o1) (expo ε x o2) (expo ε x n) (expo ε x q))
    603 (Real.log (scaleZ ε x) / 10) (m : ℝ) (by linarith)
    (fun o1 o2 q n hc => by
      obtain ⟨hd, hdc, hcb, hba, -, -⟩ := Decomp514a.four_density_region_box hε hε8 hc.2.2.2
      have hq' : 1 / 10 ≤ Real.log (q : ℝ) / Real.log (scaleZ ε x) := hd
      have hn' : 1 / 10 ≤ Real.log (n : ℝ) / Real.log (scaleZ ε x) := by
        have h1 : expo ε x n = Real.log (n : ℝ) / Real.log (scaleZ ε x) := rfl
        rw [← h1]
        linarith
      have hq2 := (le_div_iff₀ hlZ0).mp hq'
      have hn2 := (le_div_iff₀ hlZ0).mp hn'
      exact ⟨s4 n (by linarith), by linarith⟩)
    (fun o1 o2 q => by
      have r := four_region_jumps ε (expo ε x) hmono (expo ε x o1) 0 (expo ε x o2) 0 0 1 (expo ε x q) 0
        (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      simp only [zero_add, one_mul, zero_mul, add_zero] at r
      have j1 := indicator_variation_mono_le_one (fun _ : ℕ => o2 < o1)
        (fun _ h => h) (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      have j2 := indicator_variation_anti_le_one (fun n : ℕ => n < o2)
        (fun i h => by omega) (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      have j3 := indicator_variation_mono_le_one (fun n : ℕ => q < n)
        (fun i h => by omega) (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      have k3 := (indicator_variation_and_le (fun n : ℕ => q < n)
        (fun n : ℕ => lowerFourRegion ε (expo ε x o1) (expo ε x o2) (expo ε x n) (expo ε x q)) _).trans (add_le_add j3 r)
      have k2 := (indicator_variation_and_le (fun n : ℕ => n < o2)
        (fun n : ℕ => q < n ∧ lowerFourRegion ε (expo ε x o1) (expo ε x o2) (expo ε x n) (expo ε x q)) _).trans (add_le_add j2 k3)
      have k1 := (indicator_variation_and_le (fun n : ℕ => o2 < o1)
        (fun n : ℕ => n < o2 ∧ q < n ∧ lowerFourRegion ε (expo ε x o1) (expo ε x o2) (expo ε x n) (expo ε x q)) _).trans (add_le_add j1 k2)
      exact k1.trans (by norm_num))
  have hre : ∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          a1 i.1 * a2 i.2.1 * (primeWeight i.2.2.1 - 1 / Real.log (i.2.2.1 : ℝ)) * a4 i.2.2.2 *
          (ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
              (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
            Real.log (i.2.2.2 : ℝ) /
              ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ))) =
      ∑ o1 ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊, ∑ o2 ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊, ∑ q ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊, a1 o1 * a2 o2 * a4 q *
          ((primeWeight n - 1 / Real.log (n : ℝ)) *
            (if o2 < o1 ∧ n < o2 ∧ q < n ∧
        lowerFourRegion ε (expo ε x o1) (expo ε x o2) (expo ε x n) (expo ε x q) then
              ω ((Real.log ((m : ℝ) / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) - Real.log (n : ℝ)) /
              Real.log (q : ℝ)) / Real.log (q : ℝ) /
            ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ) * (n : ℝ)) else 0)) := by
    rw [four_sum_filter_iter, four_rot_third]
    refine Finset.sum_congr rfl fun o1 ho1 => Finset.sum_congr rfl fun o2 ho2 =>
      Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun n hn => ?_
    have ho1' : (0 : ℝ) < (o1 : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ho1).1
    have ho2' : (0 : ℝ) < (o2 : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ho2).1
    have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hΦ : ω (Real.log ((m : ℝ) / ((o1 : ℝ) * (o2 : ℝ) * (n : ℝ) * (q : ℝ))) / Real.log (q : ℝ)) /
            Real.log (q : ℝ) / ((o1 : ℝ) * (o2 : ℝ) * (n : ℝ) * (q : ℝ)) =
        ω ((Real.log ((m : ℝ) / ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ))) - Real.log (n : ℝ)) /
              Real.log (q : ℝ)) / Real.log (q : ℝ) /
            ((o1 : ℝ) * (o2 : ℝ) * (q : ℝ) * (n : ℝ)) := by
      have e : (o1 : ℝ) * (o2 : ℝ) * (n : ℝ) * (q : ℝ) = (o1 : ℝ) * (o2 : ℝ) * (q : ℝ) * (n : ℝ) := by ring
      rw [e, four_phi_split hm0 (by positivity) hn']
    dsimp only
    split_ifs with g1
    · rw [hΦ]
      ring
    · ring
  rw [hre]
  refine (four_iterated_abs_le _ a1 a2 a4 hb1 hb2 hb3 _).trans ?_
  exact (mul_le_mul_of_nonneg_left key (by norm_num)).trans sfin

/-- P0069 page 51, display 5.17, "a straightforward consequence of the prime number theorem",
partial summation in the outer prime `p4` of the E4 sum at one point `m` of J, the other
three outer variables held fixed with arbitrary weights bounded by 2: the statement of
`leaf_four_transfer_p4`. The variable `p4` is also the level of the Buchstab density.
Replacing the prime indicator of `p4` by the density `1 / log n` changes the sum by every log
power. Proved from `four_transfer_iterated_level`, the prime number theorem with partial
summation, and `four_region_jumps` of `FourDensityMain517b.lean`. -/
private theorem four_transfer_p4_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    (N₀ : ℝ) → 0 < N₀ → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m : ℕ, ⌊x ^ (11 / 20 + ε)⌋₊ < m →
      m ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ →
      ∀ a1 a2 a3 : ℕ → ℝ, (∀ n, |a1 n| ≤ 2) → (∀ n, |a2 n| ≤ 2) → (∀ n, |a3 n| ≤ 2) →
      |∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          a1 i.1 * a2 i.2.1 * a3 i.2.2.1 * (primeWeight i.2.2.2 - 1 / Real.log (i.2.2.2 : ℝ)) *
          (ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
              (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
            Real.log (i.2.2.2 : ℝ) /
              ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ)))| ≤ C * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
  intro N₀ hN₀
  obtain ⟨K, hK0, happ⟩ := four_transfer_iterated_level_exp (3 * (N₀ + 5)) (by positivity)
  obtain ⟨C, hC⟩ := four_transfer_scales_exp hε hε8 N₀ hN₀ K hK0
  refine ⟨C, fun x hx m hm1 hm2 a1 a2 a3 hb1 hb2 hb3 => ?_⟩
  obtain ⟨hx1, s1, s2, s3, s4, -, sfin⟩ := hC x hx
  have hlZ0 : 0 < Real.log (scaleZ ε x) := by linarith
  have hZ1 : 1 < scaleZ ε x := (scaleZ_rpow_ge hε hε8 hx1).2
  have hmono : Monotone (expo ε x) := four_expo_monotone hZ1
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hm1
  have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hm1
  have key := happ ⌊x ^ (11 / 200 : ℝ) / 2⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊ s1 s2 ω hω hz
    (fun o1 o2 o3 n : ℕ => o2 < o1 ∧ o3 < o2 ∧ n < o3 ∧
        lowerFourRegion ε (expo ε x o1) (expo ε x o2) (expo ε x o3) (expo ε x n))
    603 (m : ℝ) hm1' (by exact_mod_cast hm2)
    (fun o1 o2 o3 n hc => by
      obtain ⟨hd, -⟩ := Decomp514a.four_density_region_box hε hε8 hc.2.2.2
      have hn' : 1 / 10 ≤ Real.log (n : ℝ) / Real.log (scaleZ ε x) := hd
      have hn2 := (le_div_iff₀ hlZ0).mp hn'
      exact s4 n (by linarith))
    (fun o1 o2 o3 => by
      have r := four_region_jumps ε (expo ε x) hmono (expo ε x o1) 0 (expo ε x o2) 0
        (expo ε x o3) 0 0 1 (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      simp only [zero_add, one_mul, zero_mul, add_zero] at r
      have j1 := indicator_variation_mono_le_one (fun _ : ℕ => o2 < o1)
        (fun _ h => h) (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      have j2 := indicator_variation_mono_le_one (fun _ : ℕ => o3 < o2)
        (fun _ h => h) (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      have j3 := indicator_variation_anti_le_one (fun n : ℕ => n < o3)
        (fun i h => by omega) (⌊x ^ (11 / 200 : ℝ) / 2⌋₊ + 1) ⌊2 * x ^ (11 / 20 + ε)⌋₊
      have k3 := (indicator_variation_and_le (fun n : ℕ => n < o3)
        (fun n : ℕ => lowerFourRegion ε (expo ε x o1) (expo ε x o2) (expo ε x o3) (expo ε x n)) _).trans (add_le_add j3 r)
      have k2 := (indicator_variation_and_le (fun _ : ℕ => o3 < o2)
        (fun n : ℕ => n < o3 ∧ lowerFourRegion ε (expo ε x o1) (expo ε x o2) (expo ε x o3) (expo ε x n)) _).trans (add_le_add j2 k3)
      have k1 := (indicator_variation_and_le (fun _ : ℕ => o2 < o1)
        (fun n : ℕ => o3 < o2 ∧ n < o3 ∧ lowerFourRegion ε (expo ε x o1) (expo ε x o2) (expo ε x o3) (expo ε x n)) _).trans (add_le_add j1 k2)
      exact k1.trans (by norm_num))
  have hre : ∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          a1 i.1 * a2 i.2.1 * a3 i.2.2.1 * (primeWeight i.2.2.2 - 1 / Real.log (i.2.2.2 : ℝ)) *
          (ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
              (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
            Real.log (i.2.2.2 : ℝ) /
              ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ))) =
      ∑ o1 ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊, ∑ o2 ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊, ∑ o3 ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊, a1 o1 * a2 o2 * a3 o3 *
          ((primeWeight n - 1 / Real.log (n : ℝ)) *
            (if o2 < o1 ∧ o3 < o2 ∧ n < o3 ∧
        lowerFourRegion ε (expo ε x o1) (expo ε x o2) (expo ε x o3) (expo ε x n) then
              ω ((Real.log ((m : ℝ) / ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ))) - Real.log (n : ℝ)) /
              Real.log (n : ℝ)) / Real.log (n : ℝ) /
            ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ) * (n : ℝ)) else 0)) := by
    rw [four_sum_filter_iter]
    refine Finset.sum_congr rfl fun o1 ho1 => Finset.sum_congr rfl fun o2 ho2 =>
      Finset.sum_congr rfl fun o3 ho3 => Finset.sum_congr rfl fun n hn => ?_
    have ho1' : (0 : ℝ) < (o1 : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ho1).1
    have ho2' : (0 : ℝ) < (o2 : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ho2).1
    have ho3' : (0 : ℝ) < (o3 : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ho3).1
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hΦ : ω (Real.log ((m : ℝ) / ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ) * (n : ℝ))) /
          Real.log (n : ℝ)) / Real.log (n : ℝ) / ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ) * (n : ℝ)) =
        ω ((Real.log ((m : ℝ) / ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ))) - Real.log (n : ℝ)) /
              Real.log (n : ℝ)) / Real.log (n : ℝ) /
            ((o1 : ℝ) * (o2 : ℝ) * (o3 : ℝ) * (n : ℝ)) := by
      rw [four_phi_split hm0 (by positivity) hn']
    dsimp only
    split_ifs with g1
    · rw [hΦ]
      ring
    · ring
  rw [hre]
  refine (four_iterated_abs_le _ a1 a2 a3 hb1 hb2 hb3 _).trans ?_
  exact (mul_le_mul_of_nonneg_left key (by norm_num)).trans sfin

/-- The cofactor variable `n5` of the E4 sum, summed over the prime quadruples, with the stretched
exponential error: the analogue of `four_cofactor_riemann`. The power saving `Y^(-1/10)` of
`four_cofactor_block` is stronger than the stretched exponential, so it is absorbed by
`exp_linear_absorb` and `log_pow_mul_exp_le`. -/
private theorem four_cofactor_riemann_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    (N₀ : ℝ) → 0 < N₀ → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ U : ℕ, U ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ →
      |∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧
              i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          ((∑ n ∈ Finset.Ioc (⌊x ^ (11 / 20 + ε)⌋₊ / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2))
                (U / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2)),
              ω (Real.log (n : ℝ) / Real.log (i.2.2.2 : ℝ)) / Real.log (i.2.2.2 : ℝ)) -
            ∑ m ∈ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ U,
              ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
                  (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
                Real.log (i.2.2.2 : ℝ) /
                  ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ)))| ≤
        C * x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
  intro N₀ hN₀
  obtain ⟨C1, hC1pos, hC1⟩ := exp_linear_absorb N₀ hN₀
  obtain ⟨CL, hCL, hLX⟩ := log_pow_mul_exp_le N₀ 4
  refine ⟨max (max (max C1 ((2 : ℝ) ^ 12)) (max (Real.exp 2) 224)) CL, fun x hx U hU => ?_⟩
  have hxC1 : C1 ≤ x :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
  have hx12 : (2 : ℝ) ^ 12 ≤ x :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
  have hxe : Real.exp 2 ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hx))
  have hCLx : CL ≤ x := (le_max_right _ _).trans hx
  have hC224 : (224 : ℝ) ≤ max (max (max C1 ((2 : ℝ) ^ 12)) (max (Real.exp 2) 224)) CL :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx12
  have hxpos : 0 < x := by linarith
  have hY43 : (4 : ℝ) ^ 3 ≤ x ^ (11 / 20 + ε) := by
    refine Decomp514a.four_shortY_ge_of_sq_le hε hx1 ?_
    have h43 : ((4 : ℝ) ^ 3) ^ 2 = (2 : ℝ) ^ 12 := by norm_num
    rw [h43]
    exact hx12
  have hYpos : 0 < x ^ (11 / 20 + ε) := lt_of_lt_of_le (by norm_num) hY43
  have hl2 : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hlpos : 0 < Real.log x := by linarith
  have hNle : (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
    Nat.floor_le (by linarith)
  have hU' : (U : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := (Nat.cast_le.mpr hU).trans hNle
  have hN1 : (1 : ℝ) ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by
    have : 1 ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith)
    exact_mod_cast this
  -- the level saving
  have hW : x ^ (11 / 200 : ℝ) ≤ (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) := by
    have hYge : x ^ (11 / 20 : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
      have h := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (11 / 20 : ℝ) ≤ 11 / 20 + ε)
      linarith
    calc x ^ (11 / 200 : ℝ) = (x ^ (11 / 20 : ℝ)) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_mul hxpos.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hYge (by norm_num)
  -- the level saving: `1/W ≤ exp(-log x / 20)`
  have hWexp : Real.exp (Real.log x / 20) ≤ (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) := by
    have h1 : Real.exp (Real.log x / 20) = x ^ (1 / 20 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      congr 1
      ring
    rw [h1]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) / 20 ≤ 11 / 200)).trans hW
  have hWpos : 0 < (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) hWexp
  -- the reciprocal sum
  have hrec := Decomp514a.four_reciprocal_sum_le ⌊2 * x ^ (11 / 20 + ε)⌋₊
    (((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
      (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
      (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
      (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
      i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧
        i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
        lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
          (expo ε x i.2.2.2))) (Finset.filter_subset _ _)
  have hlogN : 1 + Real.log (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤ 2 * Real.log x := by
    have h1 : Real.log (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤ Real.log (2 * x ^ (11 / 20 + ε)) :=
      Real.log_le_log (by linarith) hNle
    rw [Real.log_mul (by norm_num) hYpos.ne', Real.log_rpow hxpos] at h1
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h3 : (11 / 20 + ε) * Real.log x ≤ 3 / 5 * Real.log x :=
      mul_le_mul_of_nonneg_right (by norm_num at hε8 ⊢; linarith) hlpos.le
    linarith
  have hlogN0 : 0 ≤ 1 + Real.log (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by
    have := Real.log_nonneg hN1
    linarith
  have hrec2 := hrec.trans (pow_le_pow_left₀ hlogN0 hlogN 4)
  -- each quadruple
  have hterm : ∀ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧
              i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
      |(∑ n ∈ Finset.Ioc (⌊x ^ (11 / 20 + ε)⌋₊ / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2))
                (U / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2)),
              ω (Real.log (n : ℝ) / Real.log (i.2.2.2 : ℝ)) / Real.log (i.2.2.2 : ℝ)) -
            ∑ m ∈ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ U,
              ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
                  (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
                Real.log (i.2.2.2 : ℝ) /
                  ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ))| ≤
        14 * x ^ (11 / 20 + ε) / (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) *
          (1 / ((i.1 * i.2.1 * i.2.2.1 * i.2.2.2 : ℕ) : ℝ)) := by
    intro i hi
    obtain ⟨-, hp1, hp2, hp3, hp4, -, -, -, hreg⟩ := Finset.mem_filter.mp hi
    obtain ⟨-, hb2⟩ := Decomp514a.four_outer_bounds hε hε8 hY43 hp1 hp2 hp3 hp4 hreg
    have hdpos : 1 ≤ i.1 * i.2.1 * i.2.2.1 * i.2.2.2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos) hp4.pos
    have h := four_cofactor_block hω hz hdpos hp4.two_le ⌊x ^ (11 / 20 + ε)⌋₊ U
    simp only [Nat.cast_mul] at h ⊢
    refine h.trans ?_
    have hd0 : (0 : ℝ) < (i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ) := by
      have : (0 : ℝ) < ((i.1 * i.2.1 * i.2.2.1 * i.2.2.2 : ℕ) : ℝ) := by exact_mod_cast hdpos
      simpa only [Nat.cast_mul] using this
    have hp40 : (0 : ℝ) < (i.2.2.2 : ℝ) := by exact_mod_cast hp4.pos
    rw [div_le_iff₀ (mul_pos hd0 hp40)]
    have hWne := hWpos.ne'
    have hDne := hd0.ne'
    have e : 14 * x ^ (11 / 20 + ε) / (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) *
        (1 / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ))) *
        ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ) * (i.2.2.2 : ℝ)) =
        14 * x ^ (11 / 20 + ε) * ((i.2.2.2 : ℝ) / (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ)) := by
      have gen : ∀ K W D q : ℝ, W ≠ 0 → D ≠ 0 → K / W * (1 / D) * (D * q) = K * (q / W) := by
        intro K W D q hW hD
        field_simp
      exact gen _ _ _ _ hWne hDne
    rw [e]
    have h1 : (1 : ℝ) ≤ (i.2.2.2 : ℝ) / (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) := by
      rw [le_div_iff₀ hWpos, one_mul]
      exact hb2
    nlinarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  have hK0 : 0 ≤ 14 * x ^ (11 / 20 + ε) / (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) := by
    positivity
  refine (mul_le_mul_of_nonneg_left hrec2 hK0).trans ?_
  -- the power saving `1 / W <= exp (-log x / 20)` gives the stretched exponential error
  have hinvW : 1 / (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) ≤ Real.exp (-(Real.log x) / 20) := by
    have hinv : 1 / (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) ≤
        1 / Real.exp (Real.log x / 20) :=
      one_div_le_one_div_of_le (Real.exp_pos _) hWexp
    have he : 1 / Real.exp (Real.log x / 20) = Real.exp (-(Real.log x) / 20) := by
      rw [one_div, ← Real.exp_neg]
      congr 1
      ring
    rwa [he] at hinv
  have hstep : 14 * x ^ (11 / 20 + ε) / (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) *
      (2 * Real.log x) ^ 4 ≤
        224 * x ^ (11 / 20 + ε) * (Real.log x ^ (4 : ℕ) * Real.exp (-(Real.log x) / 20)) := by
    have h16 : (2 * Real.log x) ^ 4 = 16 * Real.log x ^ (4 : ℕ) := by ring
    have hbase : 14 * x ^ (11 / 20 + ε) / (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ) *
        (2 * Real.log x) ^ 4 =
        224 * (x ^ (11 / 20 + ε) *
          (Real.log x ^ (4 : ℕ) * (1 / (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ)))) := by
      rw [h16]
      field_simp
      ring
    rw [hbase]
    have hinner : Real.log x ^ (4 : ℕ) * (1 / (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ)) ≤
        Real.log x ^ (4 : ℕ) * Real.exp (-(Real.log x) / 20) :=
      mul_le_mul_of_nonneg_left hinvW (by positivity)
    calc 224 * (x ^ (11 / 20 + ε) *
          (Real.log x ^ (4 : ℕ) * (1 / (2 * x ^ (11 / 20 + ε)) ^ (1 / 10 : ℝ))))
        ≤ 224 * (x ^ (11 / 20 + ε) *
            (Real.log x ^ (4 : ℕ) * Real.exp (-(Real.log x) / 20))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_left hinner hYpos.le
      _ = 224 * x ^ (11 / 20 + ε) * (Real.log x ^ (4 : ℕ) * Real.exp (-(Real.log x) / 20)) := by
          ring
  refine hstep.trans ?_
  have h3 : Real.log x ^ (4 : ℕ) * Real.exp (-(Real.log x) / 20) ≤
      Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
    have hb1 : Real.log x ^ (4 : ℕ) * Real.exp (-(Real.log x) / 20) ≤
        Real.log x ^ (4 : ℕ) * Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hC1 x hxC1) (by positivity)
    have hb2 : Real.log x ^ (4 : ℕ) *
          Real.exp (-(N₀ + 5) * Real.log x ^ (1 / 3 : ℝ)) ≤
        Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
      refine le_trans ?_ (hLX x hCLx)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.exp_le_exp.mpr ?_
      have hL3 : (0 : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hlpos.le _
      nlinarith
    exact hb1.trans hb2
  refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) hYpos.le)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC224 hYpos.le) (Real.exp_pos _).le

set_option maxHeartbeats 2000000 in
/-- P0069 page 51, display 5.17, "a straightforward consequence of the prime number theorem",
the outer primes `p1`, `p2`, `p3`, `p4` of the E4 sum reached from display 5.15, at one point
`m` of J. The sum over the prime quadruples with exponents in E4 of
`ω(log (m / (p1 p2 p3 p4)) / log p4) / log p4` weighted by `1 / (p1 p2 p3 p4)` is
`(1 / log Z)` times the E4 integral of page 51 with `1` replaced by `s`, at `m = Z^s`, with
a stretched exponential error saved. Partial summation in `p1`, `p2`, `p3`, `p4` is `four_transfer_p1` to
`four_transfer_p4` of `FourDensityMain517a.lean`, proved from the prime number theorem.
The Riemann sum input `leaf_four_exponent_riemann` is proved in this file. -/
private theorem four_quad_density_pointwise_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    (N₀ : ℝ) → 0 < N₀ → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m : ℕ, ⌊x ^ (11 / 20 + ε)⌋₊ < m →
      m ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ →
      |(∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)),
          ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
              (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
            Real.log (i.2.2.2 : ℝ) /
              ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ))) -
        lowerFourDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) /
          Real.log (scaleZ ε x)| ≤ C * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
  intro N₀ hN₀
  obtain ⟨C1, h1⟩ := four_transfer_p1_exp ω hω hz hε hε8 N₀ hN₀
  obtain ⟨C2, h2⟩ := four_transfer_p2_exp ω hω hz hε hε8 N₀ hN₀
  obtain ⟨C3, h3⟩ := four_transfer_p3_exp ω hω hz hε hε8 N₀ hN₀
  obtain ⟨C4, h4⟩ := four_transfer_p4_exp ω hω hz hε hε8 N₀ hN₀
  obtain ⟨C5, h5⟩ := four_integer_riemann_exp ω hω hz hε hε8 N₀ hN₀
  refine ⟨max (max (max C1 C2) (max C3 C4)) (max C5 (|C1| + |C2| + |C3| + |C4| + |C5| + 1)),
    fun x hx m hm1 hm2 => ?_⟩
  have hx1 : C1 ≤ x :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
  have hx2 : C2 ≤ x :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
  have hx3 : C3 ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hx))
  have hx4 : C4 ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hx))
  have hx5 : C5 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hC6 : |C1| + |C2| + |C3| + |C4| + |C5| + 1 ≤
      max (max (max C1 C2) (max C3 C4)) (max C5 (|C1| + |C2| + |C3| + |C4| + |C5| + 1)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hxone : (1 : ℝ) ≤ x := by
    have := abs_nonneg C1
    have := abs_nonneg C2
    have := abs_nonneg C3
    have := abs_nonneg C4
    have := abs_nonneg C5
    linarith
  have hL : 0 ≤ Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
  have pw2 : ∀ n : ℕ, |primeWeight n| ≤ 2 := fun n => by
    unfold primeWeight
    split_ifs <;> norm_num
  have e1 := h1 x hx1 m hm1 hm2 primeWeight primeWeight primeWeight pw2 pw2 pw2
  have e2 := h2 x hx2 m hm1 hm2 (fun n : ℕ => 1 / Real.log (n : ℝ)) primeWeight primeWeight
    four_inv_log_le_two pw2 pw2
  have e3 := h3 x hx3 m hm1 hm2 (fun n : ℕ => 1 / Real.log (n : ℝ))
    (fun n : ℕ => 1 / Real.log (n : ℝ)) primeWeight four_inv_log_le_two four_inv_log_le_two pw2
  have e4 := h4 x hx4 m hm1 hm2 (fun n : ℕ => 1 / Real.log (n : ℝ))
    (fun n : ℕ => 1 / Real.log (n : ℝ)) (fun n : ℕ => 1 / Real.log (n : ℝ))
    four_inv_log_le_two four_inv_log_le_two four_inv_log_le_two
  have e5 := h5 x hx5 m hm1 hm2
  have tel := four_hybrid_telescope
    (((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
            (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
            i.2.1 < i.1 ∧ i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
              lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                (expo ε x i.2.2.2)))
    (fun i : ℕ × ℕ × ℕ × ℕ => primeWeight i.1)
    (fun i : ℕ × ℕ × ℕ × ℕ => primeWeight i.2.1)
    (fun i : ℕ × ℕ × ℕ × ℕ => primeWeight i.2.2.1)
    (fun i : ℕ × ℕ × ℕ × ℕ => primeWeight i.2.2.2)
    (fun i : ℕ × ℕ × ℕ × ℕ => 1 / Real.log (i.1 : ℝ))
    (fun i : ℕ × ℕ × ℕ × ℕ => 1 / Real.log (i.2.1 : ℝ))
    (fun i : ℕ × ℕ × ℕ × ℕ => 1 / Real.log (i.2.2.1 : ℝ))
    (fun i : ℕ × ℕ × ℕ × ℕ => 1 / Real.log (i.2.2.2 : ℝ))
    (fun i : ℕ × ℕ × ℕ × ℕ => (ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
              (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
            Real.log (i.2.2.2 : ℝ) /
              ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ))))
  rw [four_prime_filter_sum]
  have b1 := (abs_le.mp e1)
  have b2 := (abs_le.mp e2)
  have b3 := (abs_le.mp e3)
  have b4 := (abs_le.mp e4)
  have b5 := (abs_le.mp e5)
  have c1 := mul_le_mul_of_nonneg_right (le_abs_self C1) hL
  have c2 := mul_le_mul_of_nonneg_right (le_abs_self C2) hL
  have c3 := mul_le_mul_of_nonneg_right (le_abs_self C3) hL
  have c4 := mul_le_mul_of_nonneg_right (le_abs_self C4) hL
  have c5 := mul_le_mul_of_nonneg_right (le_abs_self C5) hL
  have c6 := mul_le_mul_of_nonneg_right hC6 hL
  have c7 : (|C1| + |C2| + |C3| + |C4| + |C5| + 1) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) =
      |C1| * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) + |C2| * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) + |C3| * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) +
        |C4| * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) + |C5| * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) + Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by ring
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]

set_option maxHeartbeats 2000000 in
/-- P0069 page 51, display 5.17, "a straightforward consequence of the prime number theorem",
applied to the outer primes `p1`, `p2`, `p3`, `p4` of the E4 sum reached from display 5.15: the
statement of `leaf_four_density_main`. With the rough cofactor `n5 = m / (p1 p2 p3 p4)`
replaced by its Buchstab density at level `p4`, the sum over prime quadruples with exponents in
E4 has local density the E4 integral of page 51 with `1` replaced by `s`, over `log Z`, at
`m = Z^s`, with the stretched exponential error on every prefix of J. The Riemann sum input
`leaf_four_exponent_riemann` is proved in this file. -/
private theorem four_density_exp (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    (N₀ : ℝ) → 0 < N₀ → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ U : ℕ, U ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ →
      |∑ m ∈ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ U,
        ((∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
              i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧
                i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
                lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                  (expo ε x i.2.2.2)),
            if i.1 * i.2.1 * i.2.2.1 * i.2.2.2 ∣ m then
              ω (Real.log ((m / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2) : ℕ) : ℝ) /
                  Real.log (i.2.2.2 : ℝ)) / Real.log (i.2.2.2 : ℝ)
            else 0) -
          lowerFourDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) /
            Real.log (scaleZ ε x))| ≤
        C * x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by
  intro N₀ hN₀
  obtain ⟨CA, hCA⟩ := four_quad_density_pointwise_exp ω hω hz hε hε8 N₀ hN₀
  obtain ⟨CB, hCB⟩ := four_cofactor_riemann_exp ω hω hz hε hε8 N₀ hN₀
  refine ⟨max (max CA CB) (|CB| + 2 * |CA| + 1), fun x hx U hU => ?_⟩
  have hxA : CA ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxB : CB ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hC3 : |CB| + 2 * |CA| + 1 ≤ max (max CA CB) (|CB| + 2 * |CA| + 1) := le_max_right _ _
  have hx1 : (1 : ℝ) ≤ x := by
    have h1 := abs_nonneg CA
    have h2 := abs_nonneg CB
    linarith
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hL : 0 ≤ Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := (Real.exp_pos _).le
  have hYL : 0 ≤ x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := mul_nonneg hYpos.le hL
  have hU' : (U : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
    (Nat.cast_le.mpr hU).trans (Nat.floor_le (by positivity))
  have hB' := hCB x hxB U hU
  have hmain := four_density_swap_combine
    (((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
      (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
      (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
      (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
      i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧
        i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
        lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
          (expo ε x i.2.2.2)))
    (fun i : ℕ × ℕ × ℕ × ℕ => i.1 * i.2.1 * i.2.2.1 * i.2.2.2)
    (fun i hi => by
      obtain ⟨-, hp1, hp2, hp3, hp4, -⟩ := Finset.mem_filter.mp hi
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos) hp4.pos)
    (fun (i : ℕ × ℕ × ℕ × ℕ) (n : ℕ) =>
      ω (Real.log (n : ℝ) / Real.log (i.2.2.2 : ℝ)) / Real.log (i.2.2.2 : ℝ))
    (fun (i : ℕ × ℕ × ℕ × ℕ) (m : ℕ) =>
      ω (Real.log ((m : ℝ) / ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) *
          (i.2.2.2 : ℝ))) / Real.log (i.2.2.2 : ℝ)) /
        Real.log (i.2.2.2 : ℝ) /
          ((i.1 : ℝ) * (i.2.1 : ℝ) * (i.2.2.1 : ℝ) * (i.2.2.2 : ℝ)))
    (fun m : ℕ => lowerFourDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) /
      Real.log (scaleZ ε x))
    ⌊x ^ (11 / 20 + ε)⌋₊ U (|CA| * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)))
    (CB * x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)))
    (mul_nonneg (abs_nonneg CA) hL) hB'
    (fun m hm => by
      have hm' := Finset.mem_Ioc.mp hm
      exact (hCA x hxA m hm'.1 (hm'.2.trans hU)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self CA) hL))
  refine hmain.trans ?_
  have h1 : CB * x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) ≤
      |CB| * (x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ))) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self CB) hYL
  have h2 : (U : ℝ) * (|CA| * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ))) ≤
      2 * |CA| * (x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ))) :=
    calc (U : ℝ) * (|CA| * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)))
        ≤ 2 * x ^ (11 / 20 + ε) * (|CA| * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_right hU' (mul_nonneg (abs_nonneg CA) hL)
      _ = 2 * |CA| * (x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ))) := by ring
  have h3 := mul_le_mul_of_nonneg_right hC3 hYL
  have h4 : (|CB| + 2 * |CA| + 1) * (x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ))) =
      |CB| * (x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ))) +
        2 * |CA| * (x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ))) +
        x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) := by ring
  have h5 : max (max CA CB) (|CB| + 2 * |CA| + 1) * x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ)) =
      max (max CA CB) (|CB| + 2 * |CA| + 1) *
        (x ^ (11 / 20 + ε) * Real.exp (-N₀ * Real.log x ^ (1 / 3 : ℝ))) := by ring
  linarith
/-- LEAF: P0069 page 51 display 5.17, the outer primes `p1`, `p2`, `p3`, `p4` of the E4 term,
"a straightforward consequence of the prime number theorem, with error term
`Y exp(-ε L^(1/2))`". Class HARD. With the rough cofactor `n5 = m / (p1 p2 p3 p4)` replaced by
its Buchstab density at level `p4`, the sum over prime quadruples with exponents in E4 has local
density the E4 integral of page 51 with `1` replaced by `s`, over `log Z`, at `m = Z^s`, with
error `Y T0^(-5)` on every integer subinterval of J. This is the window form of the proved
prefix statement `LowerShortC165.leaf_four_density_main`. -/
theorem leaf_four_main_window (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ a b : ℕ, ⌊x ^ (11 / 20 + ε)⌋₊ ≤ a →
      b ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ →
      |∑ m ∈ Finset.Ioc a b,
        ((∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
              i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧
                i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
                lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                  (expo ε x i.2.2.2)),
            if i.1 * i.2.1 * i.2.2.1 * i.2.2.2 ∣ m then
              ω (Real.log ((m / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2) : ℕ) : ℝ) /
                  Real.log (i.2.2.2 : ℝ)) / Real.log (i.2.2.2 : ℝ)
            else 0) -
          lowerFourDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) /
            Real.log (scaleZ ε x))| ≤
        C * x ^ (11 / 20 + ε) * (perronT0 x ^ 5)⁻¹ := by
  obtain ⟨C0, hC0⟩ := four_density_exp ω hω hz hε hε8 5 (by norm_num)
  refine ⟨max (2 * |C0|) 1, fun x hx a b ha hb => ?_⟩
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) hx) _
  have hT : (perronT0 x ^ 5)⁻¹ = Real.exp (-5 * Real.log x ^ (1 / 3 : ℝ)) := by
    unfold perronT0
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    push_cast
    ring_nf
  have hCn : (0 : ℝ) ≤ max (2 * |C0|) 1 := le_trans zero_le_one (le_max_right _ _)
  have hC0le : C0 ≤ max (2 * |C0|) 1 := by
    have h1 : C0 ≤ 2 * |C0| := by
      have h2 := le_abs_self C0
      have h3 := abs_nonneg C0
      linarith
    exact h1.trans (le_max_left _ _)
  have hxC0 : C0 ≤ x := hC0le.trans hx
  rcases le_or_gt a b with hab | hab
  · have ha2 : a ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ := hab.trans hb
    have h1 := hC0 x hxC0 b hb
    have h2 := hC0 x hxC0 a ha2
    have hsub : Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ a ⊆ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ b := by
      intro m hm
      simp only [Finset.mem_Ioc] at hm ⊢
      exact ⟨hm.1, hm.2.trans hab⟩
    have hss : Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ b \ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ a =
        Finset.Ioc a b := by
      ext m
      simp only [Finset.mem_sdiff, Finset.mem_Ioc]
      omega
    have hsd := Finset.sum_sdiff hsub (f := fun m =>
        ((∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
              i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧
                i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
                lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                  (expo ε x i.2.2.2)),
            if i.1 * i.2.1 * i.2.2.1 * i.2.2.2 ∣ m then
              ω (Real.log ((m / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2) : ℕ) : ℝ) /
                  Real.log (i.2.2.2 : ℝ)) / Real.log (i.2.2.2 : ℝ)
            else 0) -
          lowerFourDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) /
            Real.log (scaleZ ε x)))
    rw [hss] at hsd
    beta_reduce at hsd
    have hdiff : ∑ m ∈ Finset.Ioc a b,
        ((∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
              i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧
                i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
                lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                  (expo ε x i.2.2.2)),
            if i.1 * i.2.1 * i.2.2.1 * i.2.2.2 ∣ m then
              ω (Real.log ((m / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2) : ℕ) : ℝ) /
                  Real.log (i.2.2.2 : ℝ)) / Real.log (i.2.2.2 : ℝ)
            else 0) -
          lowerFourDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) /
            Real.log (scaleZ ε x)) =
        ∑ m ∈ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ b,
        ((∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
              i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧
                i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
                lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                  (expo ε x i.2.2.2)),
            if i.1 * i.2.1 * i.2.2.1 * i.2.2.2 ∣ m then
              ω (Real.log ((m / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2) : ℕ) : ℝ) /
                  Real.log (i.2.2.2 : ℝ)) / Real.log (i.2.2.2 : ℝ)
            else 0) -
          lowerFourDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) /
            Real.log (scaleZ ε x)) -
        ∑ m ∈ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ a,
        ((∑ i ∈ ((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
              (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
              i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧
                i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
                lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
                  (expo ε x i.2.2.2)),
            if i.1 * i.2.1 * i.2.2.1 * i.2.2.2 ∣ m then
              ω (Real.log ((m / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2) : ℕ) : ℝ) /
                  Real.log (i.2.2.2 : ℝ)) / Real.log (i.2.2.2 : ℝ)
            else 0) -
          lowerFourDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) /
            Real.log (scaleZ ε x)) :=
      eq_sub_iff_add_eq.mpr hsd
    rw [hdiff, hT]
    refine (abs_sub _ _).trans ?_
    have hsum2 : C0 * x ^ (11 / 20 + ε) * Real.exp (-5 * Real.log x ^ (1 / 3 : ℝ)) +
        C0 * x ^ (11 / 20 + ε) * Real.exp (-5 * Real.log x ^ (1 / 3 : ℝ)) ≤
        max (2 * |C0|) 1 * x ^ (11 / 20 + ε) * Real.exp (-5 * Real.log x ^ (1 / 3 : ℝ)) := by
      rw [← add_mul, ← add_mul]
      have h2C : C0 + C0 ≤ max (2 * |C0|) 1 := by
        have : C0 + C0 ≤ 2 * |C0| := by
          have := le_abs_self C0
          linarith
        exact this.trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2C hY0.le) (Real.exp_pos _).le
    linarith [h1, h2, hsum2]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg hCn hY0.le) (by unfold perronT0; positivity)

/-! ### Proved steps -/

/-- PROVED. P0069 page 51 display 5.17: the rough density estimate summed over the outer
prime products `d i ≤ L`, as `LowerShortC165.rough_family_density_sum` with a general error
`E ≥ 0` in place of a log power. -/
theorem rough_family_density_sum_E (ω : ℝ → ℝ) {c C E X : ℝ} (hC : 0 < C) (hE : 0 ≤ E)
    (hmain : ∀ z : ℕ, X ^ c ≤ (z : ℝ) → ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X →
      |∑ n ∈ Finset.Ioc a b, (Task308.roughIndicator n z -
          ω (Real.log n / Real.log z) / Real.log z)| ≤ C * b * E)
    {ι : Type} (I : Finset ι) (d z : ι → ℕ) (L U : ℕ) (M : ℝ)
    (hI : ∀ i ∈ I, 1 ≤ d i ∧ d i ≤ L ∧ X ^ c ≤ (z i : ℝ)) (hU : (U : ℝ) ≤ X)
    (hM : ∑ i ∈ I, (1 : ℝ) / (d i : ℝ) ≤ M) :
    |∑ m ∈ Finset.Ioc L U, ∑ i ∈ I, (if d i ∣ m then
        Task308.roughIndicator (m / d i) (z i) -
          ω (Real.log ((m / d i : ℕ) : ℝ) / Real.log (z i : ℝ)) / Real.log (z i : ℝ)
        else 0)| ≤ C * M * U * E := by
  have hUnn : (0 : ℝ) ≤ (U : ℝ) := Nat.cast_nonneg U
  rw [Finset.sum_comm]
  have hterm : ∀ i ∈ I, |∑ m ∈ Finset.Ioc L U, (if d i ∣ m then
        Task308.roughIndicator (m / d i) (z i) -
          ω (Real.log ((m / d i : ℕ) : ℝ) / Real.log (z i : ℝ)) / Real.log (z i : ℝ)
        else 0)| ≤ C * U * E * ((1 : ℝ) / (d i : ℝ)) := by
    intro i hi
    obtain ⟨hd1, hdL, hz⟩ := hI i hi
    have hd0 : 0 < d i := hd1
    rw [real_sum_dvd_reindex hd1 L U
      (fun m => Task308.roughIndicator (m / d i) (z i) -
          ω (Real.log ((m / d i : ℕ) : ℝ) / Real.log (z i : ℝ)) / Real.log (z i : ℝ))]
    have hre : ∑ n ∈ Finset.Ioc (L / d i) (U / d i),
        (Task308.roughIndicator (d i * n / d i) (z i) -
          ω (Real.log ((d i * n / d i : ℕ) : ℝ) / Real.log (z i : ℝ)) / Real.log (z i : ℝ)) =
        ∑ n ∈ Finset.Ioc (L / d i) (U / d i),
          (Task308.roughIndicator n (z i) -
            ω (Real.log (n : ℝ) / Real.log (z i : ℝ)) / Real.log (z i : ℝ)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Nat.mul_div_cancel_left n hd0]
    rw [hre]
    have hcast : ((U / d i : ℕ) : ℝ) ≤ (U : ℝ) / (d i : ℝ) := Nat.cast_div_le
    have hUd : (U : ℝ) / (d i : ℝ) ≤ U :=
      div_le_self hUnn (by exact_mod_cast hd1)
    have hb := hmain (z i) hz (L / d i) (U / d i)
      (Nat.div_pos hdL hd0) (hcast.trans (hUd.trans hU))
    calc |∑ n ∈ Finset.Ioc (L / d i) (U / d i),
          (Task308.roughIndicator n (z i) -
            ω (Real.log (n : ℝ) / Real.log (z i : ℝ)) / Real.log (z i : ℝ))|
        ≤ C * ((U / d i : ℕ) : ℝ) * E := hb
      _ ≤ C * ((U : ℝ) / (d i : ℝ)) * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hC.le) hE
      _ = C * U * E * ((1 : ℝ) / (d i : ℝ)) := by ring
  have hK : 0 ≤ C * U * E := mul_nonneg (mul_nonneg hC.le hUnn) hE
  calc |∑ i ∈ I, ∑ m ∈ Finset.Ioc L U, (if d i ∣ m then
        Task308.roughIndicator (m / d i) (z i) -
          ω (Real.log ((m / d i : ℕ) : ℝ) / Real.log (z i : ℝ)) / Real.log (z i : ℝ)
        else 0)|
      ≤ ∑ i ∈ I, C * U * E * ((1 : ℝ) / (d i : ℝ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = C * U * E * ∑ i ∈ I, (1 : ℝ) / (d i : ℝ) := by rw [Finset.mul_sum]
    _ ≤ C * U * E * M := mul_le_mul_of_nonneg_left hM hK
    _ = C * M * U * E := by ring

/-- PROVED. The reciprocal sum over the quadruples, `(1 + log 2Y)^4`, is at most
`T0 = exp(L^(1/3))` once `L^(1/3) ≥ 81 * 13!`, by `u^13 / 13! ≤ exp u`. -/
theorem log_four_le_perronT0 {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    (hx : Real.exp ((81 * (Nat.factorial 13 : ℝ)) ^ 3) ≤ x) :
    (1 + Real.log (2 * x ^ (11 / 20 + ε))) ^ 4 ≤ perronT0 x := by
  set K : ℝ := 81 * (Nat.factorial 13 : ℝ) with hK
  have hK1 : 1 ≤ K := by
    have h13 : 1 ≤ Nat.factorial 13 := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 13)
    have : (1 : ℝ) ≤ (Nat.factorial 13 : ℝ) := by exact_mod_cast h13
    rw [hK]; linarith
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : K ^ 3 ≤ Real.log x := by
    rw [← Real.log_exp (K ^ 3)]; exact Real.log_le_log (Real.exp_pos _) hx
  set L := Real.log x with hLdef
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK1
  have hL1 : 1 ≤ L := le_trans hK3 hL
  set u := L ^ (1 / 3 : ℝ) with hu
  have hu3 : u ^ 3 = L := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have huK : K ≤ u := by
    by_contra h
    push_neg at h
    have : u ^ 3 < K ^ 3 := pow_lt_pow_left₀ h hu0 (by norm_num)
    linarith
  -- `1 + log (2Y) ≤ 3 L`
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hlogY : Real.log (x ^ (11 / 20 + ε)) = (11 / 20 + ε) * L := Real.log_rpow hx0 _
  have hlog2Y : Real.log (2 * x ^ (11 / 20 + ε)) = Real.log 2 + (11 / 20 + ε) * L := by
    rw [Real.log_mul (by norm_num) hY0.ne', hlogY]
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA0 : 0 ≤ 1 + Real.log (2 * x ^ (11 / 20 + ε)) := by
    rw [hlog2Y]; nlinarith
  have hA3 : 1 + Real.log (2 * x ^ (11 / 20 + ε)) ≤ 3 * u ^ 3 := by
    rw [hlog2Y, hu3]; nlinarith
  have hpow : (1 + Real.log (2 * x ^ (11 / 20 + ε))) ^ 4 ≤ (3 * u ^ 3) ^ 4 :=
    pow_le_pow_left₀ hA0 hA3 4
  have hexp := Real.pow_div_factorial_le_exp u hu0 13
  have hT : perronT0 x = Real.exp u := by unfold perronT0; rw [← hLdef, ← hu]
  rw [hT]
  have hfac : (0 : ℝ) < (Nat.factorial 13 : ℝ) := by exact_mod_cast Nat.factorial_pos 13
  have hu12 : 0 ≤ u ^ 12 := by positivity
  have key : (3 * u ^ 3) ^ 4 ≤ u ^ 13 / (Nat.factorial 13 : ℝ) := by
    rw [le_div_iff₀ hfac]
    have e1 : (3 * u ^ 3) ^ 4 * (Nat.factorial 13 : ℝ) = u ^ 12 * K := by rw [hK]; ring
    have e2 : u ^ 13 = u ^ 12 * u := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left huK hu12
  linarith

/-- PROVED from `leaf_rough_window` and `leaf_four_main_window`, CONDITIONAL ON them. The exact
statement of `DQ517Window.leaf_four_window`, P0069 page 51 display 5.17, the E4 term on every
integer subinterval of J. Route of `four_rough_density_of_leaves`: the E4 sum is the family sum
`four_terms_eq_family`; `family_density_split` separates the rough step from the outer step;
the rough step is summed by `rough_family_density_sum_E` with the reciprocal sum
`four_reciprocal_sum_le`, which `log_four_le_perronT0` absorbs into one power of `T0`. -/
theorem leaf_four_window_of_leaves (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ a b : ℕ, ⌊x ^ (11 / 20 + ε)⌋₊ ≤ a →
      b ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ →
      |∑ m ∈ Finset.Ioc a b, (lowerFourTerms ε x m -
          lowerFourDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) /
            Real.log (scaleZ ε x))| ≤
        C * x ^ (11 / 20 + ε) * (perronT0 x ^ 5)⁻¹ := by
  obtain ⟨C0, hC0, hR⟩ := leaf_rough_window ω hω hz hε hε8
  obtain ⟨C1, hM⟩ := leaf_four_main_window ω hω hz hε hε8
  set K : ℝ := Real.exp ((81 * (Nat.factorial 13 : ℝ)) ^ 3) with hKdef
  refine ⟨max (max (2 * C0 + C1) C0) (max C1 (max ((2 : ℝ) ^ 12) K)), ?_⟩
  intro x hx a b ha hb
  have hxC : 2 * C0 + C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxC0 : C0 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxC1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx12 : (2 : ℝ) ^ 12 ≤ x := le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) hx
  have hxK : K ≤ x := le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx12
  have hY43 : (4 : ℝ) ^ 3 ≤ x ^ (11 / 20 + ε) := by
    refine Decomp514a.four_shortY_ge_of_sq_le hε hx1 ?_
    have h43 : ((4 : ℝ) ^ 3) ^ 2 = (2 : ℝ) ^ 12 := by norm_num
    rw [h43]
    exact hx12
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY1 : (1 : ℝ) ≤ Y := le_trans (by norm_num) hY43
  set T := perronT0 x with hTdef
  have hT1 : 1 ≤ T := by
    rw [hTdef]; unfold perronT0
    exact Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hT0 : 0 < T := by linarith
  have hCnn : 0 ≤ max (max (2 * C0 + C1) C0) (max C1 (max ((2 : ℝ) ^ 12) K)) :=
    le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans
      (le_max_right _ _))
  have hscale : 0 ≤ Y * (T ^ 5)⁻¹ := by positivity
  rcases lt_or_ge b a with hba | hab
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, abs_zero]
    have := mul_nonneg hCnn hscale
    calc (0 : ℝ) ≤ _ := this
      _ = _ := by ring
  set N := ⌊2 * Y⌋₊ with hN
  have hNle : (N : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
  have hN1 : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hbR : (b : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr hb).trans hNle
  set I := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ
          (Finset.Icc 1 N)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
          i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧
            i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
            lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
              (expo ε x i.2.2.2)) with hIdef
  have hsp := family_density_split I (Finset.Ioc a b)
      (lowerFourTerms ε x)
      (fun m : ℕ => lowerFourDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) /
            Real.log (scaleZ ε x))
      (fun (i : ℕ × ℕ × ℕ × ℕ) (m : ℕ) =>
        Task308.roughIndicator (m / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2)) i.2.2.2)
      (fun (i : ℕ × ℕ × ℕ × ℕ) (m : ℕ) =>
        ω (Real.log ((m / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2) : ℕ) : ℝ) /
            Real.log (i.2.2.2 : ℝ)) / Real.log (i.2.2.2 : ℝ))
      (fun (i : ℕ × ℕ × ℕ × ℕ) (m : ℕ) => i.1 * i.2.1 * i.2.2.1 * i.2.2.2 ∣ m)
      (fun m hm => by
        have hm' := Finset.mem_Ioc.mp hm
        exact Decomp514a.four_terms_eq_family ε x (by omega) (hm'.2.trans hb))
  have hRx := hR x hxC0
  have hM4 : ∑ i ∈ I, (1 : ℝ) / ((i.1 * i.2.1 * i.2.2.1 * i.2.2.2 : ℕ) : ℝ) ≤
      (1 + Real.log N) ^ 4 :=
    Decomp514a.four_reciprocal_sum_le N I (Finset.filter_subset _ _)
  have h1 := rough_family_density_sum_E ω hC0 (E := (T ^ 6)⁻¹) (by positivity)
      (X := 2 * Y) (c := 1 / 10)
      (fun z hz a' b' ha' hb' => hRx z hz a' b' ha' hb')
      I (fun i : ℕ × ℕ × ℕ × ℕ => i.1 * i.2.1 * i.2.2.1 * i.2.2.2)
      (fun i : ℕ × ℕ × ℕ × ℕ => i.2.2.2) a b ((1 + Real.log N) ^ 4)
      (by
        intro i hi
        obtain ⟨-, hp1, hp2, hp3, hp4, -, -, -, hreg⟩ := Finset.mem_filter.mp hi
        obtain ⟨hb1, hb2⟩ := Decomp514a.four_outer_bounds hε hε8 hY43 hp1 hp2 hp3 hp4 hreg
        exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos) hp4.pos,
          hb1.trans ha, hb2⟩)
      hbR hM4
  have h2 := hM x hxC1 a b ha hb
  -- the reciprocal sum is absorbed by one power of `T0`
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR
  have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * Y) := Real.log_le_log (by linarith) hNle
  have hMT : (1 + Real.log N) ^ 4 ≤ T :=
    (pow_le_pow_left₀ (by linarith) (by linarith) 4).trans
      (log_four_le_perronT0 hε hε8 hxK)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hM0 : 0 ≤ (1 + Real.log N) ^ 4 := by positivity
  have h3 : C0 * (1 + Real.log N) ^ 4 * b * (T ^ 6)⁻¹ ≤ 2 * C0 * (Y * (T ^ 5)⁻¹) := by
    calc C0 * (1 + Real.log N) ^ 4 * b * (T ^ 6)⁻¹ ≤ C0 * T * (2 * Y) * (T ^ 6)⁻¹ := by
          gcongr
      _ = 2 * C0 * (Y * (T ^ 5)⁻¹) := by field_simp
  refine (congrArg abs hsp).le.trans ((abs_add_le _ _).trans
    ((add_le_add (h1.trans h3) h2).trans ?_))
  calc 2 * C0 * (Y * (T ^ 5)⁻¹) + C1 * Y * (T ^ 5)⁻¹
      = (2 * C0 + C1) * (Y * (T ^ 5)⁻¹) := by ring
    _ ≤ max (max (2 * C0 + C1) C0) (max C1 (max ((2 : ℝ) ^ 12) K)) * (Y * (T ^ 5)⁻¹) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hscale
    _ = _ := by ring

/-- PROVED. The assembly has the exact type of the LEAF `DQ517Window.leaf_four_window`. -/
example : type_of% @DQ517Window.leaf_four_window := @leaf_four_window_of_leaves

end LeanLab.BHP1997.DQ517FourWindow

#print axioms LeanLab.BHP1997.DQ517FourWindow.rough_family_density_sum_E
#print axioms LeanLab.BHP1997.DQ517FourWindow.log_four_le_perronT0
#print axioms LeanLab.BHP1997.DQ517FourWindow.leaf_four_window_of_leaves
