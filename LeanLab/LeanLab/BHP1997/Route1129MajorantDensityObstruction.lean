/-
Obstruction to `leaf_upper_short_majorant_distribution` of
`SPLIT_leaf_upper_short_majorant_exists`, and to its parent
`leaf_upper_short_majorant_exists` of `SPLIT_upper_short_coefficient`.

The short-interval distribution clause at modulus one and at the full truncation
`t = 2 Y`, `Y = x ^ (11 / 20 + ε)`, pins the total mass of the family on the short interval:
it is at most `v * card / log Y + C * Y / log x`. The density asked for in the two statements
is below `2.2` by `upper_density_bound`. So either statement forces the count of the
`Y ^ c1` rough integers of `(Y, 2 Y]`, the first positive piece `upperG`, to be at most
`2.2 * card / log Y + C * Y / log x`. The true count is asymptotic to
`omega (1 / c1) / c1 * Y / log Y`, about `4.49 * Y / log Y`, and the primes with the products
of two primes alone give `(1 + log 7) * Y / log Y`, about `2.94 * Y / log Y`. That last step
is NOT formalised here; this file proves only the forced count bound, with no sorry.

CORRECTION: the bound `C * Y / log x` above, from the clause at `A = 1`, has the same order as
the main term and refutes nothing. The `_sq` theorems at the end of the file use `A = 2`, error
`C * Y * (log x) ^ (-2)`, and are the ones the obstruction rests on.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_short_coefficient

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- P0069 Baker Harman Pintz 1997, page 3, condition iii of Theorem 2, read at modulus one and
`t = 2 Y`: the total of the family over the short interval is at most
`v * card / log Y + C * Y * (log x) ^ (-1)`. -/
theorem short_distribution_total_le {ε v : ℝ} {b : ℝ → ℕ → ℝ}
    (h : Task308.ShortDistribution ε v b) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∑ m ∈ rightInterval ε x, b x m ≤
        v * ((rightInterval ε x).card : ℝ) / Real.log (x ^ (11 / 20 + ε)) +
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-1 : ℝ) := by
  obtain ⟨C0, hC0⟩ := h 1 one_pos
  refine ⟨max C0 (Real.exp 1), fun x hx => ?_⟩
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0.le _
  have key := hC0 x (le_trans (le_max_left _ _) hx) 1 le_rfl
    (by rw [Real.rpow_one]; exact_mod_cast hlog1) (1 : DirichletCharacter ℂ 1)
    (2 * x ^ (11 / 20 + ε)) le_rfl
  have hfilter : (rightInterval ε x).filter
      (fun m : ℕ => (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε)) = rightInterval ε x := by
    apply Finset.filter_true_of_mem
    intro m hm
    unfold rightInterval at hm
    have h1 : (m : ℝ) ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp hm).2
    exact h1.trans (Nat.floor_le (by linarith))
  rw [hfilter] at key
  have hterm : ∀ m ∈ rightInterval ε x,
      ((b x m : ℂ) * (1 : DirichletCharacter ℂ 1) (m : ZMod 1) -
        Thm2.delta (1 : DirichletCharacter ℂ 1) * v / Real.log (x ^ (11 / 20 + ε))) =
      ((b x m - v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ) := by
    intro m _
    have hu : IsUnit ((m : ZMod 1)) := isUnit_of_subsingleton _
    rw [MulChar.one_apply hu]
    simp [Thm2.delta]
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs] at key
  have key2 := (le_abs_self _).trans key
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at key2
  have hC : C0 * x ^ (11 / 20 + ε) * Real.log x ^ (-1 : ℝ) ≤
      max C0 (Real.exp 1) * x ^ (11 / 20 + ε) * Real.log x ^ (-1 : ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hY)
      (Real.rpow_nonneg (by linarith) _)
  have heq : v * ((rightInterval ε x).card : ℝ) / Real.log (x ^ (11 / 20 + ε)) =
      ((rightInterval ε x).card : ℝ) * (v / Real.log (x ^ (11 / 20 + ε))) := by ring
  rw [heq]
  linarith

/-- P0069 Baker Harman Pintz 1997, Section 5, page 53. The third piece `j_m` is a sum of
sifting indicators, so it is nonnegative. -/
theorem upperJ_nonneg' (ε Y : ℝ) (m : ℕ) : 0 ≤ upperJ ε Y m := by
  unfold upperJ
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => upperRough_nonneg _ _

/-- Obstruction, pages 3 and 53. If any family `b1` that majorises the two positive pieces
`upperG + upperJ` on the short interval from some point on has the distribution clause at the
short-weight density `ω (1 / c4) / c4 + upperDeletedIntegral ω ε`, then the number of
`Y ^ c1` rough integers of the short interval, counted by `upperG`, is at most
`2.2 * card / log Y + C * Y * (log x) ^ (-1)`. This is the conclusion of
`leaf_upper_short_majorant_exists` with the divisor bound dropped. -/
theorem upper_short_majorant_forces_rough_count {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {b1 : ℝ → ℕ → ℝ}
    (hdist : Task308.ShortDistribution ε
      (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε) b1)
    (hmaj : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      upperG ε (x ^ (11 / 20 + ε)) m + upperJ ε (x ^ (11 / 20 + ε)) m ≤ b1 x m) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∑ m ∈ rightInterval ε x, upperG ε (x ^ (11 / 20 + ε)) m ≤
        2.2 * ((rightInterval ε x).card : ℝ) / Real.log (x ^ (11 / 20 + ε)) +
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-1 : ℝ) := by
  obtain ⟨C0, hC0⟩ := short_distribution_total_le hdist
  obtain ⟨X, hX⟩ := hmaj
  have hv := upper_density_bound hω hz hε.le hε8 (le_refl
    (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε))
  refine ⟨max (max C0 X) 1, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxC : C0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX : X ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
  have hlogY : 0 ≤ Real.log (x ^ (11 / 20 + ε)) := Real.log_nonneg hY1
  have h1 : ∑ m ∈ rightInterval ε x, upperG ε (x ^ (11 / 20 + ε)) m ≤
      ∑ m ∈ rightInterval ε x, b1 x m :=
    Finset.sum_le_sum fun m hm =>
      le_trans (le_add_of_nonneg_right (upperJ_nonneg' _ _ _)) (hX x hxX m hm)
  have h2 := hC0 x hxC
  have h3 : (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε) * ((rightInterval ε x).card : ℝ) /
          Real.log (x ^ (11 / 20 + ε)) ≤
      2.2 * ((rightInterval ε x).card : ℝ) / Real.log (x ^ (11 / 20 + ε)) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hv.le (Nat.cast_nonneg _)) hlogY
  have h4 : C0 * x ^ (11 / 20 + ε) * Real.log x ^ (-1 : ℝ) ≤
      max (max C0 X) 1 * x ^ (11 / 20 + ε) * Real.log x ^ (-1 : ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
        (by linarith))
      (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  linarith

/-- The same obstruction for the unit statement `leaf_upper_short_majorant_distribution`: its
conclusion, the distribution clause for the masked two positive piece family, forces the same
bound on the rough count. -/
theorem upper_short_masked_distribution_forces_rough_count {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hdist : Task308.ShortDistribution ε
      (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε)
      (fun x m => if m ∈ rightInterval ε x then
        upperG ε (x ^ (11 / 20 + ε)) m + upperJ ε (x ^ (11 / 20 + ε)) m else 0)) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∑ m ∈ rightInterval ε x, upperG ε (x ^ (11 / 20 + ε)) m ≤
        2.2 * ((rightInterval ε x).card : ℝ) / Real.log (x ^ (11 / 20 + ε)) +
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-1 : ℝ) :=
  upper_short_majorant_forces_rough_count hω hz hε hε8 hdist
    ⟨0, fun _ _ _ hm => le_of_eq (ite_eq_left hm).symm⟩

/-! ## Correction: the `A = 2` versions

The three theorems above use the clause at `A = 1`. Their error term `C * Y * (log x) ^ (-1)`
has the same order as the main term `2.2 * card / log Y`, since `log Y = (11 / 20 + ε) * log x`,
so they are true and refute nothing. The versions below use `A = 2`; their error term is of
lower order, so they reduce the FALSE candidate to: the rough count density is above `2.2`.
That last fact is still NOT formalised. -/

/-- Correction of `short_distribution_total_le`, clause read at `A = 2` so that the error
term is of lower order than the main term. P0069 Baker Harman Pintz 1997, page 3, condition iii of Theorem 2, read at modulus one and
`t = 2 Y`: the total of the family over the short interval is at most
`v * card / log Y + C * Y * (log x) ^ (-2)`. -/
theorem short_distribution_total_le_sq {ε v : ℝ} {b : ℝ → ℕ → ℝ}
    (h : Task308.ShortDistribution ε v b) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∑ m ∈ rightInterval ε x, b x m ≤
        v * ((rightInterval ε x).card : ℝ) / Real.log (x ^ (11 / 20 + ε)) +
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-2 : ℝ) := by
  obtain ⟨C0, hC0⟩ := h 2 two_pos
  refine ⟨max C0 (Real.exp 1), fun x hx => ?_⟩
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0.le _
  have key := hC0 x (le_trans (le_max_left _ _) hx) 1 le_rfl
    (by exact_mod_cast Real.one_le_rpow hlog1 (by norm_num : (0 : ℝ) ≤ 2))
    (1 : DirichletCharacter ℂ 1)
    (2 * x ^ (11 / 20 + ε)) le_rfl
  have hfilter : (rightInterval ε x).filter
      (fun m : ℕ => (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε)) = rightInterval ε x := by
    apply Finset.filter_true_of_mem
    intro m hm
    unfold rightInterval at hm
    have h1 : (m : ℝ) ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp hm).2
    exact h1.trans (Nat.floor_le (by linarith))
  rw [hfilter] at key
  have hterm : ∀ m ∈ rightInterval ε x,
      ((b x m : ℂ) * (1 : DirichletCharacter ℂ 1) (m : ZMod 1) -
        Thm2.delta (1 : DirichletCharacter ℂ 1) * v / Real.log (x ^ (11 / 20 + ε))) =
      ((b x m - v / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ) := by
    intro m _
    have hu : IsUnit ((m : ZMod 1)) := isUnit_of_subsingleton _
    rw [MulChar.one_apply hu]
    simp [Thm2.delta]
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_eq_abs] at key
  have key2 := (le_abs_self _).trans key
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at key2
  have hC : C0 * x ^ (11 / 20 + ε) * Real.log x ^ (-2 : ℝ) ≤
      max C0 (Real.exp 1) * x ^ (11 / 20 + ε) * Real.log x ^ (-2 : ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hY)
      (Real.rpow_nonneg (by linarith) _)
  have heq : v * ((rightInterval ε x).card : ℝ) / Real.log (x ^ (11 / 20 + ε)) =
      ((rightInterval ε x).card : ℝ) * (v / Real.log (x ^ (11 / 20 + ε))) := by ring
  rw [heq]
  linarith

/-- Obstruction, pages 3 and 53, with the error term at `A = 2`, of lower order than the
main term `2.2 * card / log Y`. If any family `b1` that majorises the two positive pieces
`upperG + upperJ` on the short interval from some point on has the distribution clause at the
short-weight density `ω (1 / c4) / c4 + upperDeletedIntegral ω ε`, then the number of
`Y ^ c1` rough integers of the short interval, counted by `upperG`, is at most
`2.2 * card / log Y + C * Y * (log x) ^ (-2)`. This is the conclusion of
`leaf_upper_short_majorant_exists` with the divisor bound dropped. -/
theorem upper_short_majorant_forces_rough_count_sq {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {b1 : ℝ → ℕ → ℝ}
    (hdist : Task308.ShortDistribution ε
      (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε) b1)
    (hmaj : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
      upperG ε (x ^ (11 / 20 + ε)) m + upperJ ε (x ^ (11 / 20 + ε)) m ≤ b1 x m) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∑ m ∈ rightInterval ε x, upperG ε (x ^ (11 / 20 + ε)) m ≤
        2.2 * ((rightInterval ε x).card : ℝ) / Real.log (x ^ (11 / 20 + ε)) +
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-2 : ℝ) := by
  obtain ⟨C0, hC0⟩ := short_distribution_total_le_sq hdist
  obtain ⟨X, hX⟩ := hmaj
  have hv := upper_density_bound hω hz hε.le hε8 (le_refl
    (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε))
  refine ⟨max (max C0 X) 1, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxC : C0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX : X ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
  have hlogY : 0 ≤ Real.log (x ^ (11 / 20 + ε)) := Real.log_nonneg hY1
  have h1 : ∑ m ∈ rightInterval ε x, upperG ε (x ^ (11 / 20 + ε)) m ≤
      ∑ m ∈ rightInterval ε x, b1 x m :=
    Finset.sum_le_sum fun m hm =>
      le_trans (le_add_of_nonneg_right (upperJ_nonneg' _ _ _)) (hX x hxX m hm)
  have h2 := hC0 x hxC
  have h3 : (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε) * ((rightInterval ε x).card : ℝ) /
          Real.log (x ^ (11 / 20 + ε)) ≤
      2.2 * ((rightInterval ε x).card : ℝ) / Real.log (x ^ (11 / 20 + ε)) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hv.le (Nat.cast_nonneg _)) hlogY
  have h4 : C0 * x ^ (11 / 20 + ε) * Real.log x ^ (-2 : ℝ) ≤
      max (max C0 X) 1 * x ^ (11 / 20 + ε) * Real.log x ^ (-2 : ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
        (by linarith))
      (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  linarith

/-- The `A = 2` obstruction for the unit statement `leaf_upper_short_majorant_distribution`: its
conclusion, the distribution clause for the masked two positive piece family, forces the same
bound on the rough count. -/
theorem upper_short_masked_distribution_forces_rough_count_sq {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hdist : Task308.ShortDistribution ε
      (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
        upperDeletedIntegral ω ε)
      (fun x m => if m ∈ rightInterval ε x then
        upperG ε (x ^ (11 / 20 + ε)) m + upperJ ε (x ^ (11 / 20 + ε)) m else 0)) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∑ m ∈ rightInterval ε x, upperG ε (x ^ (11 / 20 + ε)) m ≤
        2.2 * ((rightInterval ε x).card : ℝ) / Real.log (x ^ (11 / 20 + ε)) +
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-2 : ℝ) :=
  upper_short_majorant_forces_rough_count_sq hω hz hε hε8 hdist
    ⟨0, fun _ _ _ hm => le_of_eq (ite_eq_left hm).symm⟩

end LeanLab.BHP1997.DecompC165d
