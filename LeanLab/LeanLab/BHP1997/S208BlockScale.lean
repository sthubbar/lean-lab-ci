import LeanLab.BHP1997.DecompC165dBase312

namespace LeanLab.BHP1997.DecompC165d

open DecompC165b Filter

/-- P0069 page 49, the Buchstab term with factors n, p and a sifted cofactor.
In the short prime block the cofactor has length at least the cube root of Y. -/
theorem s208_block_rough_cofactor_lower {ε x : ℝ} (hε : 0 ≤ ε) (hx : 1 ≤ x)
    {m n p : ℕ} (hm : m ∈ rightInterval ε x) (hn : n ∣ m) (hp : p ∣ m / n)
    (hnBound : (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))
    (hpBound : (p : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε) :
    (x ^ (11 / 20 + ε)) ^ (1 / 3 : ℝ) ≤ ((m / n / p : ℕ) : ℝ) := by
  let Y : ℝ := x ^ (11 / 20 + ε)
  have hY : 1 ≤ Y := Real.one_le_rpow hx (by linarith)
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hmY : Y < (m : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hm).1
  have hfactor : n * p * (m / n / p) = m := by
    rw [mul_assoc, Nat.mul_div_cancel' hp, Nat.mul_div_cancel' hn]
  have hfactor' : (n : ℝ) * (p : ℝ) * ((m / n / p : ℕ) : ℝ) = m := by
    exact_mod_cast hfactor
  have hnp : (n : ℝ) * (p : ℝ) ≤ Y ^ (2 / 3 : ℝ) := calc
    _ ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) * Y ^ upperC1 ε :=
      mul_le_mul hnBound hpBound (Nat.cast_nonneg p) (Real.rpow_nonneg hY0.le _)
    _ ≤ _ := by
      rw [← Real.rpow_add hY0]
      apply Real.rpow_le_rpow_of_exponent_le hY
      unfold upperC1
      norm_num
      linarith
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hY0 (2 / 3 : ℝ))
  calc
    Y ^ (2 / 3 : ℝ) * Y ^ (1 / 3 : ℝ) = Y := by
      rw [← Real.rpow_add hY0]
      norm_num
    _ ≤ (m : ℝ) := hmY.le
    _ ≤ _ := by
      rw [← hfactor']
      exact mul_le_mul_of_nonneg_right hnp (Nat.cast_nonneg _)

/-- P0069 pages 46 and 47, comparison with the two moment bounds in displays
5.11 and 5.12. Multiplying a trivial short-factor bound of size P by the
second-moment scale T plus Y over P cannot yield the negative logarithmic power
when P is at least the complementary power of Y. -/
theorem s208_single_factor_second_moment_scale_no_saving {θ φ p A : ℝ}
    (hθ : 0 ≤ θ) (hφp : φ ≤ p) (hA : 0 < A) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ T : ℝ, (x ^ θ) ^ (1 - φ) ≤ T →
      K * (x ^ θ) * Real.log x ^ (-A) <
        (x ^ θ) ^ p * (T + (x ^ θ) ^ (1 - p)) := by
  have hlim : Tendsto (fun x : ℝ => K * Real.log x ^ (-A)) atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop hA).comp Real.tendsto_log_atTop).const_mul K
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_order.mp hlim).2 1 zero_lt_one]
    with x hx hsmall
  intro T hT
  have hY : 1 ≤ x ^ θ := Real.one_le_rpow hx hθ
  have hY0 : 0 < x ^ θ := zero_lt_one.trans_le hY
  calc
    _ = (K * Real.log x ^ (-A)) * x ^ θ := by ring
    _ < 1 * x ^ θ := mul_lt_mul_of_pos_right hsmall hY0
    _ = (x ^ θ) ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
    _ ≤ (x ^ θ) ^ (p + (1 - φ)) :=
      Real.rpow_le_rpow_of_exponent_le hY (by linarith)
    _ = (x ^ θ) ^ p * (x ^ θ) ^ (1 - φ) := Real.rpow_add hY0 _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hT.trans (le_add_of_nonneg_right (Real.rpow_nonneg hY0.le _)))
        (Real.rpow_nonneg hY0.le _)

end LeanLab.BHP1997.DecompC165d
