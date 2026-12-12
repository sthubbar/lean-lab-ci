/-
P0088 pages 10 and 11. Type II on the middle dyadic range of display 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoLemma34Halves788
import LeanLab.KumchevLiu2007.SPLIT_leaf_case2_F2085
import LeanLab.KumchevLiu2007.SPLIT_leaf_case2_middle_D

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a Eq33RouteD Eq33RouteD.SplitB
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Restrict a supported first coefficient to its own dyadic interval. -/
private theorem type_two_supported_divisor_sum (R : ℝ) (c d : ℕ → ℂ)
    (hSupp : ∀ m, c m ≠ 0 → R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R) (n : ℕ) :
    (∑ m ∈ n.divisors, c m * d (n / m)) =
      ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
        c m * d (n / m) := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro m hm hnot
  have hz : c m = 0 := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hm, hSupp m hne⟩)
  rw [hz, zero_mul]

/-- P0088 page 11 display 42 in Case 2. Unit first coefficients and a
constant cofactor on the relative window follow from the clipped Type II bound. -/
theorem type_two_case_window_F2085_clean (A : ℝ) (hA : 0 < A) :
    type_of% (F2085.leaf_lemma32_window_F2085 A hA) := by
  obtain ⟨B0, C, hB0, hC, h⟩ := type_two_square_window_both 0 A hA
  refine ⟨B0, hB0, fun B hB ε hε hεhi η hη => ⟨C, Real.exp 3, hC, ?_, ?_⟩⟩
  · linarith [Real.add_one_le_exp (3 : ℝ)]
  intro X H hX hHlo hHhi α q a hcop hqlo hqhi hdir j hj hj' c hc hsupp
  let Y := windowY X ε
  have hX4 : 4 ≤ X := (by linarith [Real.add_one_le_exp (3 : ℝ)] : (4 : ℝ) ≤ Real.exp 3).trans hX
  have hX0 : 0 < X := by linarith
  have hLX : 3 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hX
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X)
        (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hH0 := (Real.rpow_nonneg (show 0 ≤ Y by linarith) (2 / 3 + η)).trans hHlo
  have hq : 0 < q := by exact_mod_cast (Real.rpow_pos_of_pos (by linarith : 0 < Real.log X) B).trans hqlo
  have hx := h B hB X Y H α (2 ^ j) hX4 hLX hY hYX hH0 (hHhi.trans hYX) q a hcop
    hqlo.le hqhi (display41_of_minor hq hqhi hdir).le hj.le hj' c (fun _ => 1)
      (fun n _ => by simpa using hc n) (fun n _ => by simp)
  simp_rw [← type_two_supported_divisor_sum (2 ^ j) c (fun _ => 1) hsupp] at hx
  simpa only [quadraticEnergy, mul_one] using hx

/-- P0088 page 11 display 42 in Case 2 on the same relative length range.
The Möbius coefficients are unit bounded and supported on one dyadic interval. -/
theorem lemma34_case_two_F2085_clean (A : ℝ) (hA : 0 < A) :
    type_of% (F2085.leaf_case2_F2085 A hA) := by
  obtain ⟨B0, hB0, h⟩ := type_two_case_window_F2085_clean A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' η hη => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε' η hη
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlow hup α q a hcop hq1 hq2 hdio z _ j hj hj'
  simp only [F2085.case2_coeff_F2085 z j]
  exact k X H hX hlow hup α q a hcop hq1 hq2 hdio j hj hj' _
    (fun r => (F2085.case2_coeff_bound_F2085 z j r).1)
    (fun r hr => (F2085.case2_coeff_bound_F2085 z j r).2 hr)


/-- P0088 page 11 display 42 in Case 2 with a prime convolution. Both
coefficients have the first divisor power bound on the two clipped halves. -/
theorem type_two_case_window_middle_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Eq33RouteD.SplitB.leaf_lemma32_window A hA) := by
  obtain ⟨B0, C, hB0, hC, h⟩ := type_two_square_window_both 1 A hA
  refine ⟨B0, hB0, fun B hB ε hε => ⟨C, Real.exp 3, hC, ?_, ?_⟩⟩
  · linarith [Real.add_one_le_exp (3 : ℝ)]
  intro X H hX hHlo hHhi α q a hcop hqlo hqhi hdir j hj hj' c d hc hsupp hd
  let Y := windowY X ε
  have hX4 : 4 ≤ X := (by linarith [Real.add_one_le_exp (3 : ℝ)] : (4 : ℝ) ≤ Real.exp 3).trans hX
  have hX0 : 0 < X := by linarith
  have hLX : 3 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hX
  have hεhi := written_range_epsilon_le (by linarith [hX4]) hHlo hHhi
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X)
        (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hH0 := (Real.rpow_nonneg hX0.le (7 / 18 + ε)).trans hHlo
  have hHX : H ≤ X := by
    refine hHhi.trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X) (show 1 - ε ≤ 1 by linarith)
  have hq : 0 < q := by exact_mod_cast (Real.rpow_pos_of_pos (by linarith : 0 < Real.log X) B).trans hqlo
  have hjCap : (2 : ℝ) ^ j ≤ H / Real.sqrt Y / Real.log X ^ B := by
    rwa [div_div]
  simp_rw [type_two_supported_divisor_sum (2 ^ j) c d hsupp]
  exact h B hB X Y H α (2 ^ j) hX4 hLX hY hYX hH0 hHX q a hcop hqlo.le hqhi
      (display41_of_minor hq hqhi hdir).le hj.le hjCap c d
        (fun n _ => by simpa only [pow_one] using hc n)
        (fun n _ => by simpa only [pow_one] using hd n)

/-- P0088 page 11 display 42 in Case 2 of the second sum in display 52.
The prime divisor convolution has the divisor bounds of the clipped estimate. -/
theorem lemma34_case_two_middle_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Eq33RouteD.SplitB.leaf_case2_middle_D_split A hA) := by
  obtain ⟨B0, hB0, h⟩ := type_two_case_window_middle_clean A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHX α q a hcop hqP hqQ hclose M hM j hj1 hj2
  have hY0 : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos (by linarith) _
  set Z : ℝ := windowY X ε ^ (1 / 6 + ε / 2) with hZ
  set W : ℝ := windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) with hWdef
  obtain ⟨hc1, hc2, hb⟩ := leaf_case2_coeff_bound Z W M j
  refine Eq.trans_le ?_ (k X H hX hH hHX α q a hcop hqP hqQ hclose j hj1 hj2
    (fun d : ℕ => if (∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < Z) ∧
          (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j
        then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0)
    (fun k : ℕ => ((k.divisors.filter (fun p : ℕ => p.Prime ∧
        Z ≤ (p : ℝ) ∧ (p : ℝ) < W ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M)).card : ℂ))
    hc1 hc2 hb)
  congr 1
  funext t
  congr 2
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmw := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
  have hsq0 : 0 < Real.sqrt (windowY X ε) := Real.sqrt_pos.mpr hY0
  have hm0r : (0 : ℝ) < m := lt_of_lt_of_le (half_pos hsq0) hmw.1
  have hm0 : 0 < m := by exact_mod_cast hm0r
  rw [leaf_case2_convolution Z W M j m hm0]

#print axioms type_two_supported_divisor_sum

end LeanLab.KumchevLiu2007.BlockSplit628
