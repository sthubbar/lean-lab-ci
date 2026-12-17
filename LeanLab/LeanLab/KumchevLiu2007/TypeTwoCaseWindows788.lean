/-
P0088 pages 10 and 11. Type II on the middle dyadic range of display 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoLemma34Halves788
import LeanLab.KumchevLiu2007.SPLIT_leaf_case2_F2085
import LeanLab.KumchevLiu2007.SPLIT_leaf_case2_middle_D
import LeanLab.KumchevLiu2007.TypeCaseWindows857

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a Eq33RouteD Eq33RouteD.SplitB
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 display 42 in Case 2. Unit first coefficients and a
constant cofactor on the relative window follow from the clipped Type II bound. -/
theorem type_two_case_window_F2085_clean (A : ℝ) (hA : 0 < A) :
    type_of% (F2085.leaf_lemma32_window_F2085 A hA) := by
  exact type_two_case_window_F2085_core A hA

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
  exact type_two_case_window_middle_core A hA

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

end LeanLab.KumchevLiu2007.BlockSplit628
