/-
P0088 pages 11 and 12 display 42 in the unit first factor case.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.UpperHalfLemma34Clean788
import LeanLab.KumchevLiu2007.TypeTwoExponentTwo788

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Filter LeanLab.KumchevLiu2007 Eq33RouteD Prep1122KLLemma31Cases
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 display 42 in Case 1 of Lemma 3.4 with the unit first
factor. The cutoff gives the logarithmic margin for the corrected Type I estimate. -/
theorem lemma34_case_one_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Prep1122KLLemma34Cases.case_one A hA) :=
  Prep1122KLLemma34Cases.case_one A hA

/-- P0088 page 11 display 42 in Case 2 of Lemma 3.4 with the unit first
factor. The two coefficients satisfy the divisor bound with exponent one. -/
theorem lemma34_case_two_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Prep1122KLLemma34Cases.case_two A hA) := by
  obtain ⟨B1, hB1, h⟩ := lemma32_divisor_exponent_le_two A 1 hA one_pos (by norm_num)
  refine ⟨B1, hB1, fun B hB => ?_⟩
  obtain ⟨C, x1, hC, hx1, k⟩ := h B hB
  refine ⟨C, max x1 3, hC, hx1.trans (le_max_left _ _), ?_⟩
  intro x y hx hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz D hDL hDU
  have hxa : x1 ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hPB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hL B
  have hk := k x y hxa hy1 hy2 α q a hcop hqP hqQ happ
    (fun m => if Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)
    (fun _ => 1)
    (fun m hm => mu_weight_bound z m hm)
    (fun k hk => by
      rw [norm_one, Real.rpow_one]
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩)
    D hDL hDU
  refine le_of_eq_of_le ?_ hk
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by linarith)] at ht
  simp only [mul_one]
  rw [integrand_eq hx0 hy2 ht.1 ht.2 (hPB.trans_le hDL)]

/-- P0088 pages 11 and 12 display 42 in Case 3 of Lemma 3.4 with the unit
first factor. Finite comparison removal gives a divisor bounded Type II
sum and costs twenty logarithmic powers. -/
theorem lemma34_case_three_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Prep1122KLLemma34Cases.case_three A hA) :=
  Prep1122KLLemma34Cases.case_three A hA

end LeanLab.KumchevLiu2007.BlockSplit628
