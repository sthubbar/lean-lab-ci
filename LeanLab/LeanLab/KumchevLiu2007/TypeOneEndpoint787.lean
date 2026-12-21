/-
Kumchev and Liu 2007, arXiv 0801.0130, page 10 Lemma 3.1 and display 41.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma31Endpoint768
import LeanLab.KumchevLiu2007.SPLIT_type_one_window_lower
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_one
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_one_corrected
import LeanLab.KumchevLiu2007.SPLIT_cofactor_typeI628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- QUESTION. P0088 page 10, Lemma 3.1 and display 41. The exact unit weight
estimate is false at the square root length. The rational denominator is n,
the length is four n squared and the first dyadic scale is one. -/
theorem upper_half_type_one_false : ¬ (type_of% @upper_half_type_one) := by
  intro bad
  obtain ⟨B, _, h⟩ := bad 1 zero_lt_one
  obtain ⟨C, x0, hC, hx0, h⟩ := h B le_rfl
  obtain ⟨n, hn, hpar⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max x0 100))).and (Task768.endpoint_rational_parameters B (6 * C))).exists
  let y := 4 * (n : ℝ) ^ 2
  let x := y ^ 2
  obtain ⟨hlog, hqlo, hqhi, hM⟩ := hpar
  have hn100 : (100 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hy1 : 1 ≤ y := (by norm_num : (1 : ℝ) ≤ 4 * 1).trans
    (mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : (1 : ℝ) ≤ n)) (by norm_num))
  have hyx : y ≤ x := by
    rw [show x = y * y from pow_two _]
    exact le_mul_of_one_le_right (by linarith) hy1
  have hny : (n : ℝ) ≤ y := by
    change (n : ℝ) ≤ 4 * (n : ℝ) ^ 2
    nlinarith [mul_nonneg hnpos.le (show 0 ≤ 4 * (n : ℝ) - 1 by linarith)]
  have hx100 : 100 ≤ x := hn100.trans (hny.trans hyx)
  have hx0' : x0 ≤ x := ((le_max_left _ _).trans hn).trans (hny.trans hyx)
  have hroot : Real.sqrt x = y := Real.sqrt_sq (by linarith)
  let α : ℝ := 1 / (n : ℝ)
  have happ : |α - (1 : ℤ) / (n : ℝ)| < 1 / (n : ℝ) ^ 2 := by
    simp only [α, Int.cast_one, sub_self, abs_zero]
    positivity
  have hbound := h x y hx0' hroot.le hyx α n 1 isCoprime_one_left hqlo hqhi happ
    (fun _ => 1) (fun _ => by simp) 1 le_rfl hM
  rw [← hroot, Real.rpow_one, Real.sq_sqrt (by linarith : 0 ≤ x)] at hbound
  have hbad : x / 6 ≤ C * x / Real.log x := (type_one_window_lower x hx100 α).trans hbound
  have hlog' : 6 * C < Real.log x := hlog
  rw [le_div_iff₀ (by linarith : 0 < Real.log x)] at hbad
  have hstrict : C * x < (x / 6) * Real.log x := by
    calc
      C * x = (x / 6) * (6 * C) := by ring
      _ < _ := mul_lt_mul_of_pos_left hlog' (by linarith)
  exact hstrict.not_ge hbad

/-- P0088 page 10, Lemma 3.1 in the length range used in page 11, Case 1.
The proved divisor-coefficient estimate implies the exact corrected unit
weight statement. The value of the coefficient at zero is unused. -/
theorem upper_half_type_one_corrected_clean_dup : type_of% @upper_half_type_one_corrected := by
  intro A hA
  obtain ⟨B0, hB0, h⟩ := cofactor_typeI628 A hA
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, x0, hC, hx0, ?_⟩
  intro x y hx hxy hyx α q a hcop hqlo hqhi hα w hw M hM hMV
  let c (n : ℕ) := if n = 0 then 0 else w n
  have hc (n : ℕ) : ‖c n‖ ≤ (n.divisors.card : ℝ) := by
    by_cases hn : n = 0
    · simp [c, hn]
    · have hcard : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
      simpa only [c, ite_eq_right hn] using (hw n).trans hcard
  refine (le_of_eq ?_).trans (h x y hx hxy hyx α q a hcop hqlo hqhi hα M hM hMV c hc)
  unfold quadraticEnergy
  refine intervalIntegral.integral_congr fun t _ => ?_
  apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  simp [c, (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne']

end LeanLab.KumchevLiu2007.BlockSplit628
