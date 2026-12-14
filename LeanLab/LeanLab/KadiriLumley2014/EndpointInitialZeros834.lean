/-
P0059 arXiv 1407.7902v1, page 4 display 2.19, page 8 display 2.52,
page 9 display 2.64 and page 13 Table 2.
The certified zeros through height 200 supply the first part of the endpoint sum.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.Backlund200834
import LeanLab.KadiriLumley2014.EndpointZeroCertificate834

namespace LeanLab.KadiriLumley2014.Task834

open Finset Task64 Task92 Task259 Task399

open private StripZero squareRootLowerQ row_certificate_facts row_endpoint_bounds
  from LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget
open private no_strip_zero_at_200 from LeanLab.KadiriLumley2014.Backlund200834

/-- Page 5 Theorem 2.4 and page 6 display 2.29.
The inclusive count at height 200 equals the strict count of 79. -/
theorem inclusive_count_200_eq : inclusiveCount 200 = 79 := by
  classical
  have heq : inclusiveCount 200 = zeroCount 200 := by
    unfold inclusiveCount zeroCount positiveZeroSum
    apply tsum_congr
    intro z
    have hne : (z : ℂ).im ≠ 200 :=
      fun he => no_strip_zero_at_200 z.2.2.1 z.2.2.2 he z.2.1
    have he : (z : ℂ).im ≤ 200 ↔ (z : ℂ).im < 200 :=
      ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
    simp only [he]
  exact heq.trans low_zero_data_through_200.2.1

/-- Page 4 display 2.19, page 8 display 2.52 and page 13 Table 2.
The summands through absolute height 200 cost at most one five-millionth. -/
theorem endpoint_initial_zero_sum_le {r : PrintedRow} (hr : r ∈ tableTwo)
    (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 200),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 1 / 5000000 := by
  classical
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hδmax : (r.deltaQ : ℝ) ≤ 0.0001 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (table_small_steps r hr).2.1
    norm_num at h ⊢
    exact h
  have hC : (10 ^ 9 : ℝ) ≤ (squareRootLowerQ r : ℝ) := by
    exact_mod_cast (row_certificate_facts r hr).1
  have hX : rowEndpointX r ^ (-(1 / 2) : ℝ) ≤ 1 / 10 ^ 9 := by
    rw [Real.rpow_neg (row_endpoint_pos hr).2.le, ← Real.sqrt_eq_rpow, one_div]
    exact inv_anti₀ (by norm_num) (hC.trans (Real.le_sqrt_of_sq_le (row_endpoint_bounds hr).2.2.2))
  have hG (ρ : StripZero) (hρ : (ρ : ℂ).re = 1 / 2) :
      ‖smoothingG r.m r.deltaQ r.uQ ρ‖ ≤ (1.00005 : ℝ) := by
    refine (smoothingG_norm_half r.m hδ.le hu hρ).trans ?_
    have hE : 1 ≤ Real.exp ((r.uQ : ℝ) / 2) := Real.one_le_exp (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  let c : ℝ := 1.00005 / 10 ^ 9
  have hcount (w : Finset StripZero)
      (hw : ∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ 200) :
      ∑ ρ ∈ w, zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ c * 79 := by
    let F := fun ρ : StripZero =>
      if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        (if (ρ : ℂ).im ≤ 200 then 1 else 0) else 0
    have hF : Summable F := inclusiveCount_summable 200
    have hsum : ∑ ρ ∈ w, F ρ ≤ 79 :=
      (hF.sum_le_tsum w (fun ρ _ => by dsimp [F]; split_ifs <;> positivity)).trans_eq
        inclusive_count_200_eq
    calc
      _ ≤ ∑ ρ ∈ w, c * F ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have hh := hw ρ hρ
        have hre := verified_height_through_200 ρ ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le hh.1.le hh.2
        have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
        simp only [zeroSummand, F, hh.1, hh.2, ite_true, mul_one, hre, hexp]
        calc
          _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * 1.00005 * (1 / 10 ^ 9) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hG ρ hre) (by positivity)) hX
              (Real.rpow_nonneg (row_endpoint_pos hr).2.le _) (by positivity)
          _ = _ := by dsimp [c]; ring
      _ = c * ∑ ρ ∈ w, F ρ := by rw [Finset.mul_sum]
      _ ≤ c * 79 := mul_le_mul_of_nonneg_left hsum (by dsimp [c]; positivity)
  calc
    _ ≤ 2 * (c * 79) := sum_abs_ordinate_le (· ≤ 200) s _ (zeroSummand_conj hδ.le) hcount
    _ ≤ _ := by norm_num [c]

/-- Page 4 display 2.19 and page 9 display 2.64.
CONDITIONAL ON a bound for the remaining endpoint sum above height 200. -/
theorem endpoint_zero_sum_le_of_tail_above_200 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hTail : ∀ s : Finset StripZero,
      ∑ ρ ∈ s.filter (fun ρ => 200 < |ρ.1.im|), zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
        1 + (r.deltaQ : ℝ) / 2 - (endpointCostQ r : ℝ) - 1 / 10000 - 1 / 5000000) :
    Summable (zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r)) ∧
      zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
        1 + (r.deltaQ : ℝ) / 2 - (endpointCostQ r : ℝ) - 1 / 10000 := by
  classical
  have hFinite (s : Finset StripZero) :
      ∑ ρ ∈ s, zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
        1 + (r.deltaQ : ℝ) / 2 - (endpointCostQ r : ℝ) - 1 / 10000 := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => |ρ.1.im| ≤ (200 : ℝ))]
    have hTop := hTail s
    simp only [not_le]
    linarith [add_le_add (endpoint_initial_zero_sum_le hr s) hTop]
  have hSummable := summable_of_sum_le
    (zeroSummand_nonneg r.m r.deltaQ r.uQ (row_endpoint_pos hr).2.le) hFinite
  exact ⟨hSummable, hSummable.tsum_le_of_sum_le hFinite⟩

/-- Page 4 display 2.19, page 9 display 2.64 and page 13 Table 2.
CONDITIONAL ON the rest of the published height verification, the reflected
strip bound in the intermediate band, and the Rosser count above 200. -/
theorem endpoint_zero_sum_of_inputs_above_200 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hHeight : ∀ z : ℂ, riemannZeta z = 0 → 0 ≤ z.re → z.re ≤ 1 →
      200 < z.im → z.im ≤ 30610000000 → z.re = 1 / 2)
    (hBand : ∀ ρ : StripZero, (30610000000 : ℝ) < |ρ.1.im| →
      |ρ.1.im| ≤ 91830000000 → (1 / 144 : ℝ) ≤ ρ.1.re ∧ ρ.1.re ≤ 1 - 1 / 144)
    (hCount : ∀ T : ℝ, 200 < T → |zeroCount T - countMain T| ≤ countRemainder T) :
    Summable (zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r)) ∧
      zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
        1 + (r.deltaQ : ℝ) / 2 - (endpointCostQ r : ℝ) - 1 / 10000 := by
  refine endpoint_zero_sum_of_reflected_band hr ?_ hBand (rosserCountBound_of_above_200 hCount)
  intro z hz hre hlo hhi ht
  rcases le_or_gt z.im 200 with h | h
  · exact verified_height_through_200 z hz hre hlo hhi h
  · exact hHeight z hz hre hlo h ht

end LeanLab.KadiriLumley2014.Task834
