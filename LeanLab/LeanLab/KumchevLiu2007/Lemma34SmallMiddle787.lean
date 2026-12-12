/-
Kumchev and Liu 2007, arXiv 0801.0130, page 11 display 42, Cases 1 and 2.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneEndpoint787
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_two
import LeanLab.KumchevLiu2007.SPLIT_lemma34_large_right

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Page 11 display 42, Case 1, with outer scale one. The rough cutoff
implies the stronger length hypothesis in the proved Type I estimate. -/
theorem case_one_energy_clean : type_of% @Prep1122KLLemma34Cases.case_one := by
  intro A hA
  obtain ⟨B₀, hB₀, h⟩ := upper_half_type_one_corrected_clean A hA
  refine ⟨B₀, hB₀, fun B hB => ?_⟩
  obtain ⟨C, x₀, hC, hx₀, h⟩ := h B hB
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * B) (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨C, max x₀ (max T 3), hC, hx₀.trans (le_max_left _ _), ?_⟩
  intro x y hx _hxy hyx α q a hcop hqL hqU happ z hz2 hz D hD hDP
  have hx3 : 3 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hxpos : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hxpos).2 (Real.exp_one_lt_three.le.trans hx3)
  have hL : 0 < Real.log x := zero_lt_one.trans_le hL1
  have hBpos := hB₀.trans_le hB
  have hP : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hL B
  have hP2 : Real.log x ^ (2 * B) = Real.log x ^ B * Real.log x ^ B := by
    rw [show 2 * B = B + B by ring, Real.rpow_add hL]
  have hmargin : Real.sqrt x * Real.log x ^ B ≤ y := by
    have hp : Real.log x ^ B ≤ Real.log x ^ (2 * B) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc
      _ ≤ Real.sqrt x * Real.log x ^ (2 * B) :=
        mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
      _ ≤ 2 * Real.sqrt x * Real.log x ^ (2 * B) := by
        nlinarith only [mul_nonneg (Real.sqrt_nonneg x) (Real.rpow_nonneg hL.le (2 * B))]
      _ ≤ y := Task768.lemma34_cutoff_forces_length (by linarith) hz2 hz
  have hDcap : D ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B := by
    have hb := hT x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _), one_mul] at hb
    apply (le_div_iff₀ hP).2
    exact (mul_le_mul_of_nonneg_right hDP hP.le).trans (hP2.symm.trans_le hb)
  let w (d : ℕ) : ℂ :=
    if Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z then
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0
  have hw (d : ℕ) : ‖w d‖ ≤ 1 := Eq33RouteD.LargeRight1122.moebius_coeff_norm_le z d
  have hb := h x y ((le_max_left _ _).trans hx) hmargin hyx α q a hcop hqL hqU happ w hw D hD hDcap
  refine (le_of_eq ?_).trans hb
  refine intervalIntegral.integral_congr fun t _ => congrArg (fun v : ℂ => ‖v‖ ^ (2 : ℕ)) ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Eq33RouteD.LargeRight1122.moebius_block_eq z D n]

/-- Page 11 display 42, Case 2, with outer scale one. Use the Möbius
coefficient on the first factor and the unit coefficient on the cofactor. -/
theorem case_two_energy_clean : type_of% @Prep1122KLLemma34Cases.case_two := by
  intro A hA
  obtain ⟨B₀, hB₀, h⟩ := lower_half_type_two A hA
  refine ⟨B₀, hB₀, fun B hB => ?_⟩
  obtain ⟨C, x₀, hC, hx₀, h⟩ := h B hB
  refine ⟨C, x₀, hC, by linarith, ?_⟩
  intro x y hx hxy hyx α q a hcop hqL hqU happ z _hz2 _hz D hDL hDU
  let w (d : ℕ) : ℂ :=
    if Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z then
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0
  have hw (d : ℕ) : ‖w d‖ ≤ 1 := Eq33RouteD.LargeRight1122.moebius_coeff_norm_le z d
  have hunit (k : ℕ) (hk : k ≠ 0) : ‖(1 : ℂ)‖ ≤ (k.divisors.card : ℝ) := by
    rw [norm_one]
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩
  have hb := h x y hx hxy hyx α q a hcop hqL hqU happ w (fun _ => 1) hw hunit D hDL hDU
  refine (le_of_eq ?_).trans hb
  refine intervalIntegral.integral_congr fun t _ => congrArg (fun v : ℂ => ‖v‖ ^ (2 : ℕ)) ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [mul_one]
  rw [Eq33RouteD.LargeRight1122.moebius_block_eq z D n]

end LeanLab.KumchevLiu2007.BlockSplit628
