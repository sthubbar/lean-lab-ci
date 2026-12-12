/-
P0088 pages 10 and 11. The Type I case on the range starting at Y to the
two thirds plus a positive power.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneLemma34Halves788
import LeanLab.KumchevLiu2007.SPLIT_leaf_case1_F2085

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.1 and page 11 display 42 in Case 1. On the range
of the relative block hypothesis, the lower power bound pays for the
diagonal. The logarithmic dyadic range fits on both clipped halves. -/
theorem type_one_case_window_F2085_clean (A : ℝ) (hA : 0 < A) :
    type_of% (F2085.leaf_lemma31_window_F2085 A hA) := by
  let B0 : ℝ := 2 * A + (2 ^ (2 * 5) : ℕ) + 1
  let C : ℝ := 54 + 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))
  refine ⟨B0, by dsimp [B0]; positivity, ?_⟩
  intro B hB ε hε hεhi η hη
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (A + 3) (7 / 72) 1 (by norm_num) zero_lt_one)
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (2 * B) (7 / 48) (1 / 4) (by norm_num) (by norm_num))
  refine ⟨C + C, max T (max U (Real.exp 2)), by dsimp [C]; positivity, ?_, ?_⟩
  · exact (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  intro X H hX hHlo hHhi α q a hcop hqlo hqhi hα j hj w hw hSupp
  let Y := windowY X ε
  have hXT := (le_max_left T _).trans hX
  have hXU := ((le_max_left U _).trans (le_max_right T _)).trans hX
  have hXe := ((le_max_right U (Real.exp 2)).trans (le_max_right T _)).trans hX
  have hX1 : 1 ≤ X := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans hXe
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  have hLX : 2 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hXe
  have hY : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith)
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hHmargin : Real.sqrt Y * Real.log X ^ (A + 3) ≤ H := by
    have hLog : Real.log X ^ (A + 3) ≤ X ^ (7 / 72 : ℝ) := by
      simpa only [one_mul] using hT X hXT
    have hExpo : (7 / 12 + ε / 2) * (1 / 2) + 7 / 72 ≤
        (7 / 12 + ε / 2) * (2 / 3 + η) := by
      nlinarith [mul_nonneg hε.le hη.le]
    calc
      _ ≤ Real.sqrt Y * X ^ (7 / 72 : ℝ) :=
        mul_le_mul_of_nonneg_left hLog (Real.sqrt_nonneg _)
      _ = X ^ ((7 / 12 + ε / 2) * (1 / 2) + 7 / 72) := by
        rw [Real.rpow_add hX0, Real.sqrt_eq_rpow]
        simp only [Y, windowY, Real.rpow_mul hX0.le]
      _ ≤ Y ^ (2 / 3 + η) := by
        simpa only [Y, windowY, ← Real.rpow_mul hX0.le] using
          Real.rpow_le_rpow_of_exponent_le hX1 hExpo
      _ ≤ _ := hHlo
  have hL0 : 0 < Real.log X := by linarith
  let P := Real.log X ^ B
  have hP : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hPcap : P * P ≤ (Y / 4) ^ (1 / 4 : ℝ) := by
    have hQuarter : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        _ = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    calc
      _ = Real.log X ^ (2 * B) := by
        rw [show (2 : ℝ) * B = B + B by ring, Real.rpow_add hL0]
      _ ≤ 1 / 4 * X ^ (7 / 48 : ℝ) := hU X hXU
      _ ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by
        refine mul_le_mul hQuarter ?_ (by positivity) (by positivity)
        rw [show Y = X ^ (7 / 12 + ε / 2) from rfl, ← Real.rpow_mul hX0.le]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = _ := by
        rw [show Y / 4 = (1 / 4 : ℝ) * Y by ring,
          Real.mul_rpow (show 0 ≤ (1 / 4 : ℝ) by norm_num) (show 0 ≤ Y by linarith)]
  have hM1 : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hMP : (2 : ℝ) ^ j ≤ (Y / 4) ^ (1 / 4 : ℝ) / P :=
    (le_div_iff₀ hP).2 ((mul_le_mul_of_nonneg_right hj hP.le).trans hPcap)
  have hq : 0 < q := by exact_mod_cast hP.trans hqlo
  have hdir := (display41_of_minor hq hqhi hα).le
  have hMup : (2 : ℝ) ^ j ≤ (Y / 2) ^ (1 / 4 : ℝ) / P :=
    hMP.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)) hP.le)
  have hleft := type_one_square_window_energy A B X Y (Y / 4) H α (2 ^ j) q a hA.le hB hLX
    hY hYX le_rfl hHmargin (hHhi.trans hYX) hM1 hMP hcop hqlo.le hqhi hdir w hw
  have hright := type_one_square_window_energy A B X Y (Y / 2) H α (2 ^ j) q a hA.le hB hLX
    hY hYX (by linarith) hHmargin (hHhi.trans hYX) hM1 hMup hcop hqlo.le hqhi hdir w hw
  have hwEq (n : ℕ) : (∑ r ∈ n.divisors, w r) = cofactorTypeIWeight (2 ^ j) w n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr hnot
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hr, hSupp r hne⟩)
  let f : ℕ → ℂ := fun n => cofactorTypeIWeight (2 ^ j) w n *
    fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have h1 := short_sum_sq_intervalIntegrable (squareWindow Y) f H (Y / 4) (Y / 2)
  have h2 := short_sum_sq_intervalIntegrable (squareWindow Y) f H (Y / 2) Y
  simp_rw [hwEq]
  change (∫ t in Y / 4..Y, ‖∑ n ∈ (squareWindow Y).filter
    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H), f n‖ ^ 2) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  unfold quadraticEnergy at hleft hright
  rw [show 2 * (Y / 4) = Y / 2 by ring] at hleft
  rw [show 2 * (Y / 2) = Y by ring] at hright
  exact (add_le_add hleft hright).trans_eq (by dsimp [C]; ring)

/-- P0088 page 11 display 42 in Case 1. The Möbius coefficients satisfy the
unit bound and have the needed dyadic support. -/
theorem lemma34_case_one_F2085_clean (A : ℝ) (hA : 0 < A) :
    type_of% (F2085.leaf_case1_F2085 A hA) := by
  obtain ⟨B0, hB0, h⟩ := type_one_case_window_F2085_clean A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' η hη => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε' η hη
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlow hup α q a hcop hq1 hq2 hdio z _ j hj
  simp only [F2085.case1_coeff_F2085 z j]
  exact k X H hX hlow hup α q a hcop hq1 hq2 hdio j hj _
    (fun r => (F2085.case1_coeff_bound_F2085 z j r).1)
    (fun r hr => (F2085.case1_coeff_bound_F2085 z j r).2 hr)

end LeanLab.KumchevLiu2007.BlockSplit628
