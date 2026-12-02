/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_upper_half_square_case_three
import LeanLab.KumchevLiu2007.SPLIT_case3_removal_D
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 12, Case 3 of Lemma 3.4.
The finite square interval proof supplies the earlier large divisor
restriction removal at its exact sealed type. -/
theorem case_three_removal_core_clean762 :
    type_of% @Eq33RouteD.Case3RemovalD1123.leaf_case3_lemma33_removal_core := by
  refine ⟨16, ?_⟩
  intro B hB ε hε
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * B) (by linarith : 0 < ε / 4)).bound
      (by norm_num : (0 : ℝ) < 1))
  let X0 := max T (max 3 (Real.exp 3))
  have hX0 : 2 ≤ X0 := (by norm_num : (2 : ℝ) ≤ 3).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨X0, hX0, ?_⟩
  intro X H hX hHlo hHhi α z hz2 hz D _hD1 _hDlo _hHtop _hDhi
  have hX3 : 3 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX1 : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hL3 : 3 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hXpos).mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hX)
  have hL : 0 < Real.log X := by linarith
  let Y := windowY X ε
  let P := Real.log X ^ B
  let V := H / (Real.sqrt Y * P)
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hYlo : 0 ≤ Y / 2 := by positivity
  have hSqrtY := Real.sqrt_pos.mpr hY
  have hP : 1 < P := Real.one_lt_rpow (by linarith) hB
  have hP0 : 0 < P := by linarith
  have hfix := hT X ((le_max_left _ _).trans hX)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _),
    abs_of_pos (Real.rpow_pos_of_pos hXpos _), one_mul] at hfix
  have hP2 : P ^ 2 ≤ X ^ (ε / 4) := by
    dsimp only [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    simpa [mul_comm] using hfix
  have hmargin := lemma34_cutoff_margin hX1 hε hHlo hHhi
  have hz0 : 0 < z := by linarith
  have hPV : P * z ≤ V := by
    dsimp only [V]
    rw [le_div_iff₀ (mul_pos hSqrtY hP0)]
    calc
      _ = z * Real.sqrt Y * P ^ 2 := by ring
      _ ≤ windowY X ε ^ (1 / 6 + ε / 2) * Real.sqrt Y * X ^ (ε / 4) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg Y)) hP2
          (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hY.le _) (Real.sqrt_nonneg Y))
      _ ≤ H := by simpa [Y, Real.sqrt_eq_rpow] using hmargin
  let N := ⌊Real.sqrt Y⌋₊
  have hS : ∀ n ∈ squareWindow Y, n ≤ N := by
    intro n hn
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
  have hYhi : Y ≤ X := by
    have hεhi := written_range_epsilon_le hX1 hHlo hHhi
    dsimp [Y, windowY]
    simpa using Real.rpow_le_rpow_of_exponent_le hX1.le
      (show 7 / 12 + ε / 2 ≤ (1 : ℝ) by linarith)
  have hNx : ((N + 1 : ℕ) : ℝ) ≤ X := by
    have hSqrt : Real.sqrt X ≤ X - 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith [sq_nonneg (X - 3)]
    have hf := (Nat.floor_le (Real.sqrt_nonneg Y)).trans ((Real.sqrt_le_sqrt hYhi).trans hSqrt)
    push_cast
    dsimp only [N]
    linarith
  obtain ⟨J, hJX, hJL⟩ := dyadic_count hX3
  have hJ : N + 1 < 2 ^ J := by exact_mod_cast hNx.trans_lt hJX
  let χ (n : ℕ) : ℂ := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hEnds : Y / 2 ≤ Y := by linarith
  obtain ⟨w, v, hw, hsupp, hv, hE⟩ := upper_half_square_case_three (squareWindow Y) N J hS hJ
    (Y / 2) Y H hYlo hEnds χ P z D V hP hz0 hPV
  have hCard (d : ℕ) (hd : d ≠ 0) : (1 : ℝ) ≤ d.divisors.card := by
    exact_mod_cast (show 1 ≤ d.divisors.card from Finset.card_pos.mpr
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, hd⟩⟩)
  refine ⟨w, v, ?_, ?_, ?_⟩
  · intro d
    by_cases hd : d = 0
    · have hzero : w d = 0 := hsupp d (fun h =>
        (not_le_of_gt hP0) (by simpa [hd] using h.1))
      simp [hzero]
    · exact (hw d).trans (one_le_pow₀ (hCard d hd))
  · intro k
    by_cases hk : k = 0
    · simpa [hk] using hv k
    · exact (hv k).trans (by simpa using
        (pow_le_pow_right₀ (hCard k hk) (by norm_num : (1 : ℕ) ≤ 16)))
  have hCoeff : (fun n => ∑ e ∈ n.divisors, w e * v (n / e)) =
      fun n => ∑ e ∈ n.divisors.filter (fun e : ℕ => P ≤ (e : ℝ) ∧
        (e : ℝ) * Real.sqrt Y * P ≤ H), w e * v (n / e) := by
    funext n
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : P ≤ (e : ℝ) ∧ (e : ℝ) * Real.sqrt Y * P ≤ H
    · simp [he]
    · have he0 : w e = 0 := hsupp e (fun h => he ⟨h.1, by
        have hm := (lt_div_iff₀ (mul_pos hSqrtY hP0)).mp h.2
        linarith only [hm, show (e : ℝ) * (Real.sqrt Y * P) = e * Real.sqrt Y * P by ring]⟩)
      simp [he, he0]
  rw [hCoeff] at hE
  have hJ8 : (J : ℝ) ^ 8 ≤ Real.log X ^ (16 : ℝ) := by
    calc
      _ ≤ (Real.log X ^ 2) ^ 8 := by
        apply pow_le_pow_left₀ (Nat.cast_nonneg J)
        nlinarith only [hJL, mul_nonneg (show 0 ≤ Real.log X - 3 by linarith) hL.le]
      _ = _ := by rw [← pow_mul, ← Real.rpow_natCast]; norm_num
  have hNonneg : 0 ≤ ∫ t in Y / 2..Y,
      ‖∑ n ∈ (squareWindow Y).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
        (∑ e ∈ n.divisors.filter (fun e : ℕ => P ≤ (e : ℝ) ∧
          (e : ℝ) * Real.sqrt Y * P ≤ H), w e * v (n / e)) * χ n‖ ^ 2 :=
    intervalIntegral.integral_nonneg hEnds (fun _ _ => sq_nonneg _)
  exact hE.trans ((mul_le_mul_of_nonneg_right hJ8 hNonneg).trans
    (le_add_of_nonneg_right (Real.rpow_nonneg hL.le _)))

end LeanLab.KumchevLiu2007.BlockSplit628
