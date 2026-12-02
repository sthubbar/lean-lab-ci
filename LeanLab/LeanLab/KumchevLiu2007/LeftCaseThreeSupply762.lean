/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_upper_half_square_case_three
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import LeanLab.KumchevLiu2007.Lemma34Case3Split
import LeanLab.KumchevLiu2007.SPLIT_lemma34_case3_core

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 12, Case 3 of Lemma 3.4.
The finite restriction removal supplies the exact earlier left window
statement. The coefficient pair is uniform in the integration variable. -/
theorem case_three_removal_left_clean762 :
    type_of% @Eq33RouteD.leaf_case3_lemma33_reduction := by
  refine ⟨16, by norm_num, 1, ?_⟩
  intro B hB ε hε
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * B) (by linarith : 0 < ε / 4)).bound
      (by norm_num : (0 : ℝ) < 1))
  let X0 := max T (max 3 (Real.exp 3))
  have hX0 : 2 ≤ X0 := (by norm_num : (2 : ℝ) ≤ 3).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨1, X0, by norm_num, hX0, ?_⟩
  intro X H hX hHlo hHhi α _q _a _hcop _hPlo _hPhi _hclose z hz2 hz j hj
  have hX3 : 3 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX1 : 1 < X := by linarith
  have hXpos : 0 < X := by linarith
  have hL3 : 3 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hXpos).mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hX)
  have hL : 0 < Real.log X := by linarith
  let Y := windowY X ε
  let P := Real.log X ^ B
  let D : ℝ := 2 ^ j
  let V := H / Real.sqrt (Y / 4) / P
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hYlo : 0 ≤ Y / 4 := by positivity
  have hroot := Real.sqrt_pos.mpr (by positivity : 0 < Y / 4)
  have hroot_le : Real.sqrt (Y / 4) ≤ Real.sqrt Y := Real.sqrt_le_sqrt (by linarith)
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
    rw [le_div_iff₀ hP0, le_div_iff₀ hroot]
    calc
      _ ≤ z * Real.sqrt Y * P ^ 2 := by
        calc
          _ = z * P ^ 2 * Real.sqrt (Y / 4) := by ring
          _ ≤ z * P ^ 2 * Real.sqrt Y :=
            mul_le_mul_of_nonneg_left hroot_le (by positivity)
          _ = _ := by ring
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
  have hEnds : Y / 4 ≤ Y / 2 := by linarith
  obtain ⟨w, v, hw, hsupp, hv, hE⟩ := upper_half_square_case_three (squareWindow Y) N J hS hJ
    (Y / 4) (Y / 2) H hYlo hEnds χ P z D V hP hz0 hPV
  refine ⟨w, v, hw, fun k => by simpa using hv k, ?_⟩
  have hV : 1 < V := by
    have := mul_lt_mul_of_pos_left (show 1 < z by linarith) hP0
    rw [mul_one] at this
    exact hP.trans (this.trans_le hPV)
  have hCoeff (n : ℕ) :
      (∑ e ∈ n.divisors, w e * v (n / e)) =
      ∑ e ∈ n.divisors.filter (fun e : ℕ => P ≤ (e : ℝ) ∧ (e : ℝ) ≤ V),
        w e * v (n / e) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : P ≤ (e : ℝ) ∧ (e : ℝ) ≤ V
    · simp [he]
    · have he0 : w e = 0 := hsupp e (fun h => he ⟨h.1, h.2.le⟩)
      simp [he, he0]
  have hFactor (n : ℕ) :
      (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
        if (Squarefree e ∧ Squarefree f ∧
            (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
            (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
            D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
            (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
        then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ)
        else 0) =
      ∑ d ∈ (n.divisors.filter (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
        (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [← Case3Core1122.moebius_block_case3_factor z V D hV (le_of_lt hj) n hn.ne']
    simp only [Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : Squarefree d
    · simp [hd]
    · simp [hd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
  let E (a : ℕ → ℂ) :=
    ∫ t in Y / 4..Y / 2,
      ‖∑ n ∈ (squareWindow Y).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H), a n * χ n‖ ^ 2
  change E _ ≤ (J : ℝ) ^ 8 * E _ at hE
  rw [funext hFactor, funext hCoeff] at hE
  have hJ8 : (J : ℝ) ^ 8 ≤ Real.log X ^ (16 : ℝ) := by
    calc
      _ ≤ (Real.log X ^ 2) ^ 8 := by
        apply pow_le_pow_left₀ (Nat.cast_nonneg J)
        nlinarith only [hJL, mul_nonneg (show 0 ≤ Real.log X - 3 by linarith) hL.le]
      _ = _ := by rw [← pow_mul, ← Real.rpow_natCast]; norm_num
  have hNonneg : ∀ a, 0 ≤ E a := fun a => intervalIntegral.integral_nonneg hEnds
    (fun _ _ => sq_nonneg _)
  have hH0 : 0 ≤ H := (Real.rpow_nonneg hXpos.le _).trans hHlo
  exact hE.trans ((mul_le_mul_of_nonneg_right hJ8 (hNonneg _)).trans
    (by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH0)
        (Real.rpow_nonneg hL.le _)))

end LeanLab.KumchevLiu2007.BlockSplit628
