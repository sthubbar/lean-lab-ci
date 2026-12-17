/-
P0088 pages 10 and 11. Type II estimates on the middle dyadic range.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoLemma34Halves788

namespace LeanLab.KumchevLiu2007.BlockSplit628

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

end LeanLab.KumchevLiu2007.BlockSplit628

namespace LeanLab.KumchevLiu2007.F2085

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.2. Unit cofactor on the relative window. -/
theorem leaf_lemma32_window_F2085 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ j : ℕ, Real.log X ^ B < (2 : ℝ) ^ j →
        (2 : ℝ) ^ j ≤ H / Real.sqrt (windowY X ε) / Real.log X ^ B →
        ∀ b : ℕ → ℂ, (∀ r : ℕ, ‖b r‖ ≤ 1) →
        (∀ r : ℕ, b r ≠ 0 → (2 : ℝ) ^ j ≤ (r : ℝ) ∧ (r : ℝ) < 2 * 2 ^ j) →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ r ∈ m.divisors, b r) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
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
    hqlo.le hqhi (Eq33RouteD.display41_of_minor hq hqhi hdir).le hj.le hj' c (fun _ => 1)
      (fun n _ => by simpa using hc n) (fun n _ => by simp)
  simp_rw [← type_two_supported_divisor_sum (2 ^ j) c (fun _ => 1) hsupp] at hx
  simpa only [quadraticEnergy, mul_one] using hx

end LeanLab.KumchevLiu2007.F2085

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SplitB

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.2. Both coefficients have the first divisor power bound. -/
theorem leaf_lemma32_window (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ j : ℕ, Real.log X ^ B < (2 : ℝ) ^ j →
        (2 : ℝ) ^ j ≤ H / (Real.sqrt (windowY X ε) * Real.log X ^ B) →
        ∀ c b : ℕ → ℂ, (∀ d : ℕ, ‖c d‖ ≤ (d.divisors.card : ℝ)) →
        (∀ d : ℕ, c d ≠ 0 → (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j) →
        (∀ k : ℕ, ‖b k‖ ≤ (k.divisors.card : ℝ)) →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors, c d * b (m / d)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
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

end LeanLab.KumchevLiu2007.Eq33RouteD.SplitB
