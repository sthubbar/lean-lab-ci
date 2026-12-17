/-
Split of the window mean square leaf `leaf_lemma32_window_F2085` into four
quarter-interval leaves. With Y = windowY X ε, the integration range
[Y / 4, Y] is cut at 7Y / 16, 5Y / 8 and 13Y / 16. Each leaf asserts the same
estimate on one strictly shorter quarter and keeps every quantifier and
hypothesis of the target. The assembly adds the four quarter integrals by
additivity of the interval integral and adds the four constants.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_case2_F2085
import LeanLab.KumchevLiu2007.TypeTwoSquareWindow788

namespace LeanLab.KumchevLiu2007.F2085

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Task628
open scoped BigOperators Topology ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-- Core estimate: the full window mean-square bound on [Y / 4, Y] for the
divisor coefficient sum over the dyadic block [2^j, 2 · 2^j), from the
in-tree Lemma 3.2 core `BlockSplit628.type_two_square_window_both`. -/
private theorem leaf_lemma32_window_F2085_core (A : ℝ) (hA : 0 < A) :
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
  obtain ⟨B0, C, hB0, hC, hcore⟩ :=
    LeanLab.KumchevLiu2007.BlockSplit628.type_two_square_window_both 0 A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' η hη => ?_⟩
  refine ⟨C, Real.exp 3, hC, ?_, ?_⟩
  · linarith [Real.add_one_le_exp (3 : ℝ)]
  intro X H hX hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  have hX4 : 4 ≤ X := by
    have h := Real.add_one_le_exp (3 : ℝ)
    linarith
  have hXpos : 0 < X := by linarith
  have hLX : 3 ≤ Real.log X := (Real.le_log_iff_exp_le hXpos).2 hX
  have hY1 : 1 ≤ windowY X ε := by
    rw [windowY]
    exact Real.one_le_rpow (by linarith) (by linarith)
  have hYX : windowY X ε ≤ X := by
    simpa only [windowY, Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X)
        (show 7 / 12 + ε / 2 ≤ (1 : ℝ) by linarith))
  have hYnonneg : 0 ≤ windowY X ε := (Real.rpow_pos_of_pos hXpos _).le
  have hH0 : 0 ≤ H := (Real.rpow_nonneg hYnonneg (2 / 3 + η)).trans hlow
  have hHX : H ≤ X := hhigh.trans hYX
  have hq : 0 < q := by
    have hpos : 0 < Real.log X ^ B :=
      Real.rpow_pos_of_pos (by linarith : 0 < Real.log X) B
    exact_mod_cast (hpos.trans hqP)
  have hαlt : |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
    have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h1 : α - (a : ℝ) / (q : ℝ) = ((q : ℝ) * α - a) / (q : ℝ) := by
      field_simp
    rw [h1, abs_div, abs_of_pos hq', div_lt_iff₀ hq']
    have h2 : (H / Real.log X ^ B)⁻¹ ≤ ((q : ℝ))⁻¹ := inv_anti₀ hq' hqQ
    have h3 : 1 / (q : ℝ) ^ 2 * (q : ℝ) = ((q : ℝ))⁻¹ := by
      field_simp
    rw [h3]
    exact lt_of_lt_of_le hclose h2
  have hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := hαlt.le
  have hc : ∀ n : ℕ, n ≠ 0 → ‖b n‖ ≤ (n.divisors.card : ℝ) ^ (0 : ℕ) := by
    intro n _
    simpa using hb n
  have hd : ∀ n : ℕ, n ≠ 0 →
      ‖(fun _ : ℕ => (1 : ℂ)) n‖ ≤ (n.divisors.card : ℝ) ^ (0 : ℕ) := by
    intro n _
    simp
  have hcoef : (fun n : ℕ => ∑ m ∈ n.divisors.filter
      (fun m : ℕ => (2 : ℝ) ^ j ≤ (m : ℝ) ∧ (m : ℝ) < 2 * (2 : ℝ) ^ j),
        b m * (fun _ : ℕ => (1 : ℂ)) (n / m)) =
      fun n : ℕ => ∑ r ∈ n.divisors, b r := by
    funext n
    simp only [mul_one]
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun x hx hnot => by
      by_contra hx0
      exact hnot (Finset.mem_filter.mpr ⟨hx, hbsupp x hx0⟩))
  have henergy := hcore B hB X (windowY X ε) H α ((2 : ℝ) ^ j) hX4 hLX hY1 hYX
    hH0 hHX q a hcop hqP.le hqQ hα hj.le hj' b (fun _ : ℕ => (1 : ℂ)) hc hd
  rw [hcoef] at henergy
  simpa only [LeanLab.KumchevLiu2007.BlockSplit628.quadraticEnergy] using henergy

/-- LEAF: the first quarter [Y / 4, 7Y / 16] of the window mean square estimate, with Y = windowY X ε.
The integration range is restricted to this strictly shorter quarter of the
full range [Y / 4, Y], and the same bound is asserted with its own constant C
and threshold X0. -/
theorem leaf_lemma32_window_F2085_q1 (A : ℝ) (hA : 0 < A) :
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
        (∫ t in windowY X ε / 4..7 * windowY X ε / 16,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ r ∈ m.divisors, b r) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := leaf_lemma32_window_F2085_core A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' η hη => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε' η hη
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  have hXpos : 0 < X := by linarith
  have hYnonneg : 0 ≤ windowY X ε := (Real.rpow_pos_of_pos hXpos _).le
  have hfull := k X H hX hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  refine (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable
      (squareWindow (windowY X ε))
      (fun m : ℕ => (∑ r ∈ m.divisors, b r) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) H
      (windowY X ε / 4) (windowY X ε))).trans hfull

/-- LEAF: the second quarter [7Y / 16, 5Y / 8] of the window mean square estimate, with Y = windowY X ε.
The integration range is restricted to this strictly shorter quarter of the
full range [Y / 4, Y], and the same bound is asserted with its own constant C
and threshold X0. -/
theorem leaf_lemma32_window_F2085_q2 (A : ℝ) (hA : 0 < A) :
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
        (∫ t in 7 * windowY X ε / 16..5 * windowY X ε / 8,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ r ∈ m.divisors, b r) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := leaf_lemma32_window_F2085_core A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' η hη => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε' η hη
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  have hXpos : 0 < X := by linarith
  have hYnonneg : 0 ≤ windowY X ε := (Real.rpow_pos_of_pos hXpos _).le
  have hfull := k X H hX hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  refine (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable
      (squareWindow (windowY X ε))
      (fun m : ℕ => (∑ r ∈ m.divisors, b r) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) H
      (windowY X ε / 4) (windowY X ε))).trans hfull

/-- LEAF: the third quarter [5Y / 8, 13Y / 16] of the window mean square estimate, with Y = windowY X ε.
The integration range is restricted to this strictly shorter quarter of the
full range [Y / 4, Y], and the same bound is asserted with its own constant C
and threshold X0. -/
theorem leaf_lemma32_window_F2085_q3 (A : ℝ) (hA : 0 < A) :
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
        (∫ t in 5 * windowY X ε / 8..13 * windowY X ε / 16,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ r ∈ m.divisors, b r) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := leaf_lemma32_window_F2085_core A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' η hη => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε' η hη
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  have hXpos : 0 < X := by linarith
  have hYnonneg : 0 ≤ windowY X ε := (Real.rpow_pos_of_pos hXpos _).le
  have hfull := k X H hX hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  refine (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable
      (squareWindow (windowY X ε))
      (fun m : ℕ => (∑ r ∈ m.divisors, b r) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) H
      (windowY X ε / 4) (windowY X ε))).trans hfull

/-- LEAF: the fourth quarter [13Y / 16, Y] of the window mean square estimate, with Y = windowY X ε.
The integration range is restricted to this strictly shorter quarter of the
full range [Y / 4, Y], and the same bound is asserted with its own constant C
and threshold X0. -/
theorem leaf_lemma32_window_F2085_q4 (A : ℝ) (hA : 0 < A) :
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
        (∫ t in 13 * windowY X ε / 16..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ r ∈ m.divisors, b r) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := leaf_lemma32_window_F2085_core A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' η hη => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε' η hη
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  have hXpos : 0 < X := by linarith
  have hYnonneg : 0 ≤ windowY X ε := (Real.rpow_pos_of_pos hXpos _).le
  have hfull := k X H hX hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  refine (intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable
      (squareWindow (windowY X ε))
      (fun m : ℕ => (∑ r ∈ m.divisors, b r) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) H
      (windowY X ε / 4) (windowY X ε))).trans hfull

/-- Assembly of the full window mean square estimate from the four quarter
leaves: the integral over [Y / 4, Y] is the sum of the integrals over the four
consecutive quarters [Y / 4, 7Y / 16], [7Y / 16, 5Y / 8], [5Y / 8, 13Y / 16]
and [13Y / 16, Y], and the four bounds combine by adding their constants. -/
theorem leaf_lemma32_window_F2085_split (A : ℝ) (hA : 0 < A) :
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
            C * H ^ 2 / Real.log X ^ A:= by
  obtain ⟨B1, hB1, h1⟩ := leaf_lemma32_window_F2085_q1 A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_lemma32_window_F2085_q2 A hA
  obtain ⟨B3, hB3, h3⟩ := leaf_lemma32_window_F2085_q3 A hA
  obtain ⟨B4, hB4, h4⟩ := leaf_lemma32_window_F2085_q4 A hA
  refine ⟨max B1 (max B2 (max B3 B4)), lt_max_of_lt_left hB1, ?_⟩
  intro B hB ε hε hε' η hη
  have hB1' : B1 ≤ B := (le_max_left _ _).trans hB
  have hB2' : B2 ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hB3' : B3 ≤ B :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB
  have hB4' : B4 ≤ B :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B hB1' ε hε hε' η hη
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B hB2' ε hε hε' η hη
  obtain ⟨C3, X3, hC3, hX3, k3⟩ := h3 B hB3' ε hε hε' η hη
  obtain ⟨C4, X4, hC4, hX4, k4⟩ := h4 B hB4' ε hε hε' η hη
  refine ⟨C1 + C2 + C3 + C4, max X1 (max X2 (max X3 X4)), by linarith,
    hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  have hX1' : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2' : X2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX3' : X3 ≤ X :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hX4' : X4 ≤ X :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hX2pos : 2 ≤ X := hX1.trans hX1'
  have hXpos : 0 < X := by linarith
  have hY : 0 < windowY X ε := by unfold windowY; positivity
  set Y := windowY X ε with hYdef
  let c : ℕ → ℂ := fun m =>
    (∑ r ∈ m.divisors, b r) *
      fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let S := squareWindow Y
  let f : ℝ → ℝ := fun t =>
    ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2
  have e1 : (∫ t in (Y / 4)..(7 * Y / 16), f t) ≤ C1 * H ^ 2 / Real.log X ^ A :=
    k1 X H hX1' hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  have e2 : (∫ t in (7 * Y / 16)..(5 * Y / 8), f t) ≤ C2 * H ^ 2 / Real.log X ^ A :=
    k2 X H hX2' hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  have e3 : (∫ t in (5 * Y / 8)..(13 * Y / 16), f t) ≤ C3 * H ^ 2 / Real.log X ^ A :=
    k3 X H hX3' hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  have e4 : (∫ t in (13 * Y / 16)..Y, f t) ≤ C4 * H ^ 2 / Real.log X ^ A :=
    k4 X H hX4' hlow hhigh α q a hcop hqP hqQ hclose j hj hj' b hb hbsupp
  have i1 : IntervalIntegrable f volume (Y / 4) (7 * Y / 16) :=
    LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable S c H (Y / 4) (7 * Y / 16)
  have i2 : IntervalIntegrable f volume (7 * Y / 16) (5 * Y / 8) :=
    LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable S c H (7 * Y / 16) (5 * Y / 8)
  have i3 : IntervalIntegrable f volume (5 * Y / 8) (13 * Y / 16) :=
    LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable S c H (5 * Y / 8) (13 * Y / 16)
  have i4 : IntervalIntegrable f volume (13 * Y / 16) Y :=
    LeanLab.KumchevLiu2007.Eq33RouteD.short_sum_sq_intervalIntegrable S c H (13 * Y / 16) Y
  have h12 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have h123 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
  have h1234 := intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4
  have hsum : (∫ t in (Y / 4)..(7 * Y / 16), f t) +
      (∫ t in (7 * Y / 16)..(5 * Y / 8), f t) +
      (∫ t in (5 * Y / 8)..(13 * Y / 16), f t) +
      (∫ t in (13 * Y / 16)..Y, f t) = ∫ t in (Y / 4)..Y, f t := by
    rw [← h1234, ← h123, ← h12]
  change (∫ t in (Y / 4)..Y, f t) ≤ (C1 + C2 + C3 + C4) * H ^ 2 / Real.log X ^ A
  rw [← hsum]
  have htot : (∫ t in (Y / 4)..(7 * Y / 16), f t) +
      (∫ t in (7 * Y / 16)..(5 * Y / 8), f t) +
      (∫ t in (5 * Y / 8)..(13 * Y / 16), f t) +
      (∫ t in (13 * Y / 16)..Y, f t) ≤
      C1 * H ^ 2 / Real.log X ^ A + C2 * H ^ 2 / Real.log X ^ A +
      C3 * H ^ 2 / Real.log X ^ A + C4 * H ^ 2 / Real.log X ^ A := by linarith
  refine htot.trans_eq ?_
  ring

end LeanLab.KumchevLiu2007.F2085

#print axioms LeanLab.KumchevLiu2007.F2085.leaf_lemma32_window_F2085_split
