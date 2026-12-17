import LeanLab.KumchevLiu2007.TypeTwoSquareWindow788
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.InteriorHalvesAux

/-!
Type I and Type II estimates on the relative square window.
P0088 pages 10 and 11, Lemmas 3.1 and 3.2 and display 42.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a Eq33RouteD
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

/-- The clipped Type I estimate on the full relative square window. -/
theorem type_one_case_window_F2085_core (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ j : ℕ, (2 : ℝ) ^ j ≤ Real.log X ^ B →
        ∀ b : ℕ → ℂ, (∀ r : ℕ, ‖b r‖ ≤ 1) →
        (∀ r : ℕ, b r ≠ 0 → (2 : ℝ) ^ j ≤ (r : ℝ) ∧ (r : ℝ) < 2 * 2 ^ j) →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ r ∈ m.divisors, b r) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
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

/-- The clipped Type II estimate for unit coefficients and a constant cofactor. -/
theorem type_two_case_window_F2085_core (A : ℝ) (hA : 0 < A) :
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
    hqlo.le hqhi (display41_of_minor hq hqhi hdir).le hj.le hj' c (fun _ => 1)
      (fun n _ => by simpa using hc n) (fun n _ => by simp)
  simp_rw [← type_two_supported_divisor_sum (2 ^ j) c (fun _ => 1) hsupp] at hx
  simpa only [quadraticEnergy, mul_one] using hx

/-- The clipped Type II estimate for divisor-bounded coefficients on both factors. -/
theorem type_two_case_window_middle_core (A : ℝ) (hA : 0 < A) :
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

#print axioms type_two_supported_divisor_sum

end LeanLab.KumchevLiu2007.BlockSplit628
