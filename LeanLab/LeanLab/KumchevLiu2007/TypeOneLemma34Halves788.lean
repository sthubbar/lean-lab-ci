/-
P0088 pages 10 and 11, Lemma 3.1 in Case 1 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneSquareWindow788
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.Lemma34FirstSumCases
import LeanLab.KumchevLiu2007.SPLIT_leaf_large_cutoff_right_half
import LeanLab.KumchevLiu2007.InteriorHalvesAux

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 display 42, Type I in Case 1. Both sealed half-window
estimates follow on their full stated H range. Use the exact clipped kernel
also when H exceeds the local integration base. -/
theorem type_one_lemma34_halves (A : ℝ) (hA : 0 < A) :
    (type_of% (Eq33RouteD.leaf_lemma31_type_one A hA)) ∧
    (type_of% (Eq33RouteD.leaf_lemma31_type_one_right A hA)) := by
  let B0 : ℝ := 2 * A + (2 ^ (2 * 5) : ℕ) + 1
  let C : ℝ := 54 + 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))
  have hB0 : 0 < B0 := by dsimp [B0]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have uniform (B : ℝ) (hB : B0 ≤ B) (ε : ℝ) (hε : 0 < ε) :
      ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ w : ℕ → ℂ, (∀ m : ℕ, ‖w m‖ ≤ 1) →
        ∀ M : ℝ, 1 ≤ M → M ≤ (windowY X ε / 4) ^ (1 / 4 : ℝ) / Real.log X ^ B →
        ∀ x : ℝ, windowY X ε / 4 ≤ x →
          quadraticEnergy (squareWindow (windowY X ε)) H α x (2 * x)
            (cofactorTypeIWeight M w) ≤ C * H ^ 2 / Real.log X ^ A := by
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (Eq33RouteC.log_rpow_le_eventually (A + 3) (7 / 72) 1 (by norm_num) zero_lt_one)
    refine ⟨max T (Real.exp 2), ?_, ?_⟩
    · exact (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
        (le_max_right _ _)
    intro X H hX0 hHlo hHhi α q a hcop hqlo hqhi hα w hw M hM hMcap x hx
    let Y := windowY X ε
    have hXe := (le_max_right T (Real.exp 2)).trans hX0
    have hX1 : 1 < X := (by linarith [Real.add_one_le_exp (2 : ℝ)] : (1 : ℝ) < Real.exp 2).trans_le hXe
    have hX0' : 0 < X := zero_lt_one.trans hX1
    have hLX : 2 ≤ Real.log X := (Real.le_log_iff_exp_le hX0').2 hXe
    have hY : 1 ≤ Y := Real.one_le_rpow hX1.le (by linarith)
    have hYX : Y ≤ X := by
      have hεhi := written_range_epsilon_le hX1 hHlo hHhi
      simpa only [Y, windowY, Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hX1.le (show 7 / 12 + ε / 2 ≤ 1 by linarith)
    have hHX : H ≤ X := by
      calc
        H ≤ X ^ (1 - ε) := hHhi
        _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
        _ = X := Real.rpow_one X
    have hsY : Real.sqrt Y = X ^ (7 / 24 + ε / 4) := by
      dsimp only [Y, windowY]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0'.le]
      congr 1
      ring
    have hlogPower : Real.log X ^ (A + 3) ≤ X ^ (7 / 72 : ℝ) := by
      simpa only [one_mul] using hT X ((le_max_left _ _).trans hX0)
    have hmargin : Real.sqrt Y * Real.log X ^ (A + 3) ≤ H := by
      calc
        _ ≤ Real.sqrt Y * X ^ (7 / 72 : ℝ) :=
          mul_le_mul_of_nonneg_left hlogPower (Real.sqrt_nonneg _)
        _ = X ^ (7 / 24 + ε / 4 + 7 / 72) := by
          rw [hsY, Real.rpow_add hX0' (7 / 24 + ε / 4) (7 / 72)]
        _ ≤ H := (Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)).trans hHlo
    have hMcap' : M ≤ x ^ (1 / 4 : ℝ) / Real.log X ^ B :=
      hMcap.trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by linarith : 0 ≤ Y / 4) hx (by norm_num)) (by positivity))
    have hq : 0 < q := by
      exact_mod_cast (Real.rpow_pos_of_pos (by linarith : 0 < Real.log X) B).trans hqlo
    exact type_one_square_window_energy A B X Y x H α M q a hA.le hB hLX hY hYX hx
      hmargin hHX hM hMcap' hcop hqlo.le hqhi (Eq33RouteD.display41_of_minor hq hqhi hα).le w hw
  refine ⟨⟨B0, hB0, ?_⟩, ⟨B0, hB0, ?_⟩⟩
  · intro B hB ε hε
    obtain ⟨X0, hX0, h⟩ := uniform B hB ε hε
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hα w hw M hM hMcap
    simpa only [quadraticEnergy, cofactorTypeIWeight,
      show 2 * (windowY X ε / 4) = windowY X ε / 2 by ring] using
      h X H hX hHlo hHhi α q a hcop hqlo hqhi hα w hw M hM hMcap (windowY X ε / 4) le_rfl
  · intro B hB ε hε
    obtain ⟨X0, hX0, h⟩ := uniform B hB ε hε
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hα w hw M hM hMcap
    have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
    simpa only [quadraticEnergy, cofactorTypeIWeight,
      show 2 * (windowY X ε / 2) = windowY X ε by ring] using
      h X H hX hHlo hHhi α q a hcop hqlo hqhi hα w hw M hM hMcap (windowY X ε / 2)
        (by linarith only [hY0])

end LeanLab.KumchevLiu2007.BlockSplit628

namespace LeanLab.KumchevLiu2007.F2085

open Real Complex Filter MeasureTheory Task556a Eq33RouteD BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 Lemma 3.1 of page 9, with x = Y/4 and x = Y/2, y = H, c = 1,
L = log X, for a type I coefficient b_r with |b_r| at most 1 supported on one
dyadic block 2^j at most r below 2^(j+1) with 2^j at most L^B, so R at most
x^(1/4) L^(-B); the sum over m with r dividing m is the sum over m = rk of the
paper. Class HARD. -/
theorem leaf_lemma31_window_F2085 (A : ℝ) (hA : 0 < A) :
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

end LeanLab.KumchevLiu2007.F2085
