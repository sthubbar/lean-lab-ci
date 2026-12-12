/-
P0088 page 10 Lemma 3.2 and pages 11 and 12 display 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoSquareWindow788
import LeanLab.KumchevLiu2007.SPLIT_leaf_large_cutoff_right_half
import LeanLab.KumchevLiu2007.SPLIT_leaf_case3_block_right

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.2 with the longer lab range for H. On either
clipped half the power bound implies H at most X and Y at most X. -/
theorem type_two_written_window (p : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 C : ℝ, 0 < B0 ∧ 0 < C ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∀ X H : ℝ, Real.exp 3 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
      Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
      |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
      ∀ x R : ℝ, windowY X ε / 4 ≤ x → x ≤ windowY X ε →
      Real.log X ^ B ≤ R → R ≤ H / Real.sqrt x / Real.log X ^ B →
      ∀ c d : ℕ → ℂ, (∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ (n.divisors.card : ℝ) ^ p) →
      (∀ n : ℕ, n ≠ 0 → ‖d n‖ ≤ (n.divisors.card : ℝ) ^ p) →
      quadraticEnergy (squareWindow (windowY X ε)) H α x (2 * x)
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
          c m * d (n / m)) ≤ C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, C, hB0, hC, h⟩ := type_two_square_window_energy p A hA
  refine ⟨B0, C, hB0, hC, ?_⟩
  intro B hB ε hε X H hX hHlo hHhi α q a hcop hqlo hqhi hdir x R hx hxY hRlo hRhi c d hc hd
  have hX4 : 4 ≤ X := (by linarith [Real.add_one_le_exp (3 : ℝ)] : (4 : ℝ) ≤ Real.exp 3).trans hX
  have hX0 : 0 < X := by linarith
  have hLX : 3 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hX
  have hεhi := written_range_epsilon_le (by linarith [hX4]) hHlo hHhi
  have hY : 1 ≤ windowY X ε := Real.one_le_rpow (by linarith) (by linarith)
  have hYX : windowY X ε ≤ X := by
    simpa only [windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X)
        (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hH0 := (Real.rpow_nonneg hX0.le (7 / 18 + ε)).trans hHlo
  have hHX : H ≤ X := by
    exact hHhi.trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X) (show 1 - ε ≤ 1 by linarith))
  have hq : 0 < q := by
    exact_mod_cast (Real.rpow_pos_of_pos (by linarith : 0 < Real.log X) B).trans hqlo
  exact h B hB X (windowY X ε) x H α R hX4 hLX hY hYX hx hxY hH0 hHX q a hcop
    hqlo.le hqhi (display41_of_minor hq hqhi hdir).le hRlo hRhi c d hc hd

/-- P0088 page 10 Lemma 3.2, with a unit bounded first coefficient and
divisor bounded cofactor coefficient on the two clipped halves. -/
theorem type_two_lemma34_weighted_halves (A : ℝ) (hA : 0 < A) (p : ℕ) :
    (type_of% (leaf_lemma32_divisor_bounded A hA p)) ∧
    (type_of% (leaf_lemma32_tau_right A hA p)) := by
  obtain ⟨B0, C, hB0, hC, h⟩ := type_two_written_window p A hA
  have hX2 : (2 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hcard (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (n : ℕ) (hn : n ≠ 0) :
      ‖w n‖ ≤ (n.divisors.card : ℝ) ^ p := by
    have hk : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
    exact (hw n).trans (one_le_pow₀ (by exact_mod_cast hk))
  refine ⟨⟨B0, hB0, ?_⟩, ⟨B0, hB0, ?_⟩⟩
  · intro B hB ε hε
    refine ⟨C, Real.exp 3, hC, hX2, ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hdir c d hc hd R hRlo hRhi
    have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX2.trans hX]) _
    simpa only [quadraticEnergy, show 2 * (windowY X ε / 4) = windowY X ε / 2 by ring] using
      h B hB ε hε X H hX hHlo hHhi α q a hcop hqlo hqhi hdir (windowY X ε / 4) R le_rfl
        (by linarith) hRlo hRhi c d (hcard c hc) (fun n _ => hd n)
  · intro B hB ε hε
    refine ⟨C, Real.exp 3, hC, hX2, ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hdir c d hc hd R hRlo hRhi
    have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX2.trans hX]) _
    simpa only [quadraticEnergy, show 2 * (windowY X ε / 2) = windowY X ε by ring] using
      h B hB ε hε X H hX hHlo hHhi α q a hcop hqlo hqhi hdir (windowY X ε / 2) R
        (by linarith) (by linarith) hRlo hRhi c d (hcard c hc) (fun n _ => hd n)

/-- P0088 page 10 Lemma 3.2 with both coefficients unit bounded on the two
clipped halves. This is the divisor exponent zero case. -/
theorem type_two_lemma34_unit_halves (A : ℝ) (hA : 0 < A) :
    (type_of% (leaf_lemma32_type_two A hA)) ∧ (type_of% (leaf_lemma32_type_two_right A hA)) := by
  simpa only [pow_zero] using type_two_lemma34_weighted_halves A hA 0

/-- P0088 page 10 Lemma 3.2 on the right half of the clipped square window.
Both coefficients may have any fixed divisor power bound. -/
theorem type_two_liu_zhan_right_clean (p : ℕ) (A : ℝ) (hA : 0 < A) :
    type_of% (Eq33RouteD.LargeRight1122.leaf_lemma32_liu_zhan p A hA) := by
  obtain ⟨B0, C, hB0, hC, h⟩ := type_two_written_window p A hA
  refine ⟨B0, hB0, fun B hB ε hε => ⟨C, Real.exp 3, hC, ?_, ?_⟩⟩
  · linarith [Real.add_one_le_exp (3 : ℝ)]
  intro X H hX hHlo hHhi α q a hcop hqlo hqhi hdir c d hc hd R hRlo hRhi
  let Y := windowY X ε
  have hX0 : 0 < X := (Real.exp_pos _).trans_le hX
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hL0 : 0 < Real.log X := zero_lt_three.trans_le ((Real.le_log_iff_exp_le hX0).2 hX)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL0 _
  have hH0 := (Real.rpow_nonneg hX0.le (7 / 18 + ε)).trans hHlo
  have hRU : R ≤ H / Real.sqrt Y / Real.log X ^ B := by
    apply (le_div_iff₀ hP).2
    apply (le_div_iff₀ (Real.sqrt_pos.2 hY0)).2
    simpa only [mul_right_comm] using hRhi
  have hRU' : R ≤ H / Real.sqrt (Y / 2) / Real.log X ^ B :=
    hRU.trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left hH0 (Real.sqrt_pos.2 (by linarith))
        (Real.sqrt_le_sqrt (by linarith))) hP.le)
  simpa only [quadraticEnergy, show 2 * (Y / 2) = Y by ring] using
    h B hB ε hε X H hX hHlo hHhi α q a hcop hqlo hqhi hdir (Y / 2) R
      (by linarith) (by linarith) hRlo hRU' c d (fun n _ => hc n) (fun n _ => hd n)

end LeanLab.KumchevLiu2007.BlockSplit628
