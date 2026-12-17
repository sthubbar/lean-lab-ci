/-
P0088 page 10 Lemma 3.2 in the written window.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoSquareWindow788
import LeanLab.KumchevLiu2007.InteriorHalvesAux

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

end LeanLab.KumchevLiu2007.BlockSplit628

namespace LeanLab.KumchevLiu2007.Eq33RouteD.LargeRight1122

open MeasureTheory Task556a BlockSplit628
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 10 Lemma 3.2, which is Lemma 3.2 of Liu and Zhan 1997,
with x = Y / 2 and y = H, in the shape of the square window of page 2 display 5:
for coefficients a_d and b_k with |a_d| ≤ tau(d)^c, |b_k| ≤ tau(k)^c and
L^B ≤ D ≤ y Y^(-1/2) L^(-B), the mean square over t of the sum of
a_d b_k e(alpha d^2 k^2) over d ∼ D and the k with t < d^2 k^2 ≤ t + y is
O(y^2 L^(-A)). The upper end is written D Y^(1/2) L^B ≤ y, which lies inside
the range y x^(-1/2) L^(-B) of the lemma. Here L is log X. Class HARD, cited
input. -/
theorem leaf_lemma32_liu_zhan (c : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ w v : ℕ → ℂ, (∀ d : ℕ, ‖w d‖ ≤ (d.divisors.card : ℝ) ^ c) →
        (∀ k : ℕ, ‖v k‖ ≤ (k.divisors.card : ℝ) ^ c) →
        ∀ D : ℝ, Real.log X ^ B ≤ D → D * Real.sqrt (windowY X ε) * Real.log X ^ B ≤ H →
        (∫ t in (windowY X ε / 2)..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ d ∈ m.divisors.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
                w d * v (m / d)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, C, hB0, hC, h⟩ := type_two_written_window c A hA
  refine ⟨B0, hB0, fun B hB ε hε => ⟨C, Real.exp 3, hC, ?_, ?_⟩⟩
  · linarith [Real.add_one_le_exp (3 : ℝ)]
  intro X H hX hHlo hHhi α q a hcop hqlo hqhi hdir w v hc hd R hRlo hRhi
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
      (by linarith) (by linarith) hRlo hRU' w v (fun n _ => hc n) (fun n _ => hd n)

end LeanLab.KumchevLiu2007.Eq33RouteD.LargeRight1122
