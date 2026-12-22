import LeanLab.BHP1997.ShortWindowMass
import LeanLab.BHP1997.UpperDeletedSlope

/-!
P0069 page 3, display 1.9, and page 53. The fixed left endpoint center
conflicts with the recurring mass excess of the raw upper weight.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.DecompC165d

open DecompC165b LeanLab.ChenDoubleSieve.Wu04Functional

/-- Display 1.9 at the exact left endpoint density is impossible for any
eventual majorant of the raw upper weight on the reference interval. -/
theorem upper_raw_fixed_center_mean_square_impossible {ω : ℝ → ℝ}
    (hω : IsBuchstab ω) (hz : ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ¬ ∃ b : ℝ → ℕ → ℝ, Task308.ShortMeanSquare ε
        (ω (1 / upperC4 ε) / upperC4 ε + upperDeletedIntegral ω ε) b ∧
      ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x,
        upperRawWeight ε (x ^ (11 / 20 + ε)) m ≤ b x m := by
  let v := ω (1 / upperC4 ε) / upperC4 ε + upperDeletedIntegral ω ε
  intro ⟨b, hms, X, hmaj⟩
  obtain ⟨d, hd, hex⟩ := upper_raw_fixed_center_excess hω hz hε hε8
  apply Upper312Route.cofinal_mass_excess_contradicts_upper hd hex
  have hθ : 0 < 11 / 20 + ε := by linarith
  obtain ⟨C, hC⟩ := Task308.short_mean_square_total_mass hθ hms (A := 3) (by norm_num)
  let γ : ℝ := 1 / 16 - 1 / 10 ^ 5
  have hγ : 0 < γ := by dsimp [γ]; norm_num
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp <|
    (tendsto_rpow_atTop (mul_pos hθ hγ)).eventually (Filter.eventually_ge_atTop (2 : ℝ))
  let R := max (max C X) (max T 2)
  refine ⟨R, fun x hx => ?_⟩
  have hxC : C ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hxX : X ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hxT : T ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx2 : 2 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hq : 1 ≤ sieveQ ε x := by
    have hx0 : 0 ≤ x := by linarith
    have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0 _
    have hpower : (((x ^ (11 / 20 + ε)) ^ (2 * γ)) ^ (1 / 2 : ℝ)) =
        x ^ ((11 / 20 + ε) * γ) := by
      rw [← Real.rpow_mul hY0, ← Real.rpow_mul hx0]
      congr 1
      ring
    change 1 ≤ ⌊(((x ^ (11 / 20 + ε)) ^ (2 * γ)) ^ (1 / 2 : ℝ)) / 2⌋₊
    apply Nat.le_floor
    rw [hpower]
    norm_cast
    linarith [hT x hxT]
  have hmass := (le_abs_self _).trans (hC x hxC hq)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc] at hmass
  have hcomp : ∑ m ∈ rightInterval ε x, upperRawWeight ε (x ^ (11 / 20 + ε)) m ≤
      ∑ m ∈ rightInterval ε x, b x m := Finset.sum_le_sum (hmaj x hxX)
  have hscale : (0 : ℝ) ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hconst := mul_le_mul_of_nonneg_right (show C ≤ R from
    (le_max_left _ _).trans (le_max_left _ _)) hscale
  linarith only [hmass, hcomp, hconst]

end LeanLab.BHP1997.DecompC165d
