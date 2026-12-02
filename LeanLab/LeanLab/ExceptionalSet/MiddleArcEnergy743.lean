import LeanLab.ExceptionalSet.InitialMeanSquare743
import LeanLab.ExceptionalSet.MiddleDamping730
import LeanLab.ExceptionalSet.ModelTailEnergy730

/-!
The middle frequencies in P0029 page 13 display 3.8 and the model from
Pintz and Althöfer page 8 display 4.14. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a

open Finset Real AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026 (RΛ)
open LeanLab.ExceptionalSet.PintzAlthofer2026Model (Vfun)

/-- Weight the initial arithmetic error by exponential damping on X below n at most
X squared. Source is the mean square in P0029 page 13 display 3.8. -/
theorem damped_middle_error_of_zero_free (Θ : ℝ) (_hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε)
    (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ) then
        ((RΛ n.toNat -
            (if Even n.toNat then Sing n.toNat else 0) * (n.toNat : ℝ)) *
          Real.exp (-(n.toNat : ℝ) / X)) ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  obtain ⟨C, hC, henergy⟩ := initial_mean_square_of_zero_free hΘ2 hZF hε
  exact OfwHighMiddle.offwindow_middle_error_of_initial_energy Θ ε hsublinear ⟨C, hC, 1, henergy⟩

/-- For X below n at most X squared, the damped Mangoldt convolution differs from the
model by an eventual squared error of order X to the power three halves plus twice
theta plus epsilon. Source is P0029 page 13 and Pintz and Althöfer page 8. -/
theorem damped_middle_arc_energy (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε)
    (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ) then
        ‖((LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
            Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ) -
          fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  obtain ⟨CE, hCE, XE, eE⟩ := damped_middle_error_of_zero_free Θ hΘ1 hΘ2 hZF ε hε hsublinear
  obtain ⟨CM, hCM, XM, eM⟩ := OfwHighTail.model_middle_energy ε hε
  refine ⟨2 * CE + 2 * CM, by positivity, XE + XM + 1, fun X hX => ?_⟩
  let V := Vfun X X.sqrt X.sqrt
  let P := fun n : ℤ => (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ)
  let p := 3 / 2 + 2 * Θ + ε
  let R := fun n : ℤ => ((RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ)
  let M := fun n : ℤ => ((((if Even n.toNat then Sing n.toNat else 0) * (n.toNat : ℝ)) *
    Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ)
  let mid := fun n : ℤ => if P n then ‖R n - fourierCoeff V n‖ ^ 2 else 0
  change (∑' n, mid n) ≤ (2 * CE + 2 * CM) * (X : ℝ) ^ p
  let A := fun n : ℤ => if P n then ‖R n - M n‖ ^ 2 else 0
  let B := fun n : ℤ => if P n then ‖M n - fourierCoeff V n‖ ^ 2 else 0
  have hfinit (f : ℤ → ℝ) : Summable (fun n => if P n then f n else 0) :=
    summable_of_ne_finset_zero (s := Ioc (X : ℤ) (((X ^ 2 : ℕ) : ℤ)))
      (fun n hn => ite_eq_right (fun h => hn (mem_Ioc.mpr h)))
  have hab (n : ℤ) : mid n ≤ 2 * A n + 2 * B n := by
    by_cases hn : P n
    · simp only [mid, A, B, ite_eq_left hn]
      have ht := norm_sub_le_norm_sub_add_norm_sub (R n) (M n) (fourierCoeff V n)
      refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
      simpa only [mul_add] using (add_sq_le (a := ‖R n - M n‖) (b := ‖M n - fourierCoeff V n‖))
    · simp only [mid, A, B, ite_eq_right hn, mul_zero, add_zero, le_refl]
  have hsum := (hfinit _).tsum_le_tsum hab ((hfinit _).mul_left 2 |>.add ((hfinit _).mul_left 2))
  rw [((hfinit _).mul_left 2).tsum_add ((hfinit _).mul_left 2), tsum_mul_left, tsum_mul_left] at hsum
  have he : (∑' n, A n) ≤ CE * (X : ℝ) ^ p := by
    refine le_trans (le_of_eq (tsum_congr fun n => ?_)) (eE X (by omega))
    change A n = (if P n then ((RΛ n.toNat -
      (if Even n.toNat then Sing n.toNat else 0) * (n.toNat : ℝ)) *
      Real.exp (-(n.toNat : ℝ) / X)) ^ 2 else 0)
    by_cases hn : P n
    · simp only [A, R, M, ite_eq_left hn]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      congr 1
      ring
    · simp only [A, ite_eq_right hn]
  have hXp : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hpow := Real.rpow_le_rpow_of_exponent_le hXp (show (5 / 2 + ε : ℝ) ≤ p by dsimp [p]; linarith)
  have hm : (∑' n, B n) ≤ CM * (X : ℝ) ^ p :=
    (eM X (by omega)).trans (mul_le_mul_of_nonneg_left hpow hCM)
  exact hsum.trans (by linarith)

end LeanLab.ExceptionalSet.BG2026.Decomp522a
