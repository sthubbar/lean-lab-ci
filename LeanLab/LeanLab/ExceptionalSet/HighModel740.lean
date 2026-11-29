import LeanLab.ExceptionalSet.Decomp522a
import LeanLab.ExceptionalSet.OscillatoryArc740
import LeanLab.Zinoviev1997.ArcTail

/-!
Pintz and Althöfer page 8 display 4.14 and page 9 section 4.4.
AI wrote the Lean code. Goldbach is open.
-/
namespace LeanLab.ExceptionalSet.BG2026
open Real Finset AddCircle MeasureTheory
open LeanLab.Routes.R5060
open LeanLab.ExceptionalSet.PintzAlthofer2026Coef
open LeanLab.ExceptionalSet.PintzAlthofer2026Beta
open LeanLab.ExceptionalSet.PintzAlthofer2026Model
open Decomp522a

/-- Beyond X squared the finite arc model has energy at most a constant times X to the
five halves. Integration by parts gives an inverse frequency bound on every arc. -/
theorem high_model_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X^2:ℕ):ℤ) < n then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0)
        ≤ C*(X:ℝ)^(5/2:ℝ) := by
  classical
  obtain ⟨C,hC,hφ⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  let K := (2+4*π^2)/(2*π)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨25*(K*C)^2, by positivity, 4, fun X hX => ?_⟩
  let P := Nat.sqrt X
  obtain ⟨hp,hpX,h2p,_⟩ := sqrt_cutoff_bounds X hX
  have hp0 : (0:ℝ) < P := by exact_mod_cast (show 0 < P by dsimp [P]; omega)
  have hX0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  let H := K * (X:ℝ)^2 * (C*(1+log P))
  have hcoef (n : ℕ) (hn : 0 < n) :
      ‖fourierCoeff (Vfun X P P) (n:ℤ)‖ ≤ H/n := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    rw [fourierCoeff_Vfun hX0 hp0.le (by exact_mod_cast h2p)]
    unfold vTrunc
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ q ∈ Icc 1 P, (1/(q.totient:ℝ)) * (K * (X:ℝ)^2 / n) := by
          apply sum_le_sum
          intro q hq
          have hqp := (mem_Icc.mp hq).1
          have hq0 : (0:ℝ) < q := by exact_mod_cast hqp
          have hφ0 : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqp
          have hw : |bS n q| ≤ 1/(q.totient:ℝ) := by
            refine (abs_bS_le n q hqp).trans ?_
            have hr := LeanLab.Zinoviev1997.ramanujan_abs_le_totient n q hqp
            rw [div_le_div_iff₀ (sq_pos_of_pos hφ0) hφ0]
            nlinarith only [mul_le_mul_of_nonneg_right hr hφ0.le]
          let B := (P:ℝ)/(q*X)
          have hB : 0 ≤ B := by dsimp [B]; positivity
          have hosc := oscillatory_arc_integral_bound hX0 hB hn0
          rw [intervalIntegral.integral_of_le (by linarith : - B ≤ B)] at hosc
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          apply mul_le_mul hw ?_ (norm_nonneg _) (by positivity)
          change ‖∫ t in Set.Ioc (-B) B, mInt X n t‖ ≤ K*(X:ℝ)^2/n
          exact hosc.trans_eq (by dsimp [K]; ring)
      _ = (∑ q ∈ Icc 1 P, (1:ℝ)/q.totient) * (K*(X:ℝ)^2/n) := (sum_mul _ _ _).symm
      _ ≤ (C*(1+log P)) * (K*(X:ℝ)^2/n) := mul_le_mul_of_nonneg_right (hφ P) (by positivity)
      _ = H/n := by dsimp [H]; ring
  have hm : 1 ≤ X^2 := one_le_pow₀ (by omega)
  let F (n : ℤ) := ‖fourierCoeff (Vfun X P P) n‖
  have hmain := integer_inverse_frequency_energy (X^2) hm H F (fun n hn => by
    have hc : (n.toNat:ℤ) = n := Int.toNat_of_nonneg (by omega)
    have hh := hcoef n.toNat (by omega)
    have hr : (n.toNat:ℝ) = (n:ℝ) := by exact_mod_cast hc
    rw [hc, hr] at hh
    exact ⟨norm_nonneg _, hh⟩)
  have hl := log_square_power (η := 1/2) (by norm_num) hX1
  norm_num at hl
  have hlog : 0 ≤ log (P:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ P by dsimp [P]; omega))
  have hlPX := log_le_log hp0 (show (P:ℝ) ≤ X by exact_mod_cast hpX)
  have hsq := pow_le_pow_left₀ (show 0 ≤ 1+log (P:ℝ) by linarith) (by linarith only [hlPX] : 1+log (P:ℝ) ≤ 1+log (X:ℝ)) 2
  refine hmain.trans ?_
  have he : H^2 / ((X^2:ℕ):ℝ) = (K*C)^2*(X:ℝ)^2*(1+log P)^2 := by
    dsimp [H]; push_cast; field_simp
  rw [he]
  calc _ ≤ (K*C)^2*(X:ℝ)^2*(25*(X:ℝ)^(1/2:ℝ)) :=
          mul_le_mul_of_nonneg_left (hsq.trans hl) (by positivity)
    _ = _ := by
          rw [show (5/2:ℝ) = 2+1/2 by norm_num, Real.rpow_add hX0, Real.rpow_two]
          ring

end LeanLab.ExceptionalSet.BG2026
