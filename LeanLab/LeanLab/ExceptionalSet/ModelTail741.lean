/-
Pintz and Althöfer, page 8, display 4.14. High frequencies of the cut arc model.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.ArcDecay741
import LeanLab.ExceptionalSet.DQLemma9Decisions
import LeanLab.Zinoviev1997.ArcTail
import LeanLab.PNTPort.BV.Helpers

namespace LeanLab.ExceptionalSet.ModelTail741

open Finset Real AddCircle PintzAlthofer2026Beta PintzAlthofer2026Model
open PintzAlthofer2026Coef LeanLab.Routes.R5060

/-- The high frequency energy of the cut arc model is at most a constant times X to the five halves. -/
theorem tail_model :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 : ℝ) := by
  classical
  obtain ⟨A, hA, htot⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  let D := (2 + 4 * π ^ 2) * A * 5
  refine ⟨2 * D ^ 2, by positivity, 4, ?_⟩
  intro X hX
  let P := Nat.sqrt X
  have h1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hp : (0 : ℝ) < X := by linarith
  have hP : 1 ≤ P := by dsimp [P]; exact Nat.le_sqrt.mpr (by omega)
  have hPX : (P : ℝ) ≤ X := by exact_mod_cast Nat.sqrt_le_self X
  have hsize : 2 * (P : ℝ) ≤ X := by
    have h2 : 2 ≤ P := Nat.le_sqrt.mpr (by omega)
    exact_mod_cast (show 2 * P ≤ X from (Nat.mul_le_mul_right P h2).trans (Nat.sqrt_le X))
  have hlog : 1 + Real.log P ≤ 5 * (X : ℝ) ^ (1 / 4 : ℝ) := by
    have hL := Real.log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 1 / 4)
    have hL' := Real.log_le_log (by exact_mod_cast hP : (0 : ℝ) < P) hPX
    have h4 := Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith
  let B := D * ((X : ℝ) ^ 2 * (X : ℝ) ^ (1 / 4 : ℝ))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcoeff (n : ℕ) (hn : 0 < n) :
      ‖fourierCoeff (Vfun X P P) (n : ℤ)‖ ≤ B / n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [fourierCoeff_Vfun hp (Nat.cast_nonneg P) hsize, vTrunc]
    apply (norm_sum_le _ _).trans
    let K := (2 + 4 * π ^ 2) * (X : ℝ) ^ 2 / n
    have hK : 0 ≤ K := by dsimp [K]; positivity
    calc _ ≤ ∑ q ∈ Icc 1 P, (1 / (q.totient : ℝ)) * K := by
            apply sum_le_sum
            intro q hq
            have hq1 := (mem_Icc.mp hq).1
            have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
            have hw : |bS n q| ≤ 1 / (q.totient : ℝ) := by
              refine (abs_bS_le n q hq1).trans ?_
              calc _ ≤ (q.totient : ℝ) / (q.totient : ℝ) ^ 2 :=
                    div_le_div_of_nonneg_right (LeanLab.Zinoviev1997.ramanujan_abs_le_totient n q hq1) (by positivity)
                _ = _ := by field_simp
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul hw (ArcDecay741.arc_integral_decay hp hn' (by positivity))
              (norm_nonneg _) (by positivity)
      _ = (∑ q ∈ Icc 1 P, 1 / (q.totient : ℝ)) * K := (sum_mul ..).symm
      _ ≤ (A * (5 * (X : ℝ) ^ (1 / 4 : ℝ))) * K :=
        mul_le_mul_of_nonneg_right ((htot P).trans (mul_le_mul_of_nonneg_left hlog hA.le)) hK
      _ = B / n := by dsimp [B, D, K]; ring
  let F (n : ℤ) := if ((X ^ 2 : ℕ) : ℤ) < n then ‖fourierCoeff (Vfun X P P) n‖ ^ 2 else 0
  let G (n : ℤ) := if ((X ^ 2 : ℕ) : ℤ) < |n| then 1 / (n : ℝ) ^ 2 else 0
  have hG (n : ℤ) : 0 ≤ G n := by dsimp [G]; split_ifs <;> positivity
  have hF (n : ℤ) : 0 ≤ F n := by dsimp [F]; split_ifs <;> positivity
  have hFG (n : ℤ) : F n ≤ B ^ 2 * G n := by
    dsimp only [F]
    split_ifs with hn
    · have hn0 : 0 < n := lt_of_le_of_lt (by positivity) hn
      have he : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0.le
      have hc := hcoeff n.toNat (by omega)
      rw [he] at hc
      have heR : (n.toNat : ℝ) = n := by exact_mod_cast he
      rw [heR] at hc
      have hh := pow_le_pow_left₀ (norm_nonneg _) hc 2
      dsimp only [G]
      rw [abs_of_pos hn0, if_pos hn]
      simpa only [div_pow, div_eq_mul_inv, mul_pow, inv_pow, one_mul] using hh
    · exact mul_nonneg (sq_nonneg _) (hG n)
  obtain ⟨hGs, hGt⟩ := DQLemma9.leaf_inv_sq_tail_l9 (X ^ 2)
  change ∑' n, F n ≤ _
  have hs : Summable (fun n => B ^ 2 * G n) := hGs.mul_left _
  have htail : (∑' n, G n) ≤ 2 / (X : ℝ) ^ 2 := by
    refine hGt.trans ?_
    push_cast
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc _ ≤ ∑' n, B ^ 2 * G n := (Summable.of_nonneg_of_le hF hFG hs).tsum_le_tsum hFG hs
    _ = B ^ 2 * ∑' n, G n := tsum_mul_left
    _ ≤ B ^ 2 * (2 / (X : ℝ) ^ 2) := mul_le_mul_of_nonneg_left htail (sq_nonneg _)
    _ = 2 * D ^ 2 * (X : ℝ) ^ (5 / 2 : ℝ) := by
      have hr : (X : ℝ) ^ (5 / 2 : ℝ) = (X : ℝ) ^ 2 * ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_add hp]
        norm_num
      rw [hr]; dsimp [B]; field_simp <;> ring

#print axioms tail_model

end LeanLab.ExceptionalSet.ModelTail741
