import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.PNTPort.PsiChi.Final

/-!
Perelli and Pintz 1993 page 46 display 11 uses the ordinary Siegel Walfisz theorem.
The lab port supplies its long interval form directly.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Task804LongSW

open Finset
open LeanLab.Halupczok2012.Split398aMajor LeanLab.Halupczok2012.Split398aMajorLeaves
open LeanLab.PNTPort LeanLab.PNTPort.BV LeanLab.PNTPort.PsiChi

/-- PP1993 page 46 before display 11. The long interval character estimate follows
from the lab estimates for the principal and nonprincipal characters. -/
theorem longSW_from_port : LongSW := by
  intro D P hD hP
  obtain ⟨c, K, hc, hK⟩ := psiChi_nonprincipal_bound D hD
  obtain ⟨c₀, hc₀, K₀, hK₀⟩ := psi_explicit_strong
  obtain ⟨U, hU, hUexp⟩ := exp_neg_sqrt_log_le c hc P
  obtain ⟨U₀, hU₀, hU₀exp⟩ := exp_neg_sqrt_log_le c₀ hc₀ P
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp
    ((log_rpow_le_eventually D (show (0 : ℝ) < 1 by norm_num) zero_lt_one).and
      (log_rpow_le_eventually (P + 2) (show (0 : ℝ) < 1 by norm_num) zero_lt_one))
  let C := |K| * U + |K₀| * U₀ + (Real.log 2)⁻¹
  refine ⟨C, max x₀ 2, ?_⟩
  intro x q χ hx hq hqD
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hxp : 0 < x := by linarith
  have hLp : 0 < Real.log x := Real.log_pos (by linarith)
  have hE : 0 ≤ x * Real.log x ^ (-P) := by positivity
  letI : NeZero q := ⟨by omega⟩
  have hqX : (q : ℝ) ≤ x := hqD.trans (by
    simpa using (hx₀ x ((le_max_left _ _).trans hx)).1)
  have hLn : Real.log q ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (NeZero.pos q)) hqX
  have hbad : psiBad x q ≤ (Real.log 2)⁻¹ * (x * Real.log x ^ (-P)) := by
    have hpow : Real.log x ^ (P + 2) ≤ x := by
      simpa using (hx₀ x ((le_max_left _ _).trans hx)).2
    have hL2 : Real.log x ^ 2 ≤ x * Real.log x ^ (-P) := by
      calc
        _ = Real.log x ^ (P + 2) * Real.log x ^ (-P) := by
          rw [← Real.rpow_add hLp, show P + 2 + -P = 2 by ring, Real.rpow_two]
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hLp.le _)
    refine (psiBad_le (by linarith) hq).trans ?_
    calc
      _ ≤ Real.log x / Real.log 2 * Real.log x := by gcongr
      _ = (Real.log 2)⁻¹ * Real.log x ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL2 (by positivity)
  have hform : kRange 0 x = Icc 1 ⌊x⌋₊ := by
    rw [kRange_eq_floor_Ioc (by norm_num) hxp.le, Nat.floor_zero, zero_add]
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [hform]
  change ‖psiChi x χ - deltaChi χ * (x : ℂ)‖ ≤ C * x * Real.log x ^ (-P)
  by_cases hχ : χ = 1
  · subst χ
    rw [show deltaChi (1 : DirichletCharacter ℂ q) = 1 by simp [deltaChi], one_mul]
    have hpp : |Chebyshev.psi x - x| ≤ (|K₀| * U₀) * (x * Real.log x ^ (-P)) := by
      have he := hU₀exp x hx2
      rw [div_eq_mul_inv, ← Real.rpow_neg hLp.le] at he
      calc
        _ ≤ K₀ * x * Real.exp (-c₀ * Real.sqrt (Real.log x)) := hK₀ x hx2
        _ ≤ |K₀| * x * (U₀ * Real.log x ^ (-P)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hxp.le) he (by positivity)
            (by positivity)
        _ = _ := by ring
    have hd : ‖(Chebyshev.psi x : ℂ) - (x : ℂ)‖ ≤
        (|K₀| * U₀) * (x * Real.log x ^ (-P)) := by
      rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ = ‖(psiChi x (1 : DirichletCharacter ℂ q) - Chebyshev.psi x) +
          ((Chebyshev.psi x : ℂ) - (x : ℂ))‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add
        ((norm_psiChi_one_sub x).trans hbad) hd).trans (by
          dsimp [C]
          nlinarith [mul_nonneg (show 0 ≤ |K| * U by positivity) hE]))
  · rw [show deltaChi χ = 0 by simp [deltaChi, hχ], zero_mul, sub_zero]
    have he := hUexp x hx2
    rw [div_eq_mul_inv, ← Real.rpow_neg hLp.le] at he
    calc
      _ ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)) := hK x hx2 q χ hχ hqD
      _ ≤ |K| * x * (U * Real.log x ^ (-P)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hxp.le) he (by positivity)
          (by positivity)
      _ ≤ _ := by
        dsimp [C]
        nlinarith [mul_nonneg (show 0 ≤ |K₀| * U₀ + (Real.log 2)⁻¹ by positivity) hE]

/-- PP1993 page 46 display 11. The lab long interval estimate supplies
the entire hypothesis of the major arc mean square bound. -/
theorem a8_from_port : A8Stmt := a8_R2_mean_square longSW_from_port

end LeanLab.Halupczok2012.Task804LongSW
