import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.Halupczok2012.U1495PPS
import LeanLab.PNTPort.PsiChi.Final
import LeanLab.PNTPort.BV.Helpers

/-!
Full interval character estimate used for the Perelli Pintz major arcs.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMajor

open Finset
open scoped Classical ArithmeticFunction.vonMangoldt
open LeanLab.PNTPort

/-- Perelli Pintz 1993 page 46 display 11. The full interval Siegel Walfisz
input follows from the lab's Dirichlet character estimate and strong prime
number theorem. -/
theorem longSW_proved : LongSW := by
  intro D A hD hA
  obtain ⟨cχ, Kχ, hcχ, hχ⟩ := PsiChi.psiChi_nonprincipal_bound D hD
  obtain ⟨cp, hcp, Kp, hp⟩ := psi_explicit_strong
  obtain ⟨Mχ, hMχ, hmχ⟩ := BV.exp_neg_sqrt_log_le cχ hcχ A
  obtain ⟨Mp, hMp, hmp⟩ := BV.exp_neg_sqrt_log_le cp hcp A
  obtain ⟨x₁, hpow⟩ := eventually_log_rpow_le (A + 2) (by norm_num : (0 : ℝ) < 1)
  let C := |Kχ| * Mχ + |Kp| * Mp + D / Real.log 2
  refine ⟨C, max 3 x₁, ?_⟩
  intro x q χ hx hq hqx
  have : NeZero q := ⟨by omega⟩
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogD : 0 ≤ D / Real.log 2 := div_nonneg hD.le hlogTwo.le
  have hscale : 0 ≤ x * Real.log x ^ (-A) := mul_nonneg hx0.le (Real.rpow_nonneg hL.le _)
  have hprefix : ∑ n ∈ kRange 0 x, (Λ n : ℂ) * χ (n : ZMod q) = BV.psiChi x χ := by
    unfold BV.psiChi
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [kRange, zero_add, mem_filter, mem_Icc, zero_le, true_and]
    rw [Nat.le_floor_iff hx0.le]
    constructor
    · intro h
      exact ⟨Nat.cast_pos.mp h.2.1, h.2.2⟩
    · intro h
      have hn : n ≤ ⌈x⌉₊ := by exact_mod_cast h.2.trans (Nat.le_ceil x)
      exact ⟨hn, Nat.cast_pos.mpr h.1, h.2⟩
  rw [hprefix]
  rcases eq_or_ne χ 1 with rfl | hn
  · rw [deltaChi, ite_eq_left rfl, one_mul]
    have hbad : ‖BV.psiChi x (1 : DirichletCharacter ℂ q) - Chebyshev.psi x‖ ≤ BV.psiBad x q :=
      BV.norm_psiChi_one_sub x
    have hqlog : Real.log q ≤ D * Real.log x := by
      have h := Real.log_le_log (by exact_mod_cast (zero_lt_one.trans_le hq)) hqx
      rw [Real.log_rpow hL] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hL]) hD.le)
    have hlog2 : Real.log x ^ 2 ≤ x * Real.log x ^ (-A) := by
      rw [Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL _),
        ← Real.rpow_two (Real.log x), ← Real.rpow_add hL, add_comm (2 : ℝ)]
      simpa only [Real.rpow_one] using hpow x ((le_max_right _ _).trans hx)
    have htail : BV.psiBad x q ≤ D / Real.log 2 * (x * Real.log x ^ (-A)) := by
      calc
        _ ≤ Real.log q / Real.log 2 * Real.log x := BV.psiBad_le (by linarith) hq
        _ ≤ (D * Real.log x) / Real.log 2 * Real.log x :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hqlog hlogTwo.le) hL.le
        _ = D / Real.log 2 * Real.log x ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog2 hlogD
    have hmain : ‖((Chebyshev.psi x : ℝ) : ℂ) - (x : ℂ)‖ ≤
        (|Kp| * Mp) * (x * Real.log x ^ (-A)) := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ Kp * x * Real.exp (-cp * Real.sqrt (Real.log x)) := hp x hx2
        _ ≤ |Kp| * x * Real.exp (-cp * Real.sqrt (Real.log x)) := by gcongr; exact le_abs_self _
        _ ≤ |Kp| * x * (Mp / Real.log x ^ A) :=
          mul_le_mul_of_nonneg_left (hmp x hx2) (by positivity)
        _ = _ := by rw [Real.rpow_neg hL.le]; ring
    have htriangle := norm_sub_le_norm_sub_add_norm_sub (BV.psiChi x (1 : DirichletCharacter ℂ q))
      (Chebyshev.psi x : ℂ) (x : ℂ)
    calc
      _ ≤ _ := htriangle
      _ ≤ D / Real.log 2 * (x * Real.log x ^ (-A)) +
          (|Kp| * Mp) * (x * Real.log x ^ (-A)) := add_le_add (hbad.trans htail) hmain
      _ ≤ C * (x * Real.log x ^ (-A)) := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ hscale
        dsimp [C]
        linarith [show 0 ≤ |Kχ| * Mχ by positivity]
      _ = _ := by ring
  · rw [deltaChi, ite_eq_right hn, zero_mul, sub_zero]
    calc
      _ ≤ Kχ * x * Real.exp (-cχ * Real.sqrt (Real.log x)) := hχ x hx2 q χ hn hqx
      _ ≤ |Kχ| * x * Real.exp (-cχ * Real.sqrt (Real.log x)) := by gcongr; exact le_abs_self _
      _ ≤ |Kχ| * x * (Mχ / Real.log x ^ A) :=
        mul_le_mul_of_nonneg_left (hmχ x hx2) (by positivity)
      _ = (|Kχ| * Mχ) * (x * Real.log x ^ (-A)) := by rw [Real.rpow_neg hL.le]; ring
      _ ≤ C * (x * Real.log x ^ (-A)) := by
        apply mul_le_mul_of_nonneg_right _ hscale
        dsimp [C]
        linarith [show 0 ≤ |Kp| * Mp by positivity]
      _ = _ := by ring

end LeanLab.Halupczok2012.Split398aMajor
