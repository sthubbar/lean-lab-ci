import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.PNTPort.PsiChi.SiegelWalfisz
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
The long interval character estimate used by Perelli and Pintz 1993, page 46 display 11.
The prime distribution results are already proved in PNTPort. This file converts their
exponential errors to the logarithmic form used by Split398aMajor.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.LongSW831

open Finset Filter LeanLab.PNTPort
open scoped Classical ArithmeticFunction.vonMangoldt

/-- Perelli and Pintz 1993, page 46 display 11. The long interval Siegel Walfisz input follows
from the existing PNTPort character and principal prime number estimates. -/
theorem long_siegel_walfisz : Split398aMajor.LongSW := by
  intro D A hD hA
  obtain ⟨c, K, hc, hnon⟩ := PsiChi.psiChi_nonprincipal_bound D hD
  obtain ⟨cP, hcP, KP, hP⟩ := psi_explicit_strong
  have hKP := PsiChi.KP_nonneg hP
  obtain ⟨J, hJ, hJb⟩ := BV.exp_neg_sqrt_log_le c hc A
  obtain ⟨JP, hJP, hJPb⟩ := BV.exp_neg_sqrt_log_le cP hcP A
  have hK : 0 ≤ max K 0 := le_max_right _ _
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDL : 0 ≤ D / Real.log 2 := div_nonneg hD.le hL2.le
  have hsmall := (isLittleO_log_rpow_rpow_atTop (A + 2) (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hsmall
  let M := max K 0 * J + KP * JP + D / Real.log 2
  refine ⟨M, max X0 2, ?_⟩
  intro x q χ hx hq hqx
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hx0 : X0 ≤ x := (le_max_left _ _).trans hx
  have hxp : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have : NeZero q := ⟨by omega⟩
  have hwin : kRange 0 x = Icc 1 ⌊x⌋₊ := by
    ext n
    rw [Fourier398.window_mem, mem_Icc, zero_add, Nat.le_floor_iff hxp.le]
    norm_cast
  rw [hwin]
  change ‖BV.psiChi x χ - Split398aMajor.deltaChi χ * (x : ℂ)‖ ≤ _
  have hshort : Real.log x ^ (A + 2) ≤ x := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL.le _), Real.rpow_one,
      abs_of_nonneg hxp.le, one_mul] using hX0 x hx0
  have hxscale : (Real.log x) ^ 2 ≤ x * Real.log x ^ (-A) := by
    calc
      _ = Real.log x ^ (A + 2) * Real.log x ^ (-A) := by
        rw [← Real.rpow_add hL, show A + 2 + -A = (2 : ℝ) by ring, Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right hshort (Real.rpow_nonneg hL.le _)
  by_cases he : χ = 1
  · subst χ
    rw [Split398aMajor.deltaChi, ite_eq_left rfl, one_mul]
    have hbad : BV.psiBad x q ≤ (D / Real.log 2) * (Real.log x) ^ 2 := by
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      have hlog := Real.log_le_log hq0 hqx
      rw [Real.log_rpow hL] at hlog
      have hlog' : Real.log q ≤ D * Real.log x := by
        exact hlog.trans (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hL).trans (by linarith)) hD.le)
      calc
        _ ≤ Real.log q / Real.log 2 * Real.log x := BV.psiBad_le (by linarith) hq
        _ ≤ (D * Real.log x) / Real.log 2 * Real.log x := by gcongr
        _ = _ := by ring
    have hprin : ‖(Chebyshev.psi x : ℂ) - (x : ℂ)‖ ≤ (KP * JP) * x * Real.log x ^ (-A) := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ KP * x * Real.exp (-cP * Real.sqrt (Real.log x)) := hP x hx2
        _ ≤ KP * x * (JP / Real.log x ^ A) :=
          mul_le_mul_of_nonneg_left (hJPb x hx2) (mul_nonneg hKP hxp.le)
        _ = _ := by rw [Real.rpow_neg hL.le]; ring
    calc
      _ ≤ ‖BV.psiChi x (1 : DirichletCharacter ℂ q) - Chebyshev.psi x‖ +
          ‖(Chebyshev.psi x : ℂ) - (x : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ BV.psiBad x q + (KP * JP) * x * Real.log x ^ (-A) :=
        add_le_add (BV.norm_psiChi_one_sub x) hprin
      _ ≤ (D / Real.log 2) * (x * Real.log x ^ (-A)) + (KP * JP) * x * Real.log x ^ (-A) :=
        add_le_add (hbad.trans (mul_le_mul_of_nonneg_left hxscale hDL)) le_rfl
      _ = (KP * JP + D / Real.log 2) * x * Real.log x ^ (-A) := by ring
      _ ≤ _ := by dsimp [M]; gcongr; nlinarith [mul_nonneg hK hJ.le]
  · rw [Split398aMajor.deltaChi, ite_eq_right he, zero_mul, sub_zero]
    calc
      _ ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)) := hnon x hx2 q χ he hqx
      _ ≤ max K 0 * x * Real.exp (-c * Real.sqrt (Real.log x)) := by gcongr; exact le_max_left _ _
      _ ≤ max K 0 * x * (J / Real.log x ^ A) :=
        mul_le_mul_of_nonneg_left (hJb x hx2) (mul_nonneg hK hxp.le)
      _ = (max K 0 * J) * x * Real.log x ^ (-A) := by rw [Real.rpow_neg hL.le]; ring
      _ ≤ _ := by dsimp [M]; gcongr; linarith [mul_nonneg hKP hJP.le]


open Finset Filter Split398aMajor
open scoped Classical ArithmeticFunction.vonMangoldt

/-- LEAF. Perelli and Pintz 1993 page 46 display 12. Class MEDIUM.
The short interval character estimate bounds every terminal subwindow by the ambient
window length times an arbitrary logarithmic saving. -/
theorem short_siegel_walfisz_subwindow (hSW : ShortSW) :
    ∀ ε D A : ℝ, 0 < ε → 0 < D → 0 < A → ∃ K N0 : ℝ, ∀ N Y H : ℝ, ∀ q : ℕ,
      ∀ χ : DirichletCharacter ℂ q, N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
      0 ≤ H → H ≤ Y → 1 ≤ q → (q : ℝ) ≤ Real.log N ^ D →
      ‖(∑ n ∈ kRange (N - H) H, (Λ n : ℂ) * χ (n : ZMod q)) -
        deltaChi χ * (H : ℂ)‖ ≤ K * Y * Real.log N ^ (-A) := by
  intro ε D A hε hD hA
  obtain ⟨K, T, hK⟩ := hSW (ε / 2) D A (by linarith) hD hA
  have hlim := log_rpow_le_eventually (A + 1) (show 0 < ε / 2 by linarith)
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨T', hT'⟩ := eventually_atTop.mp hlim
  refine ⟨max K 3, max (max T T') (Real.exp 1), ?_⟩
  intro N Y H q χ hN hlow hYN hH0 hHY hq hqN
  have hNe : Real.exp 1 ≤ N := (le_max_right _ _).trans hN
  have hT : T ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hTn : T' ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hL : 1 ≤ Real.log N := (Real.le_log_iff_exp_le (by linarith)).mpr hNe
  have hLp : 0 < Real.log N := by linarith
  have hY : 0 ≤ Y := hH0.trans hHY
  let x := N ^ (7 / 12 + ε / 2)
  have hx1 : 1 ≤ x := Real.one_le_rpow hN1 (by linarith)
  have hscale : x * Real.log N ≤ Y * Real.log N ^ (-A) := by
    have he : x * Real.log N ^ (A + 1) ≤ Y := by
      calc
        _ ≤ x * (1 * N ^ (ε / 2)) := mul_le_mul_of_nonneg_left (hT' N hTn) (by linarith)
        _ = N ^ (7 / 12 + ε) := by
          rw [one_mul]
          dsimp [x]
          rw [← Real.rpow_add (by linarith : 0 < N)]
          congr 1
          ring
        _ ≤ _ := hlow
    calc
      _ = (x * Real.log N ^ (A + 1)) * Real.log N ^ (-A) := by
        rw [mul_assoc, ← Real.rpow_add hLp, show A + 1 + -A = (1 : ℝ) by ring, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hLp.le _)
  have hQ1 : 0 ≤ max K 3 := (by norm_num : (0 : ℝ) ≤ 3).trans (le_max_right _ _)
  have hRP : 0 ≤ Real.log N ^ (-A) := Real.rpow_nonneg hLp.le _
  by_cases hHx : x ≤ H
  · have hb := hK N H q χ hT hHx (hHY.trans hYN) hq hqN
    calc
      _ ≤ K * H * Real.log N ^ (-A) := hb
      _ ≤ max K 3 * H * Real.log N ^ (-A) := by gcongr; exact le_max_left _ _
      _ ≤ _ := by gcongr
  · have hHx : H ≤ x := le_of_not_ge hHx
    have hd : ‖deltaChi χ‖ ≤ 1 := by
      unfold deltaChi
      split <;> simp
    have hf : ∀ n ∈ kRange (N - H) H, ‖(Λ n : ℂ) * χ (n : ZMod q)‖ ≤ Real.log N := by
      intro n hn
      have hNn : (n : ℝ) ≤ N := by
        have := (Fourier398.window_mem _ _ _).mp hn |>.2
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc
        _ ≤ Λ n * 1 := mul_le_mul_of_nonneg_left (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ _ := by
          rw [mul_one]
          by_cases hn0 : n = 0
          · simpa [hn0] using hLp.le
          · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
            exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnpos hNn)
    have hs : ‖∑ n ∈ kRange (N - H) H, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤ (H + 1) * Real.log N := by
      calc
        _ ≤ ∑ n ∈ kRange (N - H) H, ‖(Λ n : ℂ) * χ (n : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ kRange (N - H) H, Real.log N := sum_le_sum hf
        _ = _ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (card_kRange_le hH0) hLp.le
    have hδ : ‖deltaChi χ * (H : ℂ)‖ ≤ H := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hH0]
      exact (mul_le_mul_of_nonneg_right hd hH0).trans_eq (one_mul _)
    calc
      _ ≤ (H + 1) * Real.log N + H := (norm_sub_le _ _).trans (add_le_add hs hδ)
      _ ≤ 3 * (x * Real.log N) := by
        have hx0 : 0 ≤ x := by linarith
        nlinarith [mul_nonneg hLp.le (sub_nonneg.mpr hHx),
          mul_nonneg hLp.le (sub_nonneg.mpr hx1), mul_nonneg hx0 (sub_nonneg.mpr hL)]
      _ ≤ 3 * (Y * Real.log N ^ (-A)) := mul_le_mul_of_nonneg_left hscale (by norm_num)
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact le_max_right _ _

end LeanLab.Halupczok2012.LongSW831
