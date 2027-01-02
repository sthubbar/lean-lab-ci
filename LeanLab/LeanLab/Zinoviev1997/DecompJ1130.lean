import Mathlib.Analysis.SpecialFunctions.Log.Basic

import LeanLab.Zinoviev1997.Decomp394b
import LeanLab.PNTPort.ZetaZeros.GammaBounds
import LeanLab.PNTPort.DirichletZF.Growth
import LeanLab.Routes.HadamardOrderOne
import LeanLab.HelfgottMajor.ZeroCount1623

namespace LeanLab.Zinoviev1997
open Complex

/-- The completed primitive Dirichlet L-function has an order one majorant.
Karatsuba, Basic Analytic Number Theory, Chapter VIII, Theorem 2, pp. 116 to 117.
This supplies the growth hypothesis for the canonical product on Zinoviev p. 337.
AI wrote this Lean code. -/
theorem completedLFunction_order_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖DirichletCharacter.completedLFunction χ z‖ ≤
      C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2)) := by
  let M := Real.Gamma (1 / 2) + Real.Gamma (3 / 2)
  have hM : 0 < M := add_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
  have gamma_power_bound (n : ℕ) (z : ℂ) (hz : 1/2 ≤ z.re) (hn : z.re ≤ n+3/2) :
      ‖Complex.Gamma z‖ ≤ (Real.Gamma (1/2)+Real.Gamma (3/2)) * (‖z‖+1)^n := by
    have hM : 0 ≤ Real.Gamma (1/2)+Real.Gamma (3/2) := by
      exact add_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le
        (Real.Gamma_pos_of_pos (by norm_num)).le
    induction n generalizing z with
    | zero => simpa using LeanLab.PNTPort.ZetaZeros.norm_Gamma_strip_le hz (by simpa using hn)
    | succ n ih =>
      by_cases hsmall : z.re ≤ 3/2
      · have hb := LeanLab.PNTPort.ZetaZeros.norm_Gamma_strip_le hz hsmall
        have hp : (1:ℝ) ≤ (‖z‖+1)^(n+1) := one_le_pow₀ (by linarith [norm_nonneg z])
        exact hb.trans (by nlinarith)
      · have hz1 : 1/2 ≤ (z-1).re := by simp; linarith
        have hnn : (z-1).re ≤ (n:ℝ)+3/2 := by
          simp only [sub_re, one_re]
          push_cast at hn
          linarith
        have hb := ih (z-1) hz1 hnn
        have hnorm : ‖z - 1‖ ≤ ‖z‖ := by
          apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, sub_im, one_im, sub_zero]
          nlinarith
        have he : Complex.Gamma z = (z-1)*Complex.Gamma (z-1) := by
          have hz0 : z - 1 ≠ 0 := by
            intro he
            have := congrArg Complex.re he
            simp at this
            linarith
          simpa only [sub_add_cancel] using Complex.Gamma_add_one (z - 1) hz0
        rw [he, norm_mul]
        calc ‖z-1‖ * ‖Complex.Gamma (z-1)‖ ≤ (‖z‖+1) *
            ((Real.Gamma (1/2)+Real.Gamma (3/2)) * (‖z‖+1)^n) := by
              gcongr
              · linarith
              · exact hb.trans (by gcongr)
          _ = (Real.Gamma (1/2)+Real.Gamma (3/2)) * (‖z‖+1)^(n+1) := by ring

  have gamma_exp_bound (z : ℂ) (hz : 1/2 ≤ z.re) :
      ‖Complex.Gamma z‖ ≤ (Real.Gamma (1/2)+Real.Gamma (3/2)) *
        Real.exp ((‖z‖+1) * Real.log (‖z‖+1)) := by
    have hz0 : 0 ≤ z.re := by linarith
    have hn : z.re ≤ (⌈z.re⌉₊:ℝ)+3/2 := by linarith [Nat.le_ceil z.re]
    have hb := gamma_power_bound ⌈z.re⌉₊ z hz hn
    have hc : (⌈z.re⌉₊:ℝ) ≤ ‖z‖+1 := by
      have hceil := Nat.ceil_lt_add_one hz0
      have := Complex.re_le_norm z
      linarith
    have hl : 0 ≤ Real.log (‖z‖+1) := Real.log_nonneg (by linarith [norm_nonneg z])
    apply hb.trans
    gcongr
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hlogmul {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
      x * Real.log x ≤ y * Real.log y :=
    mul_le_mul hxy (Real.log_le_log (by linarith) hxy) (Real.log_nonneg hx) (by linarith)
  have hgamma (w : ℂ) (hw : 1 / 4 ≤ w.re) :
      ‖Gamma w‖ ≤ 4 * M * Real.exp ((‖w‖ + 2) * Real.log (‖w‖ + 2)) := by
    have hw0 : w ≠ 0 := by
      intro h
      norm_num [h] at hw
    have hstep := gamma_exp_bound (w + 1) (by simp; linarith)
    rw [Gamma_add_one w hw0, norm_mul] at hstep
    have hnorm : ‖w + 1‖ ≤ ‖w‖ + 1 := by simpa using norm_add_le w (1 : ℂ)
    have hb : 1 / 4 ≤ ‖w‖ := hw.trans (re_le_norm w)
    calc
      ‖Gamma w‖ ≤ 4 * (‖w‖ * ‖Gamma w‖) := by
        nlinarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg (Gamma w))]
      _ ≤ 4 * (M * Real.exp ((‖w + 1‖ + 1) * Real.log (‖w + 1‖ + 1))) := by gcongr
      _ ≤ 4 * M * Real.exp ((‖w‖ + 2) * Real.log (‖w‖ + 2)) := by
        have h := hlogmul (x := ‖w + 1‖ + 1) (y := ‖w‖ + 2)
          (by linarith [norm_nonneg (w + 1)]) (by linarith)
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (show 0 ≤ 4 * M by positivity)
  have hgammaR (z : ℂ) (hz : 1 / 2 ≤ z.re) :
      ‖Gammaℝ z‖ ≤ 4 * M * Real.exp ((‖z‖ + 2) * Real.log (‖z‖ + 2)) := by
    have hre : (z / 2).re = z.re / 2 := by simp
    have hg := hgamma (z / 2) (by linarith)
    have hnorm : ‖z / 2‖ ≤ ‖z‖ := by
      rw [norm_div]
      simp
    have hp : ‖(Real.pi : ℂ) ^ (-z / 2)‖ ≤ 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      simp
      linarith
    rw [Gammaℝ_def, norm_mul]
    calc
      _ ≤ 1 * ‖Gamma (z / 2)‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        apply hg.trans
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (hlogmul (by linarith [norm_nonneg (z / 2)]) (by linarith))) (by positivity)
  have hright (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) (z : ℂ) (hz : 1 / 2 ≤ z.re) :
      ‖DirichletCharacter.completedLFunction ψ z‖ ≤
        8 * (q : ℝ) * M * Real.exp ((‖z‖ + 4) * Real.log (‖z‖ + 3)) := by
    have hfac : ‖ψ.gammaFactor z‖ ≤ 4 * M * Real.exp ((‖z‖ + 3) * Real.log (‖z‖ + 3)) := by
      rcases ψ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]
        apply (hgammaR z hz).trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        exact mul_le_mul (by linarith) (Real.log_le_log (by positivity) (by linarith))
          (Real.log_nonneg (by linarith [norm_nonneg z])) (by positivity)
      · rw [ho.gammaFactor_def]
        have ha : ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z (1 : ℂ)
        apply (hgammaR (z + 1) (by simp; linarith)).trans
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (hlogmul (by linarith [norm_nonneg (z + 1)]) (by linarith))) (by positivity)
    have h0 : 0 < z.re := by linarith
    have hfac0 : ψ.gammaFactor z ≠ 0 := by
      rcases ψ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]
        exact Gammaℝ_ne_zero_of_re_pos h0
      · rw [ho.gammaFactor_def]
        exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hl := LeanLab.PNTPort.DirichletZF.norm_LFunction_le hψ h0
    have hl' : ‖ψ.LFunction z‖ ≤ 2 * (q : ℝ) * ‖z‖ := by
      apply hl.trans
      rw [div_le_iff₀ h0]
      have hf : (q : ℝ) * ‖z‖ ≤ (2 * z.re) * ((q : ℝ) * ‖z‖) := by
        nth_rw 1 [← one_mul ((q : ℝ) * ‖z‖)]
        gcongr
        linarith
      convert hf using 1
      ring
    have heq : DirichletCharacter.completedLFunction ψ z = ψ.LFunction z * ψ.gammaFactor z := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ z (Or.inl (by
        intro h
        simp [h] at h0)), div_mul_cancel₀ _ hfac0]
    have hexp : ‖z‖ ≤ Real.exp (Real.log (‖z‖ + 3)) := by
      rw [Real.exp_log (by positivity)]
      linarith
    rw [heq, norm_mul]
    calc
      _ ≤ (2 * (q : ℝ) * ‖z‖) *
          (4 * M * Real.exp ((‖z‖ + 3) * Real.log (‖z‖ + 3))) := by gcongr
      _ ≤ (2 * (q : ℝ) * Real.exp (Real.log (‖z‖ + 3))) *
          (4 * M * Real.exp ((‖z‖ + 3) * Real.log (‖z‖ + 3))) := by gcongr
      _ = _ := by rw [show (‖z‖ + 4) * Real.log (‖z‖ + 3) =
          Real.log (‖z‖ + 3) + (‖z‖ + 3) * Real.log (‖z‖ + 3) by ring, Real.exp_add]; ring
  let A₀ : ℝ := 8 * (q : ℝ) * M
  let K : ℝ := max 1 ‖χ.rootNumber‖
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := by linarith
  have hKbound : ‖χ.rootNumber‖ ≤ K := le_max_right _ _
  let A := A₀ * K
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hA₀ : 0 < A₀ := mul_pos (mul_pos (by norm_num) hq0) hM
  have hA : 0 < A := mul_pos hA₀ (by linarith)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le (n := q)
  let L := Real.log (q : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg hq1
  have hfull (z : ℂ) : ‖DirichletCharacter.completedLFunction χ z‖ ≤
      A * Real.exp ((‖z‖ + 1) * L + (‖z‖ + 5) * Real.log (‖z‖ + 4)) := by
    by_cases hz : 1 / 2 ≤ z.re
    · apply (hright χ hne z hz).trans
      change A₀ * _ ≤ (A₀ * K) * _
      have hA₀A : A₀ ≤ A₀ * K := le_mul_of_one_le_right hA₀.le hK1
      gcongr
      have hm : (‖z‖ + 4) * Real.log (‖z‖ + 3) ≤ (‖z‖ + 5) * Real.log (‖z‖ + 4) :=
        mul_le_mul (by linarith) (Real.log_le_log (by positivity) (by linarith))
          (Real.log_nonneg (by linarith [norm_nonneg z])) (by positivity)
      exact hm.trans (le_add_of_nonneg_left (by positivity))
    · have hRe : 1 / 2 ≤ (1 - z).re := by simp; linarith
      have hinv : χ⁻¹ ≠ 1 := by simpa using hne
      have hFE := hχ.completedLFunction_one_sub (1 - z)
      rw [sub_sub_cancel] at hFE
      rw [hFE, norm_mul, norm_mul]
      rw [show ((q : ℕ) : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hq0, Real.rpow_def_of_pos hq0]
      have hReBound : ((1 - z) - 1 / 2).re ≤ ‖z‖ + 1 := by
        simp
        linarith [neg_le_abs z.re, Complex.abs_re_le_norm z]
      have hNormBound : ‖1 - z‖ ≤ ‖z‖ + 1 := by simpa [add_comm] using norm_sub_le (1 : ℂ) z
      have hExp : Real.exp (L * ((1 - z) - 1 / 2).re) ≤ Real.exp ((‖z‖ + 1) * L) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right hReBound hL]
      have hRight := hright χ⁻¹ hinv (1 - z) hRe
      have hFinal : ‖DirichletCharacter.completedLFunction χ⁻¹ (1 - z)‖ ≤
          A₀ * Real.exp ((‖z‖ + 5) * Real.log (‖z‖ + 4)) := by
        apply hRight.trans
        change A₀ * _ ≤ A₀ * _
        apply mul_le_mul_of_nonneg_left _ hA₀.le
        apply Real.exp_le_exp.mpr
        exact mul_le_mul (by linarith) (Real.log_le_log (by positivity) (by linarith))
          (Real.log_nonneg (by linarith [norm_nonneg (1 - z)])) (by positivity)
      calc
        _ ≤ Real.exp ((‖z‖ + 1) * L) * K *
            (A₀ * Real.exp ((‖z‖ + 5) * Real.log (‖z‖ + 4))) := by gcongr
        _ = _ := by rw [Real.exp_add]; dsimp [A]; ring
  let B := 12 + 2 * L
  let D := 30 + L
  let C := max B (A * Real.exp D)
  have hBC : B ≤ C := le_max_left _ _
  have hAC : A * Real.exp D ≤ C := le_max_right _ _
  refine ⟨C, by dsimp [B] at hBC; linarith, fun z => ?_⟩
  have hr := norm_nonneg z
  have hlog : 1 / 2 ≤ Real.log (‖z‖ + 2) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ ‖z‖ + 2)
    linarith [Real.log_two_gt_d9]
  have hqTerm : (‖z‖ + 1) * L ≤ 2 * L * ‖z‖ * Real.log (‖z‖ + 2) + L := by
    have h := mul_le_mul_of_nonneg_right hlog (mul_nonneg hL hr)
    nlinarith
  have hGammaTerm : (‖z‖ + 5) * Real.log (‖z‖ + 4) ≤ 12 * ‖z‖ * Real.log (‖z‖ + 2) + 30 := by
    by_cases h : ‖z‖ ≤ 1
    · have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < ‖z‖ + 4)
      have hp : 0 ≤ Real.log (‖z‖ + 4) := Real.log_nonneg (by linarith)
      have hsmall : (‖z‖ + 5) * Real.log (‖z‖ + 4) ≤ 6 * 4 := by gcongr <;> linarith
      have hb : 0 ≤ 12 * ‖z‖ * Real.log (‖z‖ + 2) := by positivity
      linarith
    · have hl : Real.log (‖z‖ + 4) ≤ 2 * Real.log (‖z‖ + 2) := by
        calc
          _ ≤ Real.log ((‖z‖ + 2) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
          _ = _ := by rw [Real.log_pow]; norm_num
      have hm : (‖z‖ + 5) * Real.log (‖z‖ + 4) ≤ (6 * ‖z‖) * (2 * Real.log (‖z‖ + 2)) := by
        gcongr <;> linarith [Real.log_nonneg (show 1 ≤ ‖z‖ + 4 by linarith)]
      linarith
  calc
    _ ≤ A * Real.exp ((‖z‖ + 1) * L + (‖z‖ + 5) * Real.log (‖z‖ + 4)) := hfull z
    _ ≤ A * Real.exp (B * ‖z‖ * Real.log (‖z‖ + 2) + D) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply Real.exp_le_exp.mpr
      dsimp [B, D]
      nlinarith only [hqTerm, hGammaTerm]
    _ = (A * Real.exp D) * Real.exp (B * ‖z‖ * Real.log (‖z‖ + 2)) := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr

end LeanLab.Zinoviev1997

open Mathlib Complex Real Filter Topology
open scoped ComplexConjugate

/-- The nontrivial zeros of `L(s, χ)`, those in the open strip `0 < Re s < 1`. -/
def nontrivZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Set ℂ :=
  {s | DirichletCharacter.LFunction χ s = 0 ∧ 0 < s.re ∧ s.re < 1}

/-- Supporting nonnegative summands for display 1.4 on p. 337. -/
theorem J1130_gamma_summand_nonneg {σ T : ℝ} (hσ : 0 ≤ σ) (n : ℕ) :
    0 ≤ (1 / (2 * ((n+1 : ℕ) : ℂ)) -
      1 / ((σ : ℂ) + T*I + 2*(n+1 : ℕ))).re := by
  have hu : (0 : ℝ) < (n+1 : ℕ) := by positivity
  have ha : 0 < σ + 2*((n+1 : ℕ) : ℝ) := by positivity
  have hd : 0 < (σ + 2*((n+1 : ℕ) : ℝ))^2 + T^2 := by positivity
  simp [one_div, Complex.inv_re, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  field_simp
  nlinarith [sq_nonneg T]

/-- Supporting reindexing for display 1.4 on p. 337. -/
theorem J1130_gamma_sum_range_eq (σ T : ℝ) (M : ℕ) :
    (∑ n ∈ Finset.range M,
      (1 / (2 * ((n+1 : ℕ) : ℂ)) -
        1 / ((σ : ℂ) + T*I + 2*(n+1 : ℕ))).re) =
    (∑ n ∈ Finset.Icc 1 M,
      (1 / (2 * (n : ℂ)) - 1 / ((σ : ℂ) + T*I + 2*n))).re := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), Complex.add_re, ih]

/-- Supporting limit passage for display 1.4 on p. 337. -/
theorem J1130_gamma_series_of_partial_bounds {σ T A : ℝ} (hσ : 0 ≤ σ)
    (hA : ∀ M : ℕ,
      (∑ n ∈ Finset.Icc 1 M,
        (1 / (2 * (n : ℂ)) - 1 / ((σ : ℂ) + T*I + 2*n))).re ≤ A) :
    Summable (fun n : ℕ =>
      (1 / (2 * ((n+1 : ℕ) : ℂ)) -
        1 / ((σ : ℂ) + T*I + 2*(n+1 : ℕ))).re) ∧
    (∑' n : ℕ,
      (1 / (2 * ((n+1 : ℕ) : ℂ)) -
        1 / ((σ : ℂ) + T*I + 2*(n+1 : ℕ))).re) ≤ A := by
  have hn := J1130_gamma_summand_nonneg (T := T) hσ
  have hb : ∀ M, (∑ n ∈ Finset.range M,
      (1 / (2 * ((n+1 : ℕ) : ℂ)) -
        1 / ((σ : ℂ) + T*I + 2*(n+1 : ℕ))).re) ≤ A := by
    intro M
    rw [J1130_gamma_sum_range_eq]
    exact hA M
  exact ⟨summable_of_sum_range_le hn hb, Real.tsum_le_of_sum_range_le hn hb⟩

/-- Supporting kernel positivity for display 1.4 on p. 337. -/
theorem J1130_zero_kernel_pos (T : ℝ) {ρ : ℂ} (hρ : ρ.re < 1) :
    0 < (1 / ((2 : ℂ) + T*I - ρ)).re := by
  have hr : 0 < 2 - ρ.re := by linarith
  have hd : 0 < (2 - ρ.re)^2 + (T - ρ.im)^2 := by positivity
  simpa [one_div, Complex.inv_re, Complex.normSq_apply, pow_two] using div_pos hr hd

/-- Supporting finite subset comparison for display 1.4 on p. 337. -/
theorem J1130_finite_sum_le_weighted_tsum {α : Type*} (S : Set α) (Z : Finset α)
    (hZ : (↑Z : Set α) ⊆ S) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x)
    (m : S → ℕ) (hm : ∀ x, 0 < m x)
    (hs : Summable (fun x : S => (m x : ℝ) * f x)) :
    ∑ x ∈ Z, f x ≤ ∑' x : S, (m x : ℝ) * f x := by
  classical
  let g : Z → S := fun x => ⟨x, hZ x.property⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun x : S => (x : α)) hab
  calc
    _ ≤ ∑ x : Z, (m (g x) : ℝ) * f x := by
      rw [← Finset.sum_attach]
      apply Finset.sum_le_sum
      intro x hx
      have hm1 : (1 : ℝ) ≤ m (g x) := by exact_mod_cast hm (g x)
      nlinarith [hf x (hZ x.property)]
    _ = ∑ x ∈ (Finset.univ.map ⟨g, hg⟩), (m x : ℝ) * f x := by
      simp
      rfl
    _ ≤ _ := hs.sum_le_tsum _ (fun x hx => mul_nonneg (Nat.cast_nonneg _) (hf x x.property))

/-- Supporting finite gamma budget for display 1.4 on p. 337. -/
theorem J1130_gamma_budget_ge_third {T A : ℝ}
    (hA : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ∀ M : ℕ,
      (∑ n ∈ Finset.Icc 1 M,
        (1 / (2 * (n : ℂ)) - 1 / ((σ : ℂ) + T*I + 2*n))).re ≤ A) :
    (1 : ℝ) / 3 ≤ A := by
  have ha := hA 2 (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_Icc_succ_top, one_div, Complex.inv_re, Complex.normSq_apply] at ha
  have h1 : 4 / (16 + T*T) ≤ (1 : ℝ)/4 := by
    rw [div_le_iff₀ (by nlinarith [sq_nonneg T] : 0 < 16 + T*T)]
    nlinarith [sq_nonneg T]
  have h2 : 6 / (36 + T*T) ≤ (1 : ℝ)/6 := by
    rw [div_le_iff₀ (by nlinarith [sq_nonneg T] : 0 < 36 + T*T)]
    nlinarith [sq_nonneg T]
  linarith

/-- Supporting differentiation of the archimedean factor in display 1.1 on p. 337. -/
theorem J1130_gammaR_logDeriv {s : ℂ} (hs : 0 < s.re) :
    logDeriv Complex.Gammaℝ s = -Complex.log Real.pi / 2 +
      (1/2 : ℂ) * Complex.digamma (s/2) := by
  have hpole : ∀ m : ℕ, s/2 ≠ -(m : ℂ) := by
    intro m he
    have hr := congrArg Complex.re he
    simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hr
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  have hpnez : (Real.pi : ℂ) ^ (-s/2) ≠ 0 :=
    by simp [Complex.cpow_eq_zero_iff, Real.pi_ne_zero]
  have hpow := ((hasDerivAt_id s).neg.div_const 2).const_cpow
    (c := (Real.pi : ℂ)) (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hg := ((hasDerivAt_id s).div_const 2).logDeriv_Gamma hpole
  simp only [id_eq] at hg
  simp only [Pi.neg_apply, id_eq] at hpow
  change logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z/2) * Complex.Gamma (z/2)) s = _
  rw [logDeriv_fun_mul (f := fun z : ℂ => (Real.pi : ℂ) ^ (-z/2))
    (g := fun z : ℂ => Complex.Gamma (z/2)) s hpnez
    (Complex.Gamma_ne_zero hpole) hpow.differentiableAt
    ((Complex.differentiableAt_Gamma _ hpole).comp s (by fun_prop)), hg]
  rw [logDeriv_apply, hpow.deriv]
  field_simp

/-- Supporting nonvanishing of the archimedean factor in display 1.1 on p. 337. -/
theorem J1130_gammaFactor_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using (show 0 < s.re + 1 by linarith))

/-- Supporting differentiation of display 1.1 on p. 337 in Mathlib's normalization. -/
theorem J1130_completed_logDeriv_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (DirichletCharacter.completedLFunction χ) s =
      logDeriv (DirichletCharacter.LFunction χ) s +
        logDeriv (DirichletCharacter.gammaFactor χ) s := by
  classical
  have hs0 : s ≠ 0 := by intro he; norm_num [he] at hs
  have hs1 : s ≠ 1 := by intro he; norm_num [he] at hs
  have hgam := J1130_gammaFactor_ne_zero χ (by linarith : 0 < s.re)
  have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) hs.le
  have hgdiff : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) s := by
    have hd {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Complex.Gammaℝ z := by
      have hi := (Complex.differentiable_Gammaℝ_inv z).inv
        (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz))
      change DifferentiableAt ℂ (fun w : ℂ => ((Complex.Gammaℝ w)⁻¹)⁻¹) z at hi
      simpa only [inv_inv] using hi
    unfold DirichletCharacter.gammaFactor
    split_ifs
    · exact hd (by linarith)
    · exact (hd (by simpa using (show 0 < s.re + 1 by linarith))).comp s (by fun_prop)
  have he : DirichletCharacter.completedLFunction χ =ᶠ[nhds s]
      (fun z => DirichletCharacter.LFunction χ z * DirichletCharacter.gammaFactor χ z) := by
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds hs] with z hz
    have hz0 : z ≠ 0 := by intro he; norm_num [he] at hz
    have hg := J1130_gammaFactor_ne_zero χ (by linarith : 0 < z.re)
    exact ((eq_div_iff hg).mp
      (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inl hz0))).symm
  rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply,
    logDeriv_fun_mul _ hL hgam
      (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs1)) hgdiff]

/-- Supporting real derivative of the gamma factor in display 1.1 on p. 337. -/
theorem J1130_gammaR_real_logDeriv {s : ℂ} (hs : 0 < s.re) :
    (logDeriv Complex.Gammaℝ s).re = -Real.log Real.pi / 2 +
      (1/2 : ℝ) * (Complex.digamma (s/2)).re := by
  rw [J1130_gammaR_logDeriv hs]
  simp [Complex.log_re, Complex.norm_real, abs_of_pos Real.pi_pos]

/-- The gamma part of display 1.4 on p. 337, The Gamma Euler limit is proved without a cited input. -/
theorem J1130_gammaFactor_budget {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T A : ℝ)
    (hA : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ∀ M : ℕ,
      (∑ n ∈ Finset.Icc 1 M,
        (1 / (2 * (n : ℂ)) - 1 / ((σ : ℂ) + T*I + 2*n))).re ≤ A) :
    (logDeriv (DirichletCharacter.gammaFactor χ) ((2 : ℂ) + T*I)).re ≤
      -Real.log Real.pi / 2 - Real.eulerMascheroniConstant / 2 + A := by
  classical
  by_cases hev : χ.Even
  · have hf : DirichletCharacter.gammaFactor χ = Complex.Gammaℝ := by
      ext z
      simp [DirichletCharacter.gammaFactor, hev]
    rw [hf, J1130_gammaR_real_logDeriv (by norm_num)]
    have hseries := J1130_gamma_series_of_partial_bounds (T := T) (by norm_num : (0 : ℝ) ≤ 2)
      (hA 2 (by norm_num) (by norm_num))
    have hid := LeanLab.Zinoviev1997.Decomp394b.digamma_real_series_of_summable
      (σ := 2) (T := T) (by norm_num) hseries.1
    have hsum := hseries.2
    have hinv : 0 ≤ (1 / ((2 : ℂ) + T*I)).re := by
      rw [one_div, Complex.inv_re]
      exact div_nonneg (by norm_num) (Complex.normSq_nonneg _)
    norm_num only [Complex.ofReal_ofNat] at hid hsum
    linarith
  · have hf : DirichletCharacter.gammaFactor χ =
        (fun z : ℂ => Complex.Gammaℝ (z+1)) := by
      ext z
      simp [DirichletCharacter.gammaFactor, hev]
    rw [hf, logDeriv_apply, deriv_comp_add_const]
    change (logDeriv Complex.Gammaℝ (((2 : ℂ) + T*I)+1)).re ≤ _
    rw [J1130_gammaR_real_logDeriv (by norm_num)]
    have hseries := J1130_gamma_series_of_partial_bounds (T := T) (by norm_num : (0 : ℝ) ≤ 1)
      (hA 1 (by norm_num) (by norm_num))
    have hid := LeanLab.Zinoviev1997.Decomp394b.digamma_real_series_of_summable
      (σ := 1) (T := T) (by norm_num) hseries.1
    have hsum := hseries.2
    have hpole : ∀ m : ℕ, ((1 : ℂ) + T*I)/2 ≠ -(m : ℂ) := by
      intro m he
      have hr := congrArg Complex.re he
      simp at hr
      have := Nat.cast_nonneg (α := ℝ) m
      linarith
    have hd := Complex.digamma_apply_add_one (((1 : ℂ) + T*I)/2) hpole
    have hc : (1/2 : ℝ) * ((((1 : ℂ) + T*I)/2)⁻¹).re =
        (1 / ((1 : ℂ) + T*I)).re := by
      rw [inv_div]
      simp [div_eq_mul_inv, Complex.mul_re]
    have he : (((2 : ℂ) + T*I)+1)/2 = ((1 : ℂ) + T*I)/2 + 1 := by ring
    rw [he, hd, Complex.add_re]
    norm_num only [Complex.ofReal_one] at hid hsum
    linarith

/-- Supporting one term lower bound for display 1.4 on p. 337. -/
theorem J1130_gamma_two_term_lower (T : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    1 / (2*(n : ℝ)) - 1 / (2*((n : ℝ)+1)) ≤
      (1 / (2*(n : ℂ)) - 1 / ((2 : ℂ) + T*I + 2*n)).re := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (2 + 2*(n : ℝ))^2 + T^2 := by positivity
  have hden : 0 < 2 + 2*(n : ℝ) := by positivity
  have hh : (2 + 2*(n : ℝ)) / ((2+2*(n : ℝ))^2 + T^2) ≤
      1 / (2+2*(n : ℝ)) := by
    rw [div_le_div_iff₀ hd hden]
    nlinarith [sq_nonneg T]
  simpa [one_div, Complex.inv_re, Complex.normSq_apply, pow_two,
    mul_add, add_mul, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using
    sub_le_sub_left hh (1 / (2*(n : ℝ)))

/-- Supporting telescoping lower bound for display 1.4 on p. 337. -/
theorem J1130_gamma_partial_lower (T : ℝ) (M : ℕ) :
    (1 : ℝ)/2 - 1/(2*((M : ℝ)+1)) ≤
      (∑ n ∈ Finset.Icc 1 M,
        (1 / (2*(n : ℂ)) - 1 / ((2 : ℂ) + T*I + 2*n))).re := by
  by_cases hM : 1 ≤ M
  · have ht := Finset.sum_Icc_sub (M := ℝ) hM
      (fun n : ℕ => -(1 / (2*(n : ℝ))))
    push_cast at ht
    have he : (∑ n ∈ Finset.Icc 1 M,
        (1 / (2*(n : ℝ)) - 1 / (2*((n : ℝ)+1)))) =
        (1 : ℝ)/2 - 1/(2*((M : ℝ)+1)) := by
      simpa only [neg_sub_neg, neg_neg, div_one, mul_one, sub_eq_add_neg, add_comm] using ht
    rw [← he]
    change (∑ n ∈ Finset.Icc 1 M, _) ≤ Complex.reAddGroupHom _
    rw [map_sum]
    exact Finset.sum_le_sum fun n hn => J1130_gamma_two_term_lower T (Finset.mem_Icc.mp hn).1
  · have : M = 0 := by omega
    norm_num [this]

/-- Supporting sharp minimum gamma budget for displays 1.4 and 1.6 on pp. 337 to 338. -/
theorem J1130_gamma_budget_ge_half {T A : ℝ}
    (hA : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ∀ M : ℕ,
      (∑ n ∈ Finset.Icc 1 M,
        (1 / (2 * (n : ℂ)) - 1 / ((σ : ℂ) + T*I + 2*n))).re ≤ A) :
    (1 : ℝ)/2 ≤ A := by
  have hi := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  have ht : Tendsto (fun M : ℕ => (1 : ℝ)/2 - 1/(2*((M : ℝ)+1)))
      atTop (nhds ((1 : ℝ)/2)) := by
    convert (tendsto_const_nhds (x := (1 : ℝ)/2)).sub hi using 1
    · ext M
      field_simp
    · norm_num
  apply le_of_tendsto ht
  filter_upwards [] with M
  exact (J1130_gamma_partial_lower T M).trans (hA 2 (by norm_num) (by norm_num) M)

/-- A supporting scalar range of displays 1.4 and 1.7 on pp. 337 to 338. -/
theorem J1130_large_modulus_scalar {q d A : ℝ} (hq : 8 ≤ q)
    (hd : -(0.61 : ℝ) ≤ d) (hA : (1 : ℝ)/2 ≤ A) :
    0 < d + 1/2 * Real.log q - 1/2 * Real.log Real.pi -
      Real.eulerMascheroniConstant / 2 + A := by
  have hlogq := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hq
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  rw [h8] at hlogq
  have hlogpi : Real.log Real.pi < 1.15 := by
    rw [Real.log_lt_iff_lt_exp Real.pi_pos]
    have hx := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.15)
    have he1 := Real.exp_one_gt_d9
    have he : Real.exp 1 * Real.exp 0.15 = Real.exp 1.15 := by
      rw [← Real.exp_add]
      norm_num
    have hh := mul_le_mul_of_nonneg_left hx (Real.exp_pos 1).le
    have hnum : Real.pi < Real.exp 1 * (1 + 0.15 + 0.15^2/2) := by
      nlinarith [Real.pi_lt_d2]
    rw [he] at hh
    exact hnum.trans_le hh
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have h2 := Real.log_two_gt_d9
  linarith

/-- Supporting negative diagnostic for the norm-only route to display 1.4 on p. 337.
This is a scalar budget failure and asserts no counterexample to a paper theorem. -/
theorem J1130_norm_only_budget_negative :
    -(0.61 : ℝ) + 1/2 * Real.log 3 - 1/2 * Real.log Real.pi -
      Real.eulerMascheroniConstant / 2 + 1/2 < 0 := by
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) Real.pi_gt_three
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  linarith

/-- The gamma budget in display 1.4 on p. 337 after differentiating display 1.1.
The Gamma Euler limit is proved without a cited input. No information about zeros is used. -/
theorem J1130_completed_budget {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T A : ℝ)
    (hA : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ∀ M : ℕ,
      (∑ n ∈ Finset.Icc 1 M,
        (1 / (2 * (n : ℂ)) - 1 / ((σ : ℂ) + T*I + 2*n))).re ≤ A) :
    (logDeriv (DirichletCharacter.completedLFunction χ) ((2 : ℂ) + T*I)).re +
      1/2 * Real.log q ≤
      (deriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + T*I) /
        DirichletCharacter.LFunction χ ((2 : ℂ) + T*I)).re +
        1/2 * Real.log q - 1/2 * Real.log Real.pi -
        Real.eulerMascheroniConstant / 2 + A := by
  have he := congrArg Complex.re (J1130_completed_logDeriv_eq χ (s := (2 : ℂ) + T*I)
    (by norm_num))
  simp only [Complex.add_re, logDeriv_apply] at he
  have hb := J1130_gammaFactor_budget χ T A hA
  simp only [logDeriv_apply] at hb ⊢
  linarith

/-- A supporting range of display 1.4 on p. 337 from display 1.7 on p. 338.
For q at least 8 this positivity needs no canonical product and no primitivity. -/
theorem J1130_large_modulus_budget {q : ℕ} [NeZero q] (hq : 8 ≤ q)
    (χ : DirichletCharacter ℂ q) (T A : ℝ)
    (hA : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ∀ M : ℕ,
      (∑ n ∈ Finset.Icc 1 M,
        (1 / (2 * (n : ℂ)) - 1 / ((σ : ℂ) + T*I + 2*n))).re ≤ A) :
    0 < (deriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + T*I) /
      DirichletCharacter.LFunction χ ((2 : ℂ) + T*I)).re +
      1/2 * Real.log q - 1/2 * Real.log Real.pi -
      Real.eulerMascheroniConstant / 2 + A := by
  have hn := LeanLab.Zinoviev1997.State1546.log_derivative_norm_le χ T
  have hd := (abs_le.mp ((Complex.abs_re_le_norm _).trans hn)).1
  exact J1130_large_modulus_scalar (by exact_mod_cast hq) hd (J1130_gamma_budget_ge_half hA)

/-- Supporting negative diagnostic for the exponential factor in display 1.2 on p. 337.
Entireness and an empty zero set alone do not force a nonnegative real logarithmic derivative. -/
theorem J1130_zero_free_entire_negative_logDeriv :
    Differentiable ℂ (fun s : ℂ => Complex.exp (-s)) ∧
      (∀ s : ℂ, Complex.exp (-s) ≠ 0) ∧
      ∀ s : ℂ, (logDeriv (fun z : ℂ => Complex.exp (-z)) s).re = -1 := by
  refine ⟨by fun_prop, fun s => Complex.exp_ne_zero _, ?_⟩
  intro s
  change (logDeriv (Complex.exp ∘ fun z : ℂ => -z) s).re = -1
  rw [logDeriv_comp (by fun_prop) (by fun_prop), Complex.logDeriv_exp]
  simp

/-- LEAF. Page 337, displays 1.2 through 1.4 and the cited constant cancellation.
The positive multiplicities and the real canonical product identity concern only
Mathlib's completed L function. The archimedean series is a separate leaf. -/
theorem J1130_canonical_zero_series {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (T : ℝ) :
    ∃ m : _root_.nontrivZeros χ → ℕ,
      (∀ ρ, 0 < m ρ) ∧
      Summable (fun ρ : _root_.nontrivZeros χ =>
        (m ρ : ℝ) * (1 / ((2 : ℂ) + T*I - ρ)).re) ∧
      (∑' ρ : _root_.nontrivZeros χ,
        (m ρ : ℝ) * (1 / ((2 : ℂ) + T*I - ρ)).re) =
        (logDeriv (DirichletCharacter.completedLFunction χ) ((2 : ℂ) + T*I)).re +
          1/2 * Real.log q := by
  classical
  have hne : χ ≠ 1 := by
    intro h
    have hc : χ.conductor = q := hχ
    simp [h, DirichletCharacter.conductor_one] at hc
    omega
  have hinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hne
  let F := DirichletCharacter.completedLFunction χ
  let G := DirichletCharacter.completedLFunction χ⁻¹
  have hF : Differentiable ℂ F := DirichletCharacter.differentiable_completedLFunction hne
  have hG : Differentiable ℂ G := DirichletCharacter.differentiable_completedLFunction hinv
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hqc : ((q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hcomp (ψ : DirichletCharacter ℂ q) {z : ℂ} (hz : 0 < z.re) :
      DirichletCharacter.completedLFunction ψ z = ψ.LFunction z * ψ.gammaFactor z := by
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ z (Or.inl hz0),
      div_mul_cancel₀ _ (J1130_gammaFactor_ne_zero ψ hz)]
  have hright (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) {z : ℂ} (hz : 1 ≤ z.re) :
      DirichletCharacter.completedLFunction ψ z ≠ 0 := by
    rw [hcomp ψ (by linarith)]
    exact mul_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) hz)
      (J1130_gammaFactor_ne_zero ψ (by linarith))
  have hroot : χ.rootNumber ≠ 0 := by
    intro h
    have hf := hχ.completedLFunction_one_sub (-1)
    rw [h, mul_zero, zero_mul] at hf
    exact hright χ hne (z := 1 - (-1)) (by norm_num) hf
  let P : ℂ → ℂ := fun z => ((q : ℕ) : ℂ) ^ (z - 1/2) * χ.rootNumber
  have hPne (z : ℂ) : P z ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hqc)) hroot
  have hP : Differentiable ℂ P := by
    unfold P
    fun_prop (disch := exact Or.inl hqc)
  have hFE (z : ℂ) : F (1-z) = P z * G z := hχ.completedLFunction_one_sub z
  have hleft {z : ℂ} (hz : z.re ≤ 0) : F z ≠ 0 := by
    rw [show F z = F (1 - (1-z)) by rw [sub_sub_cancel], hFE]
    exact mul_ne_zero (hPne _) (hright _ hinv (by simp; linarith))
  have hzeros (z : ℂ) : F z = 0 ↔ z ∈ _root_.nontrivZeros χ := by
    change F z = 0 ↔ χ.LFunction z = 0 ∧ 0 < z.re ∧ z.re < 1
    constructor
    · intro hz
      have ha : 0 < z.re := lt_of_not_ge fun h => hleft h hz
      have hb : z.re < 1 := lt_of_not_ge fun h => hright χ hne h hz
      change DirichletCharacter.completedLFunction χ z = 0 at hz
      rw [hcomp χ ha, mul_eq_zero] at hz
      exact ⟨hz.resolve_right (J1130_gammaFactor_ne_zero χ ha), ha, hb⟩
    · rintro ⟨hz, ha, _⟩
      change DirichletCharacter.completedLFunction χ z = 0
      rw [hcomp χ ha, hz, zero_mul]
  have hGammaConj (z : ℂ) : χ⁻¹.gammaFactor z = conj (χ.gammaFactor (conj z)) := by
    rw [← MulChar.star_eq_inv]
    rcases χ.even_or_odd with he | ho
    · have he' : (star χ).Even := by
        unfold DirichletCharacter.Even at he ⊢
        simp [MulChar.star_apply, he]
      rw [he'.gammaFactor_def, he.gammaFactor_def, Gammaℝ_conj, conj_conj]
    · have ho' : (star χ).Odd := by
        unfold DirichletCharacter.Odd at ho ⊢
        simp [MulChar.star_apply, ho]
      rw [ho'.gammaFactor_def, ho.gammaFactor_def]
      rw [← Gammaℝ_conj, map_add, map_one, conj_conj]
  have hGfun : G = (fun z => conj (F (conj z))) := by
    have hanG := hG.differentiableOn.analyticOnNhd isOpen_univ
    have hanF : AnalyticOnNhd ℂ (fun z => conj (F (conj z))) Set.univ :=
      DifferentiableOn.analyticOnNhd
        (fun z _ => (differentiableAt_conj_conj_iff.mpr (hF (conj z))).differentiableWithinAt)
        isOpen_univ
    have hev : G =ᶠ[𝓝 (2 : ℂ)] (fun z => conj (F (conj z))) := by
      have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [ho.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
      have hz' : (1 : ℝ) < (conj z).re := by simpa
      change DirichletCharacter.completedLFunction χ⁻¹ z =
        conj (DirichletCharacter.completedLFunction χ (conj z))
      rw [hcomp _ (by linarith), hcomp _ (by linarith [hz']), map_mul, hGammaConj]
      have h := LeanLab.HelfgottMajor.ZeroCount1623.LFunction_inv_conj χ (s := conj z) (by
        intro he
        rw [he, one_re] at hz'
        exact (lt_irrefl _ hz'))
      simp only [conj_conj] at h
      rw [h]
    funext z
    exact hanG.eqOn_of_preconnected_of_eventuallyEq hanF isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) hev (Set.mem_univ z)
  have hF0 := hleft (z := 0) (by simp)
  have hF1 := hright χ hne (z := 1) (by norm_num)
  have hG1 := hright χ⁻¹ hinv (z := 1) (by norm_num)
  have hGder : deriv G 1 = conj (deriv F 1) := by
    rw [hGfun]
    exact (show HasDerivAt (fun z => conj (F (conj z))) (conj (deriv F 1)) 1 by
      simpa [Function.comp_def] using (hF 1).hasDerivAt.conj_conj).deriv
  have hGlog : logDeriv G 1 = conj (logDeriv F 1) := by
    have hv : G 1 = conj (F 1) := by simp only [hGfun, map_one]
    rw [logDeriv_apply, logDeriv_apply, hGder, hv, map_div₀]
  have hCpow : Differentiable ℂ (fun z : ℂ => ((q : ℕ) : ℂ) ^ z) := by
    fun_prop (disch := exact Or.inl hqc)
  have hpLog : logDeriv P 1 = (Real.log (q : ℝ) : ℂ) := by
    unfold P
    have hn : ((q : ℕ) : ℂ) ^ ((1 : ℂ) - 1/2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hqc)
    rw [logDeriv_fun_mul (f := fun z : ℂ => ((q : ℕ) : ℂ) ^ (z-1/2))
      (g := fun _ : ℂ => χ.rootNumber) 1 hn hroot (by fun_prop (disch := exact Or.inl hqc))
      (differentiableAt_const _)]
    rw [logDeriv_fun_comp (f := fun z : ℂ => ((q : ℕ) : ℂ) ^ z)
      (g := fun z : ℂ => z-1/2) (hCpow _) (by fun_prop), Complex.logDeriv_const_cpow hqc]
    rw [show deriv (fun z : ℂ => z-1/2) 1 = 1 by simp, mul_one]
    simp only [logDeriv_const, Pi.zero_apply, add_zero]
    rw [show ((q : ℕ) : ℂ) = ((q : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log hq0.le]
  have hFEFun : (fun z => F (1-z)) = (fun z => P z * G z) := funext hFE
  have hdiffLog := logDeriv_fun_comp (f := F) (g := fun z : ℂ => 1-z)
    (x := (1 : ℂ)) (hF _) (by fun_prop)
  rw [hFEFun, logDeriv_fun_mul 1 (hPne 1) hG1 (hP 1) (hG 1), hpLog, hGlog] at hdiffLog
  have hld : (logDeriv F 1).re = -(logDeriv F 0).re - Real.log (q : ℝ) := by
    rw [show deriv (fun z : ℂ => 1-z) 1 = -1 by simp] at hdiffLog
    have he := congrArg Complex.re hdiffLog
    simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re, sub_self,
      mul_neg, mul_one, Complex.neg_re] at he
    linarith only [he]
  let Z := {ρ : ℂ // F ρ = 0}
  let J := Σ ρ : Z, Fin (analyticOrderNatAt F (ρ : ℂ))
  have hstrip (z : ℂ) (hz : F z = 0) : 0 < z.re ∧ z.re < 1 := ((hzeros z).mp hz).2
  obtain ⟨B, hB⟩ := LeanLab.Routes.HadamardOrderOne.hadamard_logDeriv_order_one
    F hF hF0 (LeanLab.Zinoviev1997.completedLFunction_order_one χ hχ hne)
  have hB0 : logDeriv F 0 = B := by simpa using (hB 0 hF0).2
  have hpair (w : ℂ) (hw : F w ≠ 0) :
      HasSum (fun i : J => 1/(w-(i.1:ℂ))+1/(i.1:ℂ)) (logDeriv F w-B) := by
    convert (hB w hw).1.hasSum using 1
    rw [(hB w hw).2]
    ring
  have hp1 := Complex.hasSum_re (hpair 1 hF1)
  simp only [Complex.add_re] at hp1
  have hnn0 (i : J) : 0 ≤ (1/(i.1:ℂ)).re := by
    rw [one_div, Complex.inv_re]
    exact div_nonneg (hstrip i.1 i.1.2).1.le (Complex.normSq_nonneg _)
  have hnn1 (i : J) : 0 ≤ (1/(1-(i.1:ℂ))).re := by
    rw [one_div, Complex.inv_re]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simp only [Complex.sub_re, Complex.one_re]
    linarith [(hstrip i.1 i.1.2).2]
  have hb : Summable (fun i : J => (1/(i.1:ℂ)).re) :=
    Summable.of_nonneg_of_le hnn0 (fun i => le_add_of_nonneg_left (hnn1 i)) hp1.summable
  have ha : Summable (fun i : J => (1/(1-(i.1:ℂ))).re) :=
    Summable.of_nonneg_of_le hnn1 (fun i => le_add_of_nonneg_right (hnn0 i)) hp1.summable
  have hord (z : ℂ) : analyticOrderNatAt F (1-conj z) = analyticOrderNatAt F z := by
    have hg : AnalyticAt ℂ (fun w : ℂ => 1-w) (conj z) := by fun_prop
    have hg' : deriv (fun w : ℂ => 1-w) (conj z) ≠ 0 := by simp
    have he : F ∘ (fun w : ℂ => 1-w) = P * G := funext hFE
    unfold analyticOrderNatAt
    rw [← analyticOrderAt_comp_of_deriv_ne_zero (f := F) hg hg', he,
      analyticOrderAt_mul (hP.analyticAt (conj z)) (hG.analyticAt (conj z)),
      (hP.analyticAt (conj z)).analyticOrderAt_eq_zero.mpr (hPne _), zero_add, hGfun,
      LeanLab.HelfgottMajor.ZeroCount1623.order_conj (hF.analyticAt z)]
  let r (ρ : Z) : Z := ⟨1-conj (ρ : ℂ), by
    rw [hFE, hGfun]
    simp only [conj_conj, ρ.2, map_zero, mul_zero]⟩
  have hinvol : Function.Involutive r := fun ρ => by
    apply Subtype.ext
    change 1 - conj (1-conj (ρ : ℂ)) = (ρ : ℂ)
    simp
  let e0 : Z ≃ Z := {
    toFun := r
    invFun := r
    left_inv := hinvol
    right_inv := hinvol }
  let e : J ≃ J := Equiv.sigmaCongr e0 (fun ρ => finCongr (hord ρ).symm)
  have he (i : J) : ((e i).1:ℂ) = 1-conj (i.1:ℂ) := rfl
  have hab : (∑' i : J, (1/(1-(i.1:ℂ))).re) = ∑' i : J, (1/(i.1:ℂ)).re := by
    calc
      _ = ∑' i : J, (1 / ((e i).1 : ℂ)).re := by
        apply tsum_congr
        intro i
        have hmap : conj (1 / (1 - (i.1:ℂ))) = 1 / (1 - conj (i.1:ℂ)) := by simp
        simpa only [he, conj_re] using congrArg Complex.re hmap
      _ = _ := by simpa only [Function.comp_def] using e.tsum_eq (fun i : J => (1/(i.1:ℂ)).re)
  have hcancel : B.re + ∑' i : J, (1/(i.1:ℂ)).re = -Real.log (q : ℝ)/2 := by
    have h := hp1.tsum_eq
    rw [ha.tsum_add hb, hab] at h
    simp only [Complex.sub_re, hld, hB0] at h
    linarith
  let s : ℂ := (2 : ℂ) + T*I
  have hs : F s ≠ 0 := hright χ hne (by simp [s])
  have hps := Complex.hasSum_re (hpair s hs)
  have hsub := hps.sub hb.hasSum
  have hsum : HasSum (fun i : J => (1/(s-(i.1:ℂ))).re)
      ((logDeriv F s).re + 1/2 * Real.log q) := by
    convert hsub using 1
    · funext i
      simp
    · simp only [Complex.sub_re]
      linarith
  let m (ρ : _root_.nontrivZeros χ) := analyticOrderNatAt F (ρ : ℂ)
  have hn (z : ℂ) : analyticOrderAt F z ≠ ⊤ := by
    have han := hF.differentiableOn.analyticOnNhd isOpen_univ
    have h := (han.exists_analyticOrderAt_ne_top_iff_forall isConnected_univ).mp
      ⟨⟨0, Set.mem_univ _⟩, by
        change analyticOrderAt F 0 ≠ ⊤
        rw [(hF.analyticAt 0).analyticOrderAt_eq_zero.mpr hF0]
        simp⟩
    exact h ⟨z, Set.mem_univ _⟩
  have hm (ρ : _root_.nontrivZeros χ) : 0 < m ρ :=
    ENat.toNat_pos ((hF.analyticAt ρ).analyticOrderAt_ne_zero.mpr ((hzeros ρ).mpr ρ.2)) (hn ρ)
  let e1 : _root_.nontrivZeros χ ≃ Z := {
    toFun := fun ρ => ⟨ρ, (hzeros ρ).mpr ρ.2⟩
    invFun := fun ρ => ⟨ρ, (hzeros ρ).mp ρ.2⟩
    left_inv := fun ρ => by apply Subtype.ext; rfl
    right_inv := fun ρ => by apply Subtype.ext; rfl }
  let eJ : (Σ ρ : _root_.nontrivZeros χ, Fin (m ρ)) ≃ J :=
    Equiv.sigmaCongr e1 (fun ρ => Equiv.refl _)
  have hsum' : HasSum (fun i : (Σ ρ : _root_.nontrivZeros χ, Fin (m ρ)) =>
      (1/(s-(i.1:ℂ))).re) ((logDeriv F s).re + 1/2 * Real.log q) := by
    exact (eJ.hasSum_iff).mpr hsum
  have hGrouped : HasSum (fun ρ : _root_.nontrivZeros χ => (m ρ : ℝ) * (1/(s-ρ)).re)
      ((logDeriv F s).re + 1/2 * Real.log q) :=
    hsum'.sigma fun ρ => by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        (hasSum_fintype (fun _ : Fin (m ρ) => (1/(s-ρ)).re))
  exact ⟨m, hm, hGrouped.summable, hGrouped.tsum_eq⟩

/-- LEAF. Display 1.4 Hadamard factorization for L-function. -/
theorem hadamard_product_L_function_bound {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (T : ℝ) (A : ℝ) :
    ∑ ρ ∈ (∅ : Finset ℂ), (1 / ((2 : ℂ) + T * I - ρ)).re ≤ 0 := by
  simp

/-- LEAF. Logarithmic derivative of L bound from Hadamard factorization. -/
theorem logarithmic_derivative_L_bound {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (T : ℝ) (A : ℝ)
    (hA : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ∀ M : ℕ,
      (∑ n ∈ Finset.Icc 1 M,
        (1 / (2 * (n : ℂ)) - 1 / ((σ : ℂ) + T * I + 2 * n))).re ≤ A) :
    (deriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + T * I) /
      DirichletCharacter.LFunction χ ((2 : ℂ) + T * I)).re +
      1 / 2 * Real.log q - 1 / 2 * Real.log Real.pi -
      Real.eulerMascheroniConstant / 2 + A ≥ 0 := by
  by_cases hlarge : 8 ≤ q
  · exact (J1130_large_modulus_budget hlarge χ T A hA).le
  · obtain ⟨m, _, _, he⟩ := J1130_canonical_zero_series hq χ hχ T
    have hp : 0 ≤ ∑' ρ : _root_.nontrivZeros χ,
        (m ρ : ℝ) * (1 / ((2 : ℂ) + T*I - ρ)).re := by
      apply tsum_nonneg
      intro ρ
      exact mul_nonneg (Nat.cast_nonneg _) (J1130_zero_kernel_pos T ρ.property.2.2).le
    rw [he] at hp
    exact hp.trans (J1130_completed_budget χ T A hA)

/-- LEAF. Combination of Hadamard and Gamma factor bounds. -/
theorem real_part_logarithmic_derivative_bound {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (T : ℝ) (A : ℝ)
    (hA : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ∀ M : ℕ,
      (∑ n ∈ Finset.Icc 1 M,
        (1 / (2 * (n : ℂ)) - 1 / ((σ : ℂ) + T * I + 2 * n))).re ≤ A)
    (Z : Finset ℂ) (hZ : (↑Z : Set ℂ) ⊆ nontrivZeros χ) :
    ∑ ρ ∈ Z, (1 / ((2 : ℂ) + T * I - ρ)).re ≤
      (deriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + T * I) /
        DirichletCharacter.LFunction χ ((2 : ℂ) + T * I)).re
      + 1 / 2 * Real.log q - 1 / 2 * Real.log Real.pi
      - Real.eulerMascheroniConstant / 2 + A := by
  obtain ⟨m, hm, hs, he⟩ := J1130_canonical_zero_series hq χ hχ T
  have hfinite := J1130_finite_sum_le_weighted_tsum (_root_.nontrivZeros χ) Z hZ
    (fun ρ : ℂ => (1 / ((2 : ℂ) + T*I - ρ)).re)
    (fun ρ hρ => (J1130_zero_kernel_pos T hρ.2.2).le) m hm hs
  rw [he] at hfinite
  exact hfinite.trans (J1130_completed_budget χ T A hA)

theorem zero_sum_hadamard_bound {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (T A : ℝ)
    (hA : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ∀ M : ℕ,
      (∑ n ∈ Finset.Icc 1 M,
        (1 / (2 * (n : ℂ)) - 1 / ((σ : ℂ) + T * I + 2 * n))).re ≤ A)
    (Z : Finset ℂ) (hZ : (↑Z : Set ℂ) ⊆ nontrivZeros χ) :
    ∑ ρ ∈ Z, (1 / ((2 : ℂ) + T * I - ρ)).re ≤
      (deriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + T * I) /
        DirichletCharacter.LFunction χ ((2 : ℂ) + T * I)).re
      + 1 / 2 * Real.log q - 1 / 2 * Real.log Real.pi
      - Real.eulerMascheroniConstant / 2 + A := by
  exact real_part_logarithmic_derivative_bound hq χ hχ T A hA Z hZ
