import LeanLab.HelfgottMajor.BacklundCount746

/-!
An argument bound on the two straight edges of the Backlund path.
Helfgott Part I page 73, the integral defining the argument term.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Backlund746
open Complex Set
open BookZeroS1127 SplitS1Backlund362

/-- Zeta has positive real part along the vertical path at real part two. -/
theorem zeta_re_pos_vertical (t : ℝ) : 0 < (riemannZeta (2 + (t : ℂ) * I)).re := by
  let s : ℂ := 2 + (t : ℂ) * I
  let f (n : ℕ) := 1 / (n : ℂ) ^ s
  have hre : s.re = 2 := by norm_num [s, Complex.mul_re]
  have hs : 1 < s.re := by rw [hre]; norm_num
  have hne : s ≠ 0 := by intro h; rw [h, zero_re] at hre; norm_num at hre
  have hsum : Summable f := Complex.summable_one_div_nat_cpow.mpr hs
  have hI : ∑ n ∈ Finset.range 2, f n = 1 := by
    simp [Finset.sum_range_succ, f, zero_cpow hne]
  have htail : riemannZeta s - 1 = ∑' n, f (n + 2) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs, ← hsum.sum_add_tsum_nat_add 2, hI, add_sub_cancel_left]
  have hnorm (n : ℕ) : ‖f (n + 2)‖ = 1 / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    dsimp only [f]
    rw [norm_div, norm_one, ← Complex.ofReal_natCast (n + 2),
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrealI : ∑ n ∈ Finset.range 2, (1 : ℝ) / (n : ℝ) ^ 2 = 1 := by
    norm_num [Finset.sum_range_succ]
  have hrealTail : (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
    have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add 2
    rw [hasSum_zeta_two.tsum_eq, hrealI] at h
    linarith
  have hn : ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    rw [htail, ← hrealTail, ← tsum_congr hnorm]
    apply norm_tsum_le_tsum_norm
    simpa only [hnorm] using (summable_nat_add_iff 2).mpr hasSum_zeta_two.summable
  have hπ : Real.pi ^ 2 / 6 - 1 < 1 := by
    have hh := pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (by norm_num : (2 : ℕ) ≠ 0)
    nlinarith
  have h := (Complex.abs_re_le_norm (riemannZeta s - 1)).trans_lt (hn.trans_lt hπ)
  rw [sub_re, one_re] at h
  change 0 < (riemannZeta s).re
  linarith [(abs_lt.mp h).1]

/-- Positivity along the horizontal edge keeps the argument term within one half. -/
theorem zetaS_abs_lt_half_of_re_pos {T : ℝ} (hT : 0 < T)
    (htop : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 → 0 < (riemannZeta ((σ : ℂ) + (T : ℂ) * I)).re) :
    |zetaS T| < 1 / 2 := by
  let V (t : ℝ) : ℂ := 2 + (t : ℂ) * I
  let H (σ : ℝ) : ℂ := (σ : ℂ) + (T : ℂ) * I
  let U : Set ℂ := {s | 0 < s.re ∧ s ≠ 1 ∧ riemannZeta s ≠ 0}
  have hpre (t : ℝ) : 0 < (riemannZeta (V t)).re := zeta_re_pos_vertical t
  have hpos (σ : ℝ) (hσ : σ ∈ Set.uIcc (1 / 2 : ℝ) 2) : 0 < (riemannZeta (H σ)).re := by
    rw [Set.uIcc_of_le (by norm_num)] at hσ
    exact htop σ hσ.1 hσ.2
  have hvU (t : ℝ) : V t ∈ U := by
    have hv : (V t).re = 2 := by simp [V]
    refine ⟨by rw [hv]; norm_num, ?_, ?_⟩
    · intro h
      rw [h, one_re] at hv
      norm_num at hv
    · intro h
      have hp := hpre t
      rw [h, zero_re] at hp
      exact (lt_irrefl 0) hp
  have hhU (σ : ℝ) (hσ : σ ∈ Set.uIcc (1 / 2 : ℝ) 2) : H σ ∈ U := by
    have hr : (H σ).re = σ := by simp [H]
    have hi : (H σ).im = T := by simp [H]
    have ha : 1 / 2 ≤ σ := by rw [Set.uIcc_of_le (by norm_num)] at hσ; exact hσ.1
    refine ⟨by rw [hr]; linarith, ?_, ?_⟩
    · intro h
      rw [h, one_im] at hi
      exact hT.ne' hi.symm
    · intro h
      have hp := hpos σ hσ
      rw [h, zero_re] at hp
      exact (lt_irrefl 0) hp
  have hD (s : ℂ) (hs : s ∈ U) (hp : 0 < (riemannZeta s).re) :
      HasDerivAt (fun w : ℂ => Complex.log (riemannZeta w)) (logDeriv riemannZeta s) s := by
    have h := (Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl hp))).comp s
      (differentiableAt_riemannZeta hs.2.1).hasDerivAt
    exact h.congr_deriv (by rw [logDeriv_apply]; ring)
  have hvD (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.log (riemannZeta (V t)))
      (logDeriv riemannZeta (V t) * I) t := by
    have hv : HasDerivAt V I t := by
      simpa [V] using (((hasDerivAt_id t).ofReal_comp).mul_const I).const_add 2
    simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
      (hD (V t) (hvU t) (hpre t)).scomp t hv
  have hhD (σ : ℝ) (hσ : σ ∈ Set.uIcc (1 / 2 : ℝ) 2) :
      HasDerivAt (fun σ : ℝ => Complex.log (riemannZeta (H σ))) (logDeriv riemannZeta (H σ)) σ := by
    have hh : HasDerivAt H 1 σ := by
      simpa [H] using ((hasDerivAt_id σ).ofReal_comp).add_const ((T : ℂ) * I)
    simpa only [Function.comp_def, smul_eq_mul, one_mul] using
      (hD (H σ) (hhU σ hσ) (hpos σ hσ)).scomp σ hh
  have hvint : (∫ t in (0 : ℝ)..T, logDeriv riemannZeta (V t) * I) =
      Complex.log (riemannZeta (V T)) - Complex.log (riemannZeta (V 0)) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hvD t)
      (ii_vert cont_D T hvU)
  have hhint : (∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (H σ)) =
      Complex.log (riemannZeta (H 2)) - Complex.log (riemannZeta (H (1 / 2))) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hhD (ii_horiz cont_D T hhU)
  have he : V T = H 2 := by norm_num [V, H]
  have hzero : (Complex.log (riemannZeta (V 0))).im = 0 := by
    rw [Complex.log_im, Complex.arg_eq_zero_iff]
    refine ⟨(hpre 0).le, ?_⟩
    have h : riemannZeta (V 0) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by simp [V, riemannZeta_two]
    rw [h, ofReal_im]
  have hpath : zetaS T = (riemannZeta (H (1 / 2))).arg / Real.pi := by
    unfold zetaS
    change ((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (V t) * I) -
      (∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (H σ))).im / Real.pi = _
    rw [hvint, hhint, he, sub_im, sub_im, sub_im, hzero]
    simp only [Complex.log_im]
    ring
  rw [hpath, abs_div, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  have hp : 0 < (riemannZeta (H (1 / 2))).re := htop _ le_rfl (by norm_num)
  convert Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp) using 1
  ring

end LeanLab.HelfgottMajor.Backlund746
