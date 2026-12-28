import LeanLab.ChirreHagen2025.ZeroBounds122
import LeanLab.ChirreHagen2025.Decomp377d
import LeanLab.ChirreHagen2025.SqrtSixZetaBound
import LeanLab.PNTPort.ExplicitPsi1.Nontrivial

/-!
Chirre and Hagen, arXiv 2512.23534 pages 3 and 4, Lemma 2.2 part 1.
The real-part Hadamard formula is an explicit input.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ChirreHagen2025.ZeroKernelHadamard

open ZeroBounds122 LeanLab.PNTPort.ExplicitPsi1

/-- Chirre and Hagen page 3, equation 2.4. Group the absolutely convergent real
sum over nontrivial zeros by analytic multiplicity under RH. -/
theorem weighted_zeroKernel_hasSum (hRH : RiemannHypothesis) (a t : ℝ) (L : ℝ)
    (hS : HasSum (fun i : Σ ρ : Zall, Fin (analyticOrderNatAt riemannZeta (ρ : ℂ)) =>
      (1 / ((a + 1 / 2 : ℝ) + t * Complex.I - (i.1 : ℂ))).re) L) :
    HasSum (fun ρ => a * zeroKernel (a ^ 2) t ρ) L := by
  classical
  let e : {ρ : ℂ // riemannZeta ρ = 0 ∧ ρ.re = 1 / 2} ≃ Zall :=
    { toFun := fun ρ => ⟨ρ, by
        rw [Zall_eq]
        exact ⟨ρ.2.1, by rw [ρ.2.2]; norm_num, by rw [ρ.2.2]; norm_num⟩⟩
      invFun := fun ρ => ⟨ρ, by
        have hz : riemannZeta (ρ : ℂ) = 0 ∧ 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 :=
          (Set.ext_iff.mp Zall_eq (ρ : ℂ)).mp ρ.2
        exact ⟨hz.1, hRH _ hz.1 (by
          rintro ⟨n, hn⟩
          have he := congrArg Complex.re hn
          simp at he
          linarith [hz.2.1, Nat.cast_nonneg (α := ℝ) n]) (by
          intro h
          rw [h] at hz
          simpa using hz.2.2)⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  refine e.symm.hasSum_iff.mp (hS.sigma (fun ρ => ?_))
  change HasSum (fun _ : Fin (analyticOrderNatAt riemannZeta (ρ : ℂ)) =>
      (1 / ((a + 1 / 2 : ℝ) + t * Complex.I - (ρ : ℂ))).re)
    (a * zeroKernel (a ^ 2) t (e.symm ρ))
  convert hasSum_fintype (fun _ : Fin (analyticOrderNatAt riemannZeta (ρ : ℂ)) =>
    (1 / ((a + 1 / 2 : ℝ) + t * Complex.I - (ρ : ℂ))).re) using 1
  have hρ : (ρ : ℂ).re = 1 / 2 := (e.symm ρ).2.2
  have he (d : ℝ) : (1 / ((a : ℂ) + d * Complex.I)).re = a / (a ^ 2 + d ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp [pow_two]
  have hsub : ((a + 1 / 2 : ℝ) : ℂ) + t * Complex.I - (ρ : ℂ) =
      (a : ℂ) + (t - (ρ : ℂ).im) * Complex.I := by
    apply Complex.ext <;> simp [hρ]
  rw [hsub, ← Complex.ofReal_sub, he]
  simp [zeroKernel, e, nsmul_eq_mul]
  ring

/-- Chirre and Hagen page 4, the numerical margin in equation 2.5 at
the real part equal to the square root of six plus one half. -/
theorem sqrt_six_correction_nonpos (t : ℝ) (ht : 4 ≤ |t|) :
    0.1739 - Real.log (2 * Real.pi) / 2 +
      (Real.sqrt 6 + 5 / 2) ^ 2 / (4 * t ^ 2) +
      (Real.sqrt 6 - 1 / 2) / ((Real.sqrt 6 - 1 / 2) ^ 2 + t ^ 2) ≤ 0 := by
  have hq : Real.sqrt (6 : ℝ) < 2.45 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hq0 : 0 ≤ Real.sqrt (6 : ℝ) := Real.sqrt_nonneg _
  have ht2 : (16 : ℝ) ≤ t ^ 2 := by
    rw [← sq_abs]
    norm_num at ⊢
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ht 2
    norm_num at h
    exact h
  have hgam : (Real.sqrt 6 + 5 / 2) ^ 2 / (4 * t ^ 2) ≤ (4.95 : ℝ) ^ 2 / 64 := by
    have hn : (Real.sqrt 6 + 5 / 2) ^ 2 ≤ (4.95 : ℝ) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    exact (div_le_div_of_nonneg_right hn (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
  have hpole : (Real.sqrt 6 - 1 / 2) / ((Real.sqrt 6 - 1 / 2) ^ 2 + t ^ 2) ≤ (1.95 : ℝ) / 16 := by
    refine (div_le_div_of_nonneg_right (show Real.sqrt 6 - 1 / 2 ≤ (1.95 : ℝ) by linarith) (by positivity :
      0 ≤ (Real.sqrt 6 - 1 / 2) ^ 2 + t ^ 2)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith [Real.pi_gt_three] :
    (4 : ℝ) ≤ 2 * Real.pi)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
  norm_num at hlog hgam hpole ⊢
  linarith only [hlog, hgam, hpole, Real.log_two_gt_d9]

/-- Chirre and Hagen page 4, equation 2.5 specialized as in the proof of
equation 2.2. Supply the real-part Hadamard sum and the real-axis numerical estimate. -/
theorem zeroKernel_six_of_hadamard (hRH : RiemannHypothesis) (t : ℝ) (ht : 4 ≤ |t|)
    (hζ : (deriv riemannZeta ((Real.sqrt 6 + 1 / 2 : ℝ) + t * Complex.I) /
      riemannZeta ((Real.sqrt 6 + 1 / 2 : ℝ) + t * Complex.I)).re ≤ 0.1739)
    (hS : let s : ℂ := (Real.sqrt 6 + 1 / 2 : ℝ) + t * Complex.I
          HasSum (fun i : Σ ρ : Zall, Fin (analyticOrderNatAt riemannZeta (ρ : ℂ)) =>
            (1 / (s - (i.1 : ℂ))).re)
            ((logDeriv riemannZeta s).re + (1 / (s - 1)).re - Real.log Real.pi / 2 +
              (Complex.digamma (s / 2 + 1)).re / 2)) :
    Summable (zeroKernel 6 t) ∧
      (∑' ρ, zeroKernel 6 t ρ) ≤ Real.log |t| / (2 * Real.sqrt 6) := by
  let a := Real.sqrt (6 : ℝ)
  let s : ℂ := (a + 1 / 2 : ℝ) + t * Complex.I
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have haSq : a ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsRe : s.re = a + 1 / 2 := by simp [s]
  have hsIm : s.im = t := by simp [s]
  have ht0 : t ≠ 0 := by
    intro he
    norm_num [he] at ht
  have hsum := weighted_zeroKernel_hasSum hRH a t _ hS
  rw [haSq] at hsum
  have hsummed := hsum.tsum_eq
  rw [tsum_mul_left] at hsummed
  have hGamma := Decomp377d.gamma_log_derivative (s / 2 + 1)
    (by simp [hsRe]; linarith : (1 / 4 : ℝ) ≤ (s / 2 + 1).re)
  have hlog := Decomp377d.shifted_log_norm s (by linarith) (by rwa [hsIm])
  have hpsi : (Complex.digamma (s / 2 + 1)).re ≤
      Real.log |t| - Real.log 2 + (a + 5 / 2) ^ 2 / (2 * t ^ 2) := by
    rw [Complex.digamma_def, logDeriv_apply]
    apply hGamma.trans
    simpa only [hsRe, hsIm, show a + 1 / 2 + 2 = a + 5 / 2 by ring] using hlog
  have hpole : (1 / (s - 1)).re = (a - 1 / 2) / ((a - 1 / 2) ^ 2 + t ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hsRe, hsIm, Complex.one_re, Complex.one_im,
      sub_zero]
    ring
  have hlog2pi := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) Real.pi_ne_zero
  have hc := sqrt_six_correction_nonpos t ht
  have hb : a * (∑' ρ, zeroKernel 6 t ρ) ≤ Real.log |t| / 2 := by
    rw [hpole, logDeriv_apply] at hsummed
    have hz : (deriv riemannZeta s / riemannZeta s).re ≤ 0.1739 := hζ
    have he : (a + 5 / 2) ^ 2 / (2 * t ^ 2) / 2 = (a + 5 / 2) ^ 2 / (4 * t ^ 2) := by ring
    change 0.1739 - Real.log (2 * Real.pi) / 2 + (a + 5 / 2) ^ 2 / (4 * t ^ 2) +
      (a - 1 / 2) / ((a - 1 / 2) ^ 2 + t ^ 2) ≤ 0 at hc
    linarith only [hsummed, hz, hpsi, hlog2pi, hc, he]
  refine ⟨?_, ?_⟩
  · have hscaled := hsum.summable.mul_left a⁻¹
    convert hscaled using 1
    funext ρ
    field_simp
  · exact (le_div_iff₀ (mul_pos (by norm_num) ha)).2 (by nlinarith [hb])

/-- Chirre and Hagen pages 3 and 4, Lemma 2.2 part 1.
The finite numerical certificate supplies the estimate on the correct vertical line. -/
theorem kernel_six_bound_of_hadamard (hRH : RiemannHypothesis) (t : ℝ) (ht : 4 ≤ |t|)
    (hS : let s : ℂ := (Real.sqrt 6 + 1 / 2 : ℝ) + t * Complex.I
          HasSum (fun i : Σ ρ : Zall, Fin (analyticOrderNatAt riemannZeta (ρ : ℂ)) =>
            (1 / (s - (i.1 : ℂ))).re)
            ((logDeriv riemannZeta s).re + (1 / (s - 1)).re - Real.log Real.pi / 2 +
              (Complex.digamma (s / 2 + 1)).re / 2)) :
    Summable (zeroKernel 6 t) ∧
      (∑' ρ, zeroKernel 6 t ρ) ≤ Real.log |t| / (2 * Real.sqrt 6) :=
  zeroKernel_six_of_hadamard hRH t ht (SqrtSixZetaBound.zeta_logDeriv_re_sqrt_six_le t) hS

/-- Chirre and Hagen pages 3 and 4, the real fractional sum with the shifted
digamma and the positive pole. The supplied HasSum controls convergence. -/
theorem critical_line_fractional_sum_eq (hRH : RiemannHypothesis) (s : ℂ)
    (hS : HasSum (fun i : Σ ρ : Zall, Fin (analyticOrderNatAt riemannZeta (ρ : ℂ)) =>
      (1 / (s - (i.1 : ℂ))).re)
      ((logDeriv riemannZeta s).re + (1 / (s - 1)).re - Real.log Real.pi / 2 +
        (Complex.digamma (s / 2 + 1)).re / 2)) :
    (∑' ρ : {z : ℂ // riemannZeta z = 0 ∧ z.re = 1 / 2},
      (analyticOrderNatAt riemannZeta ρ : ℝ) * (s.re - 1 / 2) /
      ((s.re - 1 / 2) ^ 2 + (s.im - (ρ : ℂ).im) ^ 2)) =
      (logDeriv riemannZeta s).re + (1 / (s - 1)).re - Real.log Real.pi / 2 +
        (Complex.digamma (s / 2 + 1)).re / 2 := by
  have hs : (((s.re - 1 / 2 : ℝ) + 1 / 2 : ℝ) : ℂ) + s.im * Complex.I = s := by
    rw [sub_add_cancel]
    exact Complex.re_add_im s
  have hsum := weighted_zeroKernel_hasSum hRH (s.re - 1 / 2) s.im _
    (by rwa [hs])
  rw [← hsum.tsum_eq]
  congr 1
  funext ρ
  unfold zeroKernel
  ring

/-- Chirre and Hagen page 4, equation 2.5, with the printed positive pole term.
The explicit real-part identity is the analytic premise. -/
theorem fractional_sum_upper_of_hadamard (hRH : RiemannHypothesis) (s : ℂ)
    (hRe : 1 / 2 < s.re) (hIm : s.im ≠ 0)
    (hS : HasSum (fun i : Σ ρ : Zall, Fin (analyticOrderNatAt riemannZeta (ρ : ℂ)) =>
      (1 / (s - (i.1 : ℂ))).re)
      ((logDeriv riemannZeta s).re + (1 / (s - 1)).re - Real.log Real.pi / 2 +
        (Complex.digamma (s / 2 + 1)).re / 2)) :
    (∑' ρ : {z : ℂ // riemannZeta z = 0 ∧ z.re = 1 / 2},
      (analyticOrderNatAt riemannZeta ρ : ℝ) * (s.re - 1 / 2) /
      ((s.re - 1 / 2) ^ 2 + (s.im - (ρ : ℂ).im) ^ 2)) ≤
    (deriv riemannZeta s / riemannZeta s).re +
      Real.log |s.im| / 2 - Real.log (2 * Real.pi) / 2 +
      (s.re + 2) ^ 2 / (4 * s.im ^ 2) + (s.re - 1) / ((s.re - 1) ^ 2 + s.im ^ 2) := by
  rw [critical_line_fractional_sum_eq hRH s hS, logDeriv_apply]
  have hΓ := Decomp377d.gamma_log_derivative (s / 2 + 1)
    (by simp; linarith : (1 / 4 : ℝ) ≤ (s / 2 + 1).re)
  have hlog := Decomp377d.shifted_log_norm s (by linarith) hIm
  have hpsi : (Complex.digamma (s / 2 + 1)).re ≤ Real.log |s.im| - Real.log 2 +
      (s.re + 2) ^ 2 / (2 * s.im ^ 2) := by
    rw [Complex.digamma_def, logDeriv_apply]
    exact hΓ.trans hlog
  have hpole : (1 / (s - 1)).re = (s.re - 1) / ((s.re - 1) ^ 2 + s.im ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    ring
  have hfactor : (s.re + 2) ^ 2 / (2 * s.im ^ 2) / 2 = (s.re + 2) ^ 2 / (4 * s.im ^ 2) := by
    ring
  rw [hpole, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
  linarith only [hpsi, hfactor]

end LeanLab.ChirreHagen2025.ZeroKernelHadamard
