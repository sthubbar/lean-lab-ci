/-
burst-20261122 S124, step feed1122-DecompJ521-p2. P0014 Proposition 4.8, page 46, displays 4.51
and 4.52, for η(t) = t^2 e^(-t^2/2), split along its proof on page 46: Lemma 4.1 with the norms of
display 4.50, Lemma 4.4 as applied on page 46, and Lemma 4.7 on page 45, then the arithmetic of
page 46. The zero sums are written with G_δ(ρ) = F_δ(ρ + 2), display 4.44, where F_δ is the lab
Mellin transform SplitGaussian123.gaussianMellin of e^(-t^2/2) e(δt).
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.HelfgottArcs.DecompJ521LeavesProp48
import LeanLab.HelfgottMajor.Gamma503
import LeanLab.HelfgottMajor.Lemma41Terms
import LeanLab.HelfgottMajor.Lemma41Frontier1122
import LeanLab.HelfgottArcs.T2AuxX7m4q

namespace LeanLab.HelfgottArcs.DecompJ521LeavesProp48S124Prop48
open Real MeasureTheory Set Filter
open LeanLab.HelfgottArcs LeanLab.HelfgottMajor LeanLab.HelfgottArcs.DecompJ521LeavesProp48
open scoped Topology Interval FourierTransform ENNReal

/-- A zero contribution G_δ(ρ) x^ρ for η(t) = t^2 e^(-t^2/2), with G_δ(s) = F_δ(s + 2) by
P0014 display 4.44 on page 44, counted with analytic multiplicity as in display 4.1. -/
noncomputable def zeroTermT2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ x : ℝ) (ρ : ℂ) : ℂ :=
  analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ •
    (SplitGaussian123.gaussianMellin δ (ρ + 2) * (x : ℂ) ^ ρ)

/-- The sum of display 4.1 over the non-trivial zeros of height at most T, P0014 page 46, the
part bounded by Lemma 4.4. -/
noncomputable def lowZerosT2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ x T : ℝ) : ℂ :=
  ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
    0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}, zeroTermT2 χ δ x ρ.val

/-- The sum of display 4.1 over the non-trivial zeros of height above T, P0014 page 46, the
part bounded by Lemma 4.7. -/
noncomputable def highZerosT2 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ x T : ℝ) : ℂ :=
  ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
    0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, zeroTermT2 χ δ x ρ.val


/-! ### Private helpers for the t^2 weight, chat tag z9r4 -/

private theorem gaussianMellin_uniform_wide_all_z9r4 :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (s : ℂ), 1 / 2 ≤ s.re → s.re ≤ 8 →
      ‖SplitGaussian123.gaussianMellin δ s‖ ≤ B := by
  have hint1 : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2))
      (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      (s := -(1 / 2 : ℝ)) (by norm_num)
    refine h.congr_fun ?_ measurableSet_Ioi
    intro x _
    simp only [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
  have hint2 : IntegrableOn (fun x : ℝ => x ^ (7 : ℝ) * Real.exp (-x ^ 2 / 2))
      (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      (s := (7 : ℝ)) (by norm_num)
    refine h.congr_fun ?_ measurableSet_Ioi
    intro x _
    simp only [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
  set g : ℝ → ℝ := fun x =>
    x ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2) +
      x ^ (7 : ℝ) * Real.exp (-x ^ 2 / 2) with hg
  have hsum : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    rw [hg]
    exact hint1.add hint2
  refine ⟨∫ x in Set.Ioi (0 : ℝ), g x,
    setIntegral_nonneg measurableSet_Ioi ?_, ?_⟩
  · intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have h1 : (0 : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
    have h2 : (0 : ℝ) ≤ x ^ (7 : ℝ) := Real.rpow_nonneg hx0.le _
    have h3 : (0 : ℝ) < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
    have h4 : (0 : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2) := mul_nonneg h1 h3.le
    have h5 : (0 : ℝ) ≤ x ^ (7 : ℝ) * Real.exp (-x ^ 2 / 2) := mul_nonneg h2 h3.le
    rw [hg]
    linarith
  · intro δ s hs1 hs2
    refine (Gaussian269.mellin_norm_le δ s).trans ?_
    have hint : IntegrableOn (fun x : ℝ => x ^ (s.re - 1) * Real.exp (-x ^ 2 / 2))
        (Set.Ioi (0 : ℝ)) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
        (s := s.re - 1) (by linarith)
      refine h.congr_fun ?_ measurableSet_Ioi
      intro x _
      simp only [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
    refine setIntegral_mono_on hint hsum measurableSet_Ioi ?_
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hlo : (0 : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
    have hhi : (0 : ℝ) ≤ x ^ (7 : ℝ) := Real.rpow_nonneg hx0.le _
    have hexp : (0 : ℝ) < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
    have hkey : x ^ (s.re - 1) ≤ x ^ (-(1 / 2 : ℝ)) + x ^ (7 : ℝ) := by
      rcases le_or_gt x 1 with h1 | h1
      · have hle : x ^ (s.re - 1) ≤ x ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hx0 h1 (by linarith)
        linarith
      · have hle : x ^ (s.re - 1) ≤ x ^ (7 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
        linarith
    have hfac : x ^ (s.re - 1) * Real.exp (-x ^ 2 / 2) ≤
        (x ^ (-(1 / 2 : ℝ)) + x ^ (7 : ℝ)) * Real.exp (-x ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hkey hexp.le
    rw [hg]
    calc x ^ (s.re - 1) * Real.exp (-x ^ 2 / 2)
        ≤ (x ^ (-(1 / 2 : ℝ)) + x ^ (7 : ℝ)) * Real.exp (-x ^ 2 / 2) := hfac
      _ = x ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2) +
          x ^ (7 : ℝ) * Real.exp (-x ^ 2 / 2) := by ring
private theorem gaussianMellin_recurrence_norm_z9r4 (δ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    ‖SplitGaussian123.gaussianMellin δ s‖ * ‖s‖ ≤
      ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ +
        ‖(2 * π * Complex.I * δ : ℂ)‖ * ‖SplitGaussian123.gaussianMellin δ (s + 1)‖ := by
  have h := Continuation457.gaussian_mellin_recurrence δ s hs
  change s * SplitGaussian123.gaussianMellin δ s =
    SplitGaussian123.gaussianMellin δ (s + 2) -
      (2 * π * Complex.I * δ) * SplitGaussian123.gaussianMellin δ (s + 1) at h
  have he : ‖SplitGaussian123.gaussianMellin δ s‖ * ‖s‖ =
      ‖s * SplitGaussian123.gaussianMellin δ s‖ := by
    rw [norm_mul, mul_comm]
  rw [he, h]
  calc ‖SplitGaussian123.gaussianMellin δ (s + 2) -
        (2 * π * Complex.I * δ) * SplitGaussian123.gaussianMellin δ (s + 1)‖
      ≤ ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ +
        ‖(2 * π * Complex.I * δ) * SplitGaussian123.gaussianMellin δ (s + 1)‖ := norm_sub_le _ _
    _ = ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ +
        ‖(2 * π * Complex.I * δ : ℂ)‖ * ‖SplitGaussian123.gaussianMellin δ (s + 1)‖ := by rw [norm_mul]
private theorem gaussianMellin_decay_step_z9r4 (δ : ℝ) {B c : ℝ}
    (hB : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 8 →
      ‖SplitGaussian123.gaussianMellin δ z‖ ≤ B)
    (hcD : ‖(2 * π * Complex.I * δ : ℂ)‖ ≤ c) {s : ℂ}
    (hs1 : 1 / 2 ≤ s.re) (hs2 : s.re ≤ 4) :
    ‖SplitGaussian123.gaussianMellin δ s‖ * ‖s‖ * |s.im| ≤ (B + c * B) * (1 + c) := by
  have hc0 : (0 : ℝ) ≤ c := le_trans (norm_nonneg _) hcD
  have hs0 : 0 < s.re := by linarith
  have hB0 : (0 : ℝ) ≤ B := le_trans (norm_nonneg _) (hB s hs1 (by linarith))
  have hshift : ∀ k : ℕ, k ≤ 4 →
      ‖SplitGaussian123.gaussianMellin δ (s + (k : ℂ))‖ ≤ B := by
    intro k hk
    refine hB _ ?_ ?_
    · have hr : (s + (k : ℂ)).re = s.re + (k : ℝ) := by simp
      rw [hr]; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    · have hr : (s + (k : ℂ)).re = s.re + (k : ℝ) := by simp
      have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk
      rw [hr]; linarith
  have h1 : ‖SplitGaussian123.gaussianMellin δ (s + 1)‖ ≤ B := by simpa using hshift 1 (by norm_num)
  have h2 : ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ ≤ B := by simpa using hshift 2 (by norm_num)
  have h3 : ‖SplitGaussian123.gaussianMellin δ (s + 3)‖ ≤ B := by simpa using hshift 3 (by norm_num)
  have h4 : ‖SplitGaussian123.gaussianMellin δ (s + 4)‖ ≤ B := by simpa using hshift 4 (by norm_num)
  have e31 : (s + 1) + 2 = s + 3 := by ring
  have e21 : (s + 1) + 1 = s + 2 := by ring
  have e42 : (s + 2) + 2 = s + 4 := by ring
  have e32 : (s + 2) + 1 = s + 3 := by ring
  have hr1 : (0 : ℝ) < (s + 1).re := by
    have hh : (s + 1).re = s.re + 1 := by simp
    linarith
  have hr2 : (0 : ℝ) < (s + 2).re := by
    have hh : (s + 2).re = s.re + 2 := by simp
    linarith
  have r1 : ‖SplitGaussian123.gaussianMellin δ (s + 1)‖ * ‖s + 1‖ ≤
      ‖SplitGaussian123.gaussianMellin δ (s + 3)‖ +
        c * ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ := by
    have h := gaussianMellin_recurrence_norm_z9r4 δ (s := s + 1) hr1
    rw [e31, e21] at h
    have hcG : ‖(2 * π * Complex.I * δ : ℂ)‖ *
        ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ ≤
        c * ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ :=
      mul_le_mul_of_nonneg_right hcD (norm_nonneg _)
    linarith [h, hcG]
  have r2 : ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ * ‖s + 2‖ ≤
      ‖SplitGaussian123.gaussianMellin δ (s + 4)‖ +
        c * ‖SplitGaussian123.gaussianMellin δ (s + 3)‖ := by
    have h := gaussianMellin_recurrence_norm_z9r4 δ (s := s + 2) hr2
    rw [e42, e32] at h
    have hcG : ‖(2 * π * Complex.I * δ : ℂ)‖ *
        ‖SplitGaussian123.gaussianMellin δ (s + 3)‖ ≤
        c * ‖SplitGaussian123.gaussianMellin δ (s + 3)‖ :=
      mul_le_mul_of_nonneg_right hcD (norm_nonneg _)
    linarith [h, hcG]
  have abs_im_le_norm : ∀ k : ℕ, |s.im| ≤ ‖s + (k : ℂ)‖ := by
    intro k
    have him : (s + (k : ℂ)).im = s.im := by simp
    rw [← him]
    exact Complex.abs_im_le_norm _
  have n1 : ‖SplitGaussian123.gaussianMellin δ (s + 1)‖ * |s.im| ≤ B + c * B := by
    have him : |s.im| ≤ ‖s + 1‖ := by simpa using abs_im_le_norm 1
    have hb : ‖SplitGaussian123.gaussianMellin δ (s + 1)‖ * ‖s + 1‖ ≤ B + c * B := by
      linarith [r1, mul_le_mul_of_nonneg_left h2 hc0]
    exact (mul_le_mul_of_nonneg_left him (norm_nonneg _)).trans hb
  have n2 : ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ * |s.im| ≤ B + c * B := by
    have him : |s.im| ≤ ‖s + 2‖ := by simpa using abs_im_le_norm 2
    have hb : ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ * ‖s + 2‖ ≤ B + c * B := by
      linarith [r2, mul_le_mul_of_nonneg_left h3 hc0]
    exact (mul_le_mul_of_nonneg_left him (norm_nonneg _)).trans hb
  have r0 : ‖SplitGaussian123.gaussianMellin δ s‖ * ‖s‖ ≤
      ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ +
        c * ‖SplitGaussian123.gaussianMellin δ (s + 1)‖ := by
    have h := gaussianMellin_recurrence_norm_z9r4 δ (s := s) hs0
    have hcG : ‖(2 * π * Complex.I * δ : ℂ)‖ *
        ‖SplitGaussian123.gaussianMellin δ (s + 1)‖ ≤
        c * ‖SplitGaussian123.gaussianMellin δ (s + 1)‖ :=
      mul_le_mul_of_nonneg_right hcD (norm_nonneg _)
    linarith [h, hcG]
  have hmul : ‖SplitGaussian123.gaussianMellin δ s‖ * ‖s‖ * |s.im| ≤
      ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ * |s.im| +
        c * (‖SplitGaussian123.gaussianMellin δ (s + 1)‖ * |s.im|) := by
    have h := mul_le_mul_of_nonneg_right r0 (abs_nonneg s.im)
    calc ‖SplitGaussian123.gaussianMellin δ s‖ * ‖s‖ * |s.im| ≤
        (‖SplitGaussian123.gaussianMellin δ (s + 2)‖ +
          c * ‖SplitGaussian123.gaussianMellin δ (s + 1)‖) * |s.im| := h
      _ = ‖SplitGaussian123.gaussianMellin δ (s + 2)‖ * |s.im| +
          c * (‖SplitGaussian123.gaussianMellin δ (s + 1)‖ * |s.im|) := by ring
  have hY : (0 : ℝ) ≤ B + c * B := by nlinarith
  calc ‖SplitGaussian123.gaussianMellin δ s‖ * ‖s‖ * |s.im|
      ≤ (B + c * B) + c * (B + c * B) := by
        linarith [hmul, n2, mul_le_mul_of_nonneg_left n1 hc0]
    _ = (B + c * B) * (1 + c) := by ring
private theorem gaussianMellin_decay_wide_all_z9r4 (D : ℝ) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (δ : ℝ), |δ| ≤ D → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 4 → ∀ t : ℝ,
      ‖SplitGaussian123.gaussianMellin δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        K / (1 + t ^ 2) := by
  obtain ⟨B, hB0, hB⟩ := gaussianMellin_uniform_wide_all_z9r4
  set c : ℝ := 2 * π * D with hcdef
  have hc0 : (0 : ℝ) ≤ c := by rw [hcdef]; positivity
  have hnorm_le : ∀ δ : ℝ, |δ| ≤ D → ‖(2 * π * Complex.I * δ : ℂ)‖ ≤ c := by
    intro δ hδ
    have : ‖(2 * π * Complex.I * δ : ℂ)‖ = 2 * π * |δ| := by
      rw [norm_mul, norm_mul, norm_mul]
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [this, hcdef]
    nlinarith [pi_pos]
  have hY : (0 : ℝ) ≤ (B + c * B) * (1 + c) := by
    have : (0 : ℝ) ≤ B + c * B := by nlinarith
    have : (0 : ℝ) ≤ 1 + c := by linarith
    exact mul_nonneg ‹(0 : ℝ) ≤ B + c * B› ‹(0 : ℝ) ≤ 1 + c›
  refine ⟨2 * ((B + c * B) * (1 + c)) + 2 * B + 1, by linarith, ?_⟩
  intro δ hδ σ hσ1 hσ2 t
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsr : s.re = σ := by rw [hsdef]; simp
  have hsi : s.im = t := by rw [hsdef]; simp
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
  by_cases ht : 1 ≤ |t|
  · have hstep := gaussianMellin_decay_step_z9r4 δ (hB δ) (hnorm_le δ hδ)
      (s := s) (by rw [hsr]; exact hσ1) (by rw [hsr]; exact hσ2)
    have ht2 : (1 : ℝ) ≤ t ^ 2 := by
      have hs := sq_abs t
      nlinarith [abs_nonneg t]
    have hnorm : ‖SplitGaussian123.gaussianMellin δ s‖ * t ^ 2 ≤ (B + c * B) * (1 + c) := by
      have hle : t ^ 2 ≤ ‖s‖ * |s.im| := by
        have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
        have hsq : t ^ 2 = |s.im| ^ 2 := by rw [← hsi, ← sq_abs]
        rw [hsq, sq]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg s.im)
      calc ‖SplitGaussian123.gaussianMellin δ s‖ * t ^ 2
          ≤ ‖SplitGaussian123.gaussianMellin δ s‖ * (‖s‖ * |s.im|) :=
            mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        _ = ‖SplitGaussian123.gaussianMellin δ s‖ * ‖s‖ * |s.im| := by ring
        _ ≤ (B + c * B) * (1 + c) := hstep
    have h2le : 1 + t ^ 2 ≤ 2 * t ^ 2 := by linarith
    calc ‖SplitGaussian123.gaussianMellin δ s‖ * (1 + t ^ 2)
        ≤ ‖SplitGaussian123.gaussianMellin δ s‖ * (2 * t ^ 2) :=
          mul_le_mul_of_nonneg_left h2le (norm_nonneg _)
      _ = 2 * (‖SplitGaussian123.gaussianMellin δ s‖ * t ^ 2) := by ring
      _ ≤ 2 * ((B + c * B) * (1 + c)) := by linarith
      _ ≤ 2 * ((B + c * B) * (1 + c)) + 2 * B + 1 := by linarith
  · have ht1 : |t| < 1 := lt_of_not_ge ht
    have ht2 : t ^ 2 < 1 := by
      have hs := sq_abs t
      nlinarith [abs_nonneg t]
    have hBs : ‖SplitGaussian123.gaussianMellin δ s‖ ≤ B := by
      refine hB δ s ?_ ?_
      · rw [hsr]; linarith
      · rw [hsr]; linarith
    have hfac : 1 + t ^ 2 ≤ 2 := by linarith
    calc ‖SplitGaussian123.gaussianMellin δ s‖ * (1 + t ^ 2)
        ≤ B * (1 + t ^ 2) := mul_le_mul_of_nonneg_right hBs (by positivity)
      _ ≤ B * 2 := by nlinarith
      _ ≤ 2 * ((B + c * B) * (1 + c)) + 2 * B + 1 := by linarith
private theorem hasDerivAt_gaussianMellin_delta_z9r4 (d : ℝ) (ρ : ℂ) (hρ : 0 < ρ.re) :
    HasDerivAt (fun u : ℝ => SplitGaussian123.gaussianMellin u ρ)
      ((2 * π * Complex.I) * SplitGaussian123.gaussianMellin d (ρ + 1)) d := by
  let F : ℝ → ℝ → ℂ := fun u t =>
    (t : ℂ) ^ (ρ - 1) * ((Real.exp (-t ^ 2 / 2) : ℂ) * e (u * t))
  let F' : ℝ → ℝ → ℂ := fun u t =>
    (2 * π * Complex.I) * ((t : ℂ) ^ ρ * ((Real.exp (-t ^ 2 / 2) : ℂ) * e (u * t)))
  have hdef : ∀ u : ℝ, SplitGaussian123.gaussianMellin u ρ =
      ∫ t in Set.Ioi (0 : ℝ), F u t := by
    intro u
    simp only [SplitGaussian123.gaussianMellin, mellin, F, smul_eq_mul]
  have hFint : IntegrableOn (F d) (Set.Ioi (0 : ℝ)) := by
    have h := Gaussian269.mellin_integrable d ρ hρ
    simpa only [F, smul_eq_mul] using h
  have hcont : ∀ u : ℝ, ContinuousOn (fun t : ℝ => F u t) (Set.Ioi (0 : ℝ)) := by
    intro u
    have hc1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (ρ - 1)) (Set.Ioi (0 : ℝ)) :=
      Complex.continuous_ofReal.continuousOn.cpow_const
        (fun t ht => Complex.ofReal_mem_slitPlane.mpr ht)
    have hc2 : Continuous (fun t : ℝ => (Real.exp (-t ^ 2 / 2) : ℂ) * e (u * t)) := by
      unfold e; fun_prop
    exact hc1.mul hc2.continuousOn
  have hF'cont : ContinuousOn (fun t : ℝ => F' d t) (Set.Ioi (0 : ℝ)) := by
    have hc1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ ρ) (Set.Ioi (0 : ℝ)) :=
      Complex.continuous_ofReal.continuousOn.cpow_const
        (fun t ht => Complex.ofReal_mem_slitPlane.mpr ht)
    have hc2 : Continuous (fun t : ℝ => (Real.exp (-t ^ 2 / 2) : ℂ) * e (d * t)) := by
      unfold e; fun_prop
    exact continuousOn_const.mul (hc1.mul hc2.continuousOn)
  let bound : ℝ → ℝ := fun t => (2 * π) * (t ^ ρ.re * Real.exp (-t ^ 2 / 2))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      (s := ρ.re) (by linarith)
    have hb : IntegrableOn (fun t : ℝ => t ^ ρ.re * Real.exp (-t ^ 2 / 2)) (Set.Ioi (0 : ℝ)) := by
      refine h.congr_fun ?_ measurableSet_Ioi
      intro t _
      simp only [show -(1 / 2 : ℝ) * t ^ 2 = -t ^ 2 / 2 by ring]
    exact hb.const_mul (2 * π)
  have hphase_deriv (u t : ℝ) :
      HasDerivAt (fun v : ℝ => e (v * t)) ((2 * π * Complex.I * (t : ℂ)) * e (u * t)) u := by
    have hlin : HasDerivAt (fun v : ℝ => (v : ℂ) * (t : ℂ)) (t : ℂ) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (t : ℂ)
    have hcomp := hlin.const_mul (2 * π * Complex.I) |>.cexp
    have hfun : (fun v : ℝ => e (v * t)) =
        (fun v : ℝ => Complex.exp (2 * π * Complex.I * ((v : ℂ) * (t : ℂ)))) := by
      funext v
      simp only [e]
      congr 1
      push_cast
      ring
    rw [hfun]
    convert hcomp using 1
    have hexp_eq : Complex.exp (2 * π * Complex.I * ((u : ℂ) * (t : ℂ))) = e (u * t) := by
      simp only [e]
      congr 1
      push_cast
      ring
    rw [hexp_eq]
    ring
  have hderiv (u t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun v : ℝ => F v t) (F' u t) u := by
    have hph := hphase_deriv u t
    have hprod := hph.const_mul ((t : ℂ) ^ (ρ - 1) * (Real.exp (-t ^ 2 / 2) : ℂ))
    convert hprod using 1
    · funext v
      simp only [F, Pi.mul_apply, mul_assoc]
    · simp only [F', F]
      have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have hpow : (t : ℂ) ^ (ρ - 1) * (t : ℂ) = (t : ℂ) ^ ρ := by
        calc (t : ℂ) ^ (ρ - 1) * (t : ℂ)
            = (t : ℂ) ^ (ρ - 1) * (t : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
          _ = (t : ℂ) ^ ((ρ - 1) + 1) := (Complex.cpow_add _ _ htne).symm
          _ = (t : ℂ) ^ ρ := by congr 1; ring
      have hval : (2 * π * Complex.I) * ((t : ℂ) ^ ρ *
            ((Real.exp (-t ^ 2 / 2) : ℂ) * e (u * t))) =
          (t : ℂ) ^ (ρ - 1) * (Real.exp (-t ^ 2 / 2) : ℂ) *
            ((2 * π * Complex.I * (t : ℂ)) * e (u * t)) := by
        rw [← hpow]
        ring
      exact hval
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ u ∈ Metric.ball d 1, ‖F' u t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
    have ht0 : 0 < t := ht
    have hnorm_e : ‖e (u * t)‖ = 1 := by simp [e, Complex.norm_exp, Complex.mul_re]
    have hpow_norm : ‖(t : ℂ) ^ ρ‖ = t ^ ρ.re :=
      Complex.norm_cpow_eq_rpow_re_of_pos ht0 ρ
    have hexp_norm : ‖(Real.exp (-t ^ 2 / 2) : ℂ)‖ = Real.exp (-t ^ 2 / 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2pi : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
      have hcast : ((2 * π : ℝ) : ℂ) = (2 * π : ℂ) := by push_cast; ring
      calc ‖(2 * π * Complex.I : ℂ)‖ = ‖((2 * π : ℝ) : ℂ) * Complex.I‖ := by
            congr 1
            rw [hcast]
        _ = ‖((2 * π : ℝ) : ℂ)‖ * ‖Complex.I‖ := norm_mul _ _
        _ = 2 * π := by
            rw [Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have hEe : ‖((Real.exp (-t ^ 2 / 2) : ℂ) * e (u * t))‖ = Real.exp (-t ^ 2 / 2) := by
      rw [norm_mul, hexp_norm, hnorm_e, mul_one]
    simp only [F', bound]
    rw [norm_mul, h2pi, norm_mul, hpow_norm, hEe]
  have hF_meas : ∀ᶠ u in nhds d,
      AEStronglyMeasurable (F u) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with u
    exact (hcont u).aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' d) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hF'cont.aestronglyMeasurable measurableSet_Ioi
  have hderiv_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ u ∈ Metric.ball d 1, HasDerivAt (fun v : ℝ => F v t) (F' u t) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
    exact hderiv u t ht
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (x₀ := d) (s := Metric.ball d 1)
    (Metric.ball_mem_nhds d one_pos) hF_meas hFint hF'_meas h_bound hbound_int hderiv_ae
  have hval : (∫ t, F' d t ∂(volume.restrict (Set.Ioi (0 : ℝ)))) =
      (2 * π * Complex.I) * SplitGaussian123.gaussianMellin d (ρ + 1) := by
    have hgauss : SplitGaussian123.gaussianMellin d (ρ + 1) =
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ρ *
          ((Real.exp (-t ^ 2 / 2) : ℂ) * e (d * t)) := by
      simp only [SplitGaussian123.gaussianMellin, mellin, smul_eq_mul]
      congr 1
      funext t
      congr 2
      ring
    rw [hgauss]
    rw [← integral_const_mul]
  have hfun : (fun u : ℝ => ∫ t, F u t ∂(volume.restrict (Set.Ioi (0 : ℝ)))) =
      (fun u : ℝ => SplitGaussian123.gaussianMellin u ρ) := by
    funext u
    exact (hdef u).symm
  rw [hval] at hres
  simpa only [hfun] using hres.2
private theorem etaHeart_ratio_hasDerivAt_z9r4 (n : ℕ) (x : ℝ) (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun s : ℝ => etaHeart ((n : ℝ) / (x * Real.exp s)))
      (etaT2 ((n : ℝ) / (x * Real.exp y))) y := by
  by_cases hn : n = 0
  · subst n
    simpa [etaHeart, etaT2] using hasDerivAt_const y (0 : ℝ)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  set u : ℝ → ℝ := fun s => (n : ℝ) / (x * Real.exp s) with hu_def
  have hu_pos : 0 < u y := by
    dsimp [u]
    positivity
  have hu_deriv : HasDerivAt u (- u y) y := by
    have hden : HasDerivAt (fun s : ℝ => x * Real.exp s) (x * Real.exp y) y := by
      simpa [mul_comm] using (Real.hasDerivAt_exp y).const_mul x
    have hden_ne : x * Real.exp y ≠ 0 := by positivity
    have hdiv := (hasDerivAt_const y (n : ℝ)).div hden hden_ne
    have hval : (0 * (x * Real.exp y) - (n : ℝ) * (x * Real.exp y)) /
        (x * Real.exp y) ^ 2 = - u y := by
      dsimp [u]
      field_simp [hden_ne]
      ring
    convert hdiv using 1
    exact hval.symm
  have hloc : (fun z : ℝ => etaHeart z) =ᶠ[nhds (u y)]
      (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu_pos] with z hz
    have hz' : (0 : ℝ) < z := hz
    rw [etaHeart, if_pos hz']
  have hExpDeriv : HasDerivAt (fun z : ℝ => Real.exp (-z ^ 2 / 2))
      ((-u y) * Real.exp (-(u y) ^ 2 / 2)) (u y) := by
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * u y) (u y) := by
      simpa using hasDerivAt_pow 2 (u y)
    have hinner : HasDerivAt (fun z : ℝ => -(z ^ 2) / 2) (- (u y)) (u y) := by
      have h := (hsq.neg).div_const 2
      have hval : (-(2 * u y)) / 2 = - (u y) := by ring
      rwa [hval] at h
    simpa [mul_comm] using hinner.exp
  have heta : HasDerivAt etaHeart ((-u y) * Real.exp (-(u y) ^ 2 / 2)) (u y) :=
    hExpDeriv.congr_of_eventuallyEq hloc
  have hcomp := heta.comp y hu_deriv
  have hfun_eq : (fun s : ℝ => etaHeart ((n : ℝ) / (x * Real.exp s))) =
      (fun z : ℝ => etaHeart z) ∘ u := rfl
  have hpower : ((-u y) * Real.exp (-(u y) ^ 2 / 2)) * (-u y) =
      etaT2 (((n : ℝ) / (x * Real.exp y))) := by
    rw [etaT2, if_pos hu_pos]
    ring
  have hfinal : HasDerivAt (fun s : ℝ => etaHeart ((n : ℝ) / (x * Real.exp s)))
      (((-u y) * Real.exp (-(u y) ^ 2 / 2)) * (-u y)) y := by
    rw [hfun_eq]
    exact hcomp
  exact hfinal.congr_deriv hpower
private theorem hasDerivAt_cpow_curve_z9r4 (x : ℝ) (hx : 0 < x) (ρ : ℂ) (hρ : 0 < ρ.re)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((x * Real.exp s : ℝ) : ℂ) ^ ρ)
      (ρ * ((x * Real.exp t : ℝ) : ℂ) ^ ρ) t := by
  have hy : (0 : ℝ) < x * Real.exp t := by positivity
  have hbase : HasDerivAt (fun s : ℝ => x * Real.exp s) (x * Real.exp t) t := by
    simpa [mul_comm] using (Real.hasDerivAt_exp t).const_mul x
  have hρ0 : ρ ≠ 0 := by intro h; rw [h] at hρ; simp at hρ
  have hcp := hasDerivAt_ofReal_cpow_const (x := x * Real.exp t) hy.ne' (r := ρ) hρ0
  have hcomp := hcp.scomp t hbase
  have hyc : ((x * Real.exp t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpow : ((x * Real.exp t : ℝ) : ℂ) ^ (ρ - 1) * ((x * Real.exp t : ℝ) : ℂ)
      = ((x * Real.exp t : ℝ) : ℂ) ^ ρ := by
    calc ((x * Real.exp t : ℝ) : ℂ) ^ (ρ - 1) * ((x * Real.exp t : ℝ) : ℂ)
        = ((x * Real.exp t : ℝ) : ℂ) ^ (ρ - 1) *
            ((x * Real.exp t : ℝ) : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
      _ = ((x * Real.exp t : ℝ) : ℂ) ^ ((ρ - 1) + 1) := (Complex.cpow_add _ _ hyc).symm
      _ = ((x * Real.exp t : ℝ) : ℂ) ^ ρ := by congr 1; ring
  convert hcomp using 1
  · funext s
    rfl
  · simp only [Complex.real_smul]
    calc ρ * (((x * Real.exp t : ℝ) : ℂ) ^ ρ)
        = ρ * (((x * Real.exp t : ℝ) : ℂ) ^ (ρ - 1) *
            ((x * Real.exp t : ℝ) : ℂ)) := by rw [hpow]
      _ = (((x * Real.exp t : ℝ) : ℂ)) * (ρ * ((x * Real.exp t : ℝ) : ℂ) ^ (ρ - 1)) := by ring
private lemma gaussianMellin_split_eq_decomp_z9r4 :
    SplitGaussian123.gaussianMellin = Decomp269a.gaussianMellin := rfl
private theorem hasDerivAt_gaussianMellin_curve_z9r4 (d : ℝ) (ρ : ℂ) (hρ : 0 < ρ.re) (t : ℝ) :
    HasDerivAt (fun s : ℝ => SplitGaussian123.gaussianMellin (d * Real.exp s) ρ)
      ((((d * Real.exp t : ℝ)) : ℂ) * ((2 * π * Complex.I) *
        SplitGaussian123.gaussianMellin (d * Real.exp t) (ρ + 1))) t := by
  have h1 := hasDerivAt_gaussianMellin_delta_z9r4 (d * Real.exp t) ρ hρ
  have h2 : HasDerivAt (fun s : ℝ => d * Real.exp s) (d * Real.exp t) t := by
    simpa [mul_comm] using (Real.hasDerivAt_exp t).const_mul d
  have hcomp := h1.scomp t h2
  convert hcomp using 1
  · funext s
    rfl
private theorem hasDerivAt_zeroTermCurve_z9r4 (δ x : ℝ) (hx : 0 < x)
    (ρ : ℂ) (hρ : 0 < ρ.re) (t : ℝ) :
    HasDerivAt (fun s : ℝ => SplitGaussian123.gaussianMellin (δ * Real.exp s) ρ *
        ((x * Real.exp s : ℝ) : ℂ) ^ ρ)
      (SplitGaussian123.gaussianMellin (δ * Real.exp t) (ρ + 2) *
        ((x * Real.exp t : ℝ) : ℂ) ^ ρ) t := by
  have hA := hasDerivAt_gaussianMellin_curve_z9r4 δ ρ hρ t
  have hB := hasDerivAt_cpow_curve_z9r4 x hx ρ hρ t
  have hprod := hA.mul hB
  have hrec0 := Continuation457.gaussian_mellin_recurrence (δ * Real.exp t) ρ hρ
  have hrec : ρ * SplitGaussian123.gaussianMellin (δ * Real.exp t) ρ =
      SplitGaussian123.gaussianMellin (δ * Real.exp t) (ρ + 2) -
        (2 * π * Complex.I * (((δ * Real.exp t : ℝ) : ℂ))) *
          SplitGaussian123.gaussianMellin (δ * Real.exp t) (ρ + 1) := by
    have hG := gaussianMellin_split_eq_decomp_z9r4
    simpa only [hG, one_mul] using hrec0
  convert hprod using 1
  set Bx : ℂ := ((x * Real.exp t : ℝ) : ℂ) ^ ρ with hBx
  set G0 : ℂ := SplitGaussian123.gaussianMellin (δ * Real.exp t) ρ with hG0
  set G1 : ℂ := SplitGaussian123.gaussianMellin (δ * Real.exp t) (ρ + 1) with hG1
  set G2 : ℂ := SplitGaussian123.gaussianMellin (δ * Real.exp t) (ρ + 2) with hG2
  have hrec'' : ρ * G0 = G2 - (2 * π * Complex.I * (((δ * Real.exp t : ℝ) : ℂ))) * G1 := by
    simpa [hG0, hG1, hG2] using hrec
  calc G2 * Bx
      = (ρ * G0 + (2 * π * Complex.I * (((δ * Real.exp t : ℝ) : ℂ))) * G1) * Bx := by
        rw [hrec'']; ring
    _ = ((((δ * Real.exp t : ℝ)) : ℂ) * ((2 * π * Complex.I) * G1)) * Bx + G0 * (ρ * Bx) := by
        ring
private theorem fhat_etaT2_neg_eq_gaussianMellin_three_z9r4 (δ : ℝ) :
    fhat etaT2 (-δ) = SplitGaussian123.gaussianMellin δ 3 := by
  have hRHS : SplitGaussian123.gaussianMellin δ 3 =
      ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ (2 : ℂ)) *
        ((Real.exp (-t ^ 2 / 2) : ℂ) * e (δ * t)) := by
    simp only [SplitGaussian123.gaussianMellin, mellin, smul_eq_mul]
    congr 1
    funext t
    norm_num
  rw [hRHS, ← integral_indicator measurableSet_Ioi]
  unfold fhat
  congr 1
  funext y
  by_cases hy : 0 < y
  · have hmem : y ∈ Set.Ioi (0 : ℝ) := hy
    rw [Set.indicator_of_mem hmem]
    have het : etaT2 y = y ^ 2 * Real.exp (-y ^ 2 / 2) := by
      rw [etaT2, if_pos hy]
    rw [het]
    have hcy : ((y : ℝ) : ℂ) = (y : ℂ) := rfl
    have hcp : (y : ℂ) ^ (2 : ℂ) = ((y ^ 2 : ℝ) : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast
      ring
    rw [hcp]
    have hephase : e (-(y * -δ)) = e (δ * y) := by
      congr 1
      ring
    rw [hephase]
    push_cast
    ring
  · have hnot : y ∉ Set.Ioi (0 : ℝ) := hy
    rw [Set.indicator_of_notMem hnot]
    have het : etaT2 y = 0 := by
      rw [etaT2, if_neg hy]
    rw [het]
    simp
private theorem hasDerivAt_main_etaHeart_curve_z9r4 (x : ℝ) (hx : 0 < x) (δ : ℝ) :
    HasDerivAt (fun s : ℝ => fhat etaHeart (-(δ * Real.exp s)) * ((x * Real.exp s : ℝ) : ℂ))
      (fhat etaT2 (-δ) * (x : ℂ)) 0 := by
  have hG := hasDerivAt_gaussianMellin_curve_z9r4 δ 1 (by norm_num) 0
  have hxexp : HasDerivAt (fun s : ℝ => ((x * Real.exp s : ℝ) : ℂ)) (x : ℂ) 0 := by
    have h := ((Real.hasDerivAt_exp 0).const_mul x).ofReal_comp
    simpa [Real.exp_zero, mul_one] using h
  have hprod := hG.mul hxexp
  have hGs : (fun s : ℝ => SplitGaussian123.gaussianMellin (δ * Real.exp s) 1) =
      (fun s : ℝ => Decomp269a.gaussianMellin (δ * Real.exp s) 1) := by
    funext s
    rw [gaussianMellin_split_eq_decomp_z9r4]
  have hfun : (fun s : ℝ => fhat etaHeart (-(δ * Real.exp s)) * ((x * Real.exp s : ℝ) : ℂ)) =
      (fun s : ℝ => SplitGaussian123.gaussianMellin (δ * Real.exp s) 1 *
        ((x * Real.exp s : ℝ) : ℂ)) := by
    funext s
    rw [← Gaussian269.mellin_one (δ * Real.exp s)]
    exact congrArg (fun F => F (δ * Real.exp s) 1 * ((x * Real.exp s : ℝ) : ℂ))
      gaussianMellin_split_eq_decomp_z9r4.symm
  rw [hfun]
  convert hprod using 1
  have hrec0 := Continuation457.gaussian_mellin_recurrence δ 1 (by norm_num)
  have hrec : SplitGaussian123.gaussianMellin δ 1 =
      SplitGaussian123.gaussianMellin δ (1 + 2) -
        (2 * π * Complex.I * ((δ : ℂ))) * SplitGaussian123.gaussianMellin δ (1 + 1) := by
    have hG := gaussianMellin_split_eq_decomp_z9r4
    simpa only [hG, one_mul] using hrec0
  have hfhat : SplitGaussian123.gaussianMellin δ 3 = fhat etaT2 (-δ) :=
    (fhat_etaT2_neg_eq_gaussianMellin_three_z9r4 δ).symm
  have hexp0 : δ * Real.exp 0 = δ := by rw [Real.exp_zero, mul_one]
  simp only [Real.exp_zero, one_mul, hexp0, mul_one]
  have h13 : (1 + 2 : ℂ) = 3 := by norm_num
  have h11 : (1 + 1 : ℂ) = 2 := by norm_num
  rw [h13, h11] at hrec
  have hderiv_eq : (((δ : ℂ)) * ((2 * π * Complex.I) * SplitGaussian123.gaussianMellin δ (1 + 1))) *
      (x : ℂ) + SplitGaussian123.gaussianMellin δ 1 * (x : ℂ) =
      fhat etaT2 (-δ) * (x : ℂ) := by
    rw [hrec, hfhat]
    have h11' : (1 + 1 : ℂ) = 2 := by norm_num
    rw [h11']
    ring
  exact hderiv_eq.symm
private theorem hasDerivAt_main_curve_z9r4 (x : ℝ) (hx : 0 < x) (q : ℕ) [NeZero q] (δ : ℝ) :
    HasDerivAt
      (fun s : ℝ => if q = 1 then
        fhat etaHeart (-(δ * Real.exp s)) * ((x * Real.exp s : ℝ) : ℂ) else 0)
      (if q = 1 then fhat etaT2 (-δ) * (x : ℂ) else 0) 0 := by
  by_cases hq : q = 1
  · simp only [hq, if_pos rfl]
    exact hasDerivAt_main_etaHeart_curve_z9r4 x hx δ
  · have hne : q ≠ 1 := hq
    simp only [hne, if_false]
    exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
private lemma vonMangoldt_le_self_z9r4 (n : ℕ) :
    ArithmeticFunction.vonMangoldt n ≤ n := by
  by_cases hn : n = 0
  · subst n
    rw [ArithmeticFunction.vonMangoldt_apply, if_neg not_isPrimePow_zero]
    simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have hlog2 : Real.log (n : ℝ) ≤ (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hn0]
    have hcast : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ (n : ℝ) := le_trans hlog hlog2
    exact_mod_cast hcast
private lemma etaHeart_nonneg_z9r4 (y : ℝ) : 0 ≤ etaHeart y := by
  unfold etaHeart
  split_ifs <;> positivity
private theorem schi_term_hasDerivAt_z9r4 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℝ) (hx : 0 < x) (δ : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt
      (fun s : ℝ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (χ (n : ZMod q) : ℂ) *
        LeanLab.HelfgottArcs.e (δ * (n : ℝ) / x) *
        (etaHeart ((n : ℝ) / (x * Real.exp s)) : ℂ))
      (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (χ (n : ZMod q) : ℂ) *
        LeanLab.HelfgottArcs.e (δ * (n : ℝ) / x) *
        (etaT2 ((n : ℝ) / (x * Real.exp y)) : ℂ)) y := by
  have h := (etaHeart_ratio_hasDerivAt_z9r4 n x hx y).ofReal_comp
  have hc := h.const_mul (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
    (χ (n : ZMod q) : ℂ) * LeanLab.HelfgottArcs.e (δ * (n : ℝ) / x))
  simpa only [mul_assoc] using hc
private theorem schi_heart_summable_z9r4 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℝ) (hx : 0 < x) (δ : ℝ) :
    Summable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      (χ (n : ZMod q) : ℂ) * LeanLab.HelfgottArcs.e (δ * (n : ℝ) / x) *
      (etaHeart ((n : ℝ) / x) : ℂ)) := by
  have hc : 0 < 1 / (2 * x ^ 2) := by positivity
  have hmaj : Summable (fun n : ℕ =>
      (n : ℝ) * Real.exp (-(1 / (2 * x ^ 2)) * (n : ℝ))) := by
    have h := Real.summable_pow_mul_exp_neg_nat_mul 1 hc
    simpa using h
  refine Summable.of_norm_bounded hmaj (fun n => ?_)
  by_cases hn : n = 0
  · subst n
    rw [ArithmeticFunction.vonMangoldt_apply, if_neg not_isPrimePow_zero]
    simp
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hΛ : ((ArithmeticFunction.vonMangoldt n : ℝ)) ≤ (n : ℝ) := by
      exact_mod_cast vonMangoldt_le_self_z9r4 n
    have hphase : ‖LeanLab.HelfgottArcs.e (δ * (n : ℝ) / x)‖ = 1 := by
      simp [LeanLab.HelfgottArcs.e, Complex.norm_exp, Complex.mul_re]
    have hheart : etaHeart ((n : ℝ) / x) = Real.exp (-((n : ℝ) / x) ^ 2 / 2) := by
      rw [etaHeart, if_pos (by positivity)]
    have hexp_le : Real.exp (-((n : ℝ) / x) ^ 2 / 2) ≤
        Real.exp (-(1 / (2 * x ^ 2)) * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hsq : -(((n : ℝ) / x) ^ 2) / 2 = -((n : ℝ) ^ 2 / (2 * x ^ 2)) := by
        field_simp
      have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h1 : (n : ℝ) / (2 * x ^ 2) ≤ (n : ℝ) ^ 2 / (2 * x ^ 2) :=
        div_le_div_of_nonneg_right hnsq (by positivity)
      have heq : -(1 / (2 * x ^ 2)) * (n : ℝ) = -((n : ℝ) / (2 * x ^ 2)) := by ring
      rw [hsq, heq]
      linarith
    have hnorm : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (χ (n : ZMod q) : ℂ) * LeanLab.HelfgottArcs.e (δ * (n : ℝ) / x) *
        (etaHeart ((n : ℝ) / x) : ℂ)‖ ≤
        (ArithmeticFunction.vonMangoldt n : ℝ) * etaHeart ((n : ℝ) / x) := by
      rw [norm_mul, norm_mul, norm_mul, hphase, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        abs_of_nonneg (etaHeart_nonneg_z9r4 _)]
      have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one (n : ZMod q)
      have hΛnn : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
        ArithmeticFunction.vonMangoldt_nonneg
      have hhe : 0 ≤ etaHeart ((n : ℝ) / x) := etaHeart_nonneg_z9r4 _
      nlinarith [mul_nonneg hΛnn hhe]
    calc ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          (χ (n : ZMod q) : ℂ) * LeanLab.HelfgottArcs.e (δ * (n : ℝ) / x) *
          (etaHeart ((n : ℝ) / x) : ℂ)‖
        ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * etaHeart ((n : ℝ) / x) := hnorm
      _ ≤ (n : ℝ) * Real.exp (-((n : ℝ) / x) ^ 2 / 2) := by
          rw [← hheart]
          exact mul_le_mul hΛ (le_refl _) (etaHeart_nonneg_z9r4 _) (by linarith)
      _ ≤ (n : ℝ) * Real.exp (-(1 / (2 * x ^ 2)) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
private theorem hasDerivAt_Schi_curve_z9r4 (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ : ℝ) :
    HasDerivAt (fun s : ℝ => Schi etaHeart χ (δ * Real.exp s) (x * Real.exp s))
      (Schi etaT2 χ δ x) 0 := by
  have hx0 : 0 < x := by linarith
  let term : ℕ → ℝ → ℂ := fun n s =>
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (χ (n : ZMod q) : ℂ) *
      LeanLab.HelfgottArcs.e (δ * (n : ℝ) / x) *
      (etaHeart ((n : ℝ) / (x * Real.exp s)) : ℂ)
  let term' : ℕ → ℝ → ℂ := fun n s =>
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (χ (n : ZMod q) : ℂ) *
      LeanLab.HelfgottArcs.e (δ * (n : ℝ) / x) *
      (etaT2 ((n : ℝ) / (x * Real.exp s)) : ℂ)
  have hfun : (fun s : ℝ => Schi etaHeart χ (δ * Real.exp s) (x * Real.exp s)) =
      (fun s : ℝ => ∑' n : ℕ, term n s) := by
    funext s
    unfold Schi
    refine tsum_congr fun n => ?_
    have hphase : (δ * Real.exp s) * (n : ℝ) / (x * Real.exp s) = δ * (n : ℝ) / x := by
      have hxne : x ≠ 0 := hx0.ne'
      have hexpne : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
      field_simp [hxne, hexpne]
    simp only [term, hphase]
  set q0 : ℝ := 1 / (18 * x ^ 2) with hq0def
  have hq0 : 0 < q0 := by rw [hq0def]; positivity
  let maj : ℕ → ℝ := fun n => (9 / x ^ 2) * ((n : ℝ) ^ 3 * Real.exp (-q0 * (n : ℝ)))
  have hmaj_sum : Summable maj := by
    have h := Real.summable_pow_mul_exp_neg_nat_mul 3 hq0
    have h2 := h.mul_left (9 / x ^ 2)
    simpa only [maj] using h2
  have hnorm_bound : ∀ n s, s ∈ Metric.ball (0 : ℝ) 1 → ‖term' n s‖ ≤ maj n := by
    intro n s hs
    have hs_abs : |s| < 1 := by
      simpa [Real.dist_eq, sub_zero] using Metric.mem_ball.mp hs
    have hs_lt : s < 1 := (abs_lt.mp hs_abs).2
    have hs_gt : -1 < s := (abs_lt.mp hs_abs).1
    by_cases hn : n = 0
    · subst n
      simp [term', maj, ArithmeticFunction.vonMangoldt_apply, not_isPrimePow_zero]
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hΛ : ((ArithmeticFunction.vonMangoldt n : ℝ)) ≤ (n : ℝ) := by
      exact_mod_cast vonMangoldt_le_self_z9r4 n
    have hexp_lt : Real.exp s < 3 := by
      have h1 : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr hs_lt.le
      have h2 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      linarith
    have hexp_gt : (1 / 3 : ℝ) < Real.exp s := by
      have h1 : Real.exp (-1) < Real.exp s := Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg] at h1
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : 1 / 3 < 1 / Real.exp 1 :=
        one_div_lt_one_div_of_lt (Real.exp_pos 1) he3
      have h2' : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by simpa [one_div] using h2
      linarith
    have hphase : ‖LeanLab.HelfgottArcs.e (δ * (n : ℝ) / x)‖ = 1 := by
      simp [LeanLab.HelfgottArcs.e, Complex.norm_exp, Complex.mul_re]
    set u : ℝ := (n : ℝ) / (x * Real.exp s) with hu
    have hxexp_pos : 0 < x * Real.exp s := by positivity
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hu_upper : u ≤ 3 * (n : ℝ) / x := by
      rw [hu]
      rw [div_le_div_iff₀ hxexp_pos hx0]
      have hmul : x * (1 / 3) < x * Real.exp s := mul_lt_mul_of_pos_left hexp_gt hx0
      nlinarith [hmul, hnpos, hx0]
    have hu_lower : (n : ℝ) / (3 * x) ≤ u := by
      rw [hu]
      rw [div_le_div_iff₀ (by positivity : 0 < 3 * x) hxexp_pos]
      have hmul2 : x * Real.exp s < x * 3 := mul_lt_mul_of_pos_left hexp_lt hx0
      nlinarith [hmul2, hnpos, hx0]
    have hTnorm : ‖term' n s‖ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * etaT2 u := by
      simp only [term']
      rw [norm_mul, norm_mul, norm_mul, hphase, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        abs_of_nonneg (by rw [etaT2, if_pos hu_pos]; positivity : 0 ≤ etaT2 u)]
      have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one (n : ZMod q)
      have hΛnn : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
        ArithmeticFunction.vonMangoldt_nonneg
      have htu : 0 ≤ etaT2 u := by rw [etaT2, if_pos hu_pos]; positivity
      have hχle : (ArithmeticFunction.vonMangoldt n : ℝ) * ‖χ (n : ZMod q)‖ ≤
          (ArithmeticFunction.vonMangoldt n : ℝ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hχle htu]
    have hu_sq_le : u ^ 2 ≤ (3 * (n : ℝ) / x) ^ 2 := by
      have h0 : 0 ≤ 3 * (n : ℝ) / x := by positivity
      exact pow_le_pow_left₀ hu_pos.le hu_upper 2
    have hexp_le : Real.exp (-u ^ 2 / 2) ≤ Real.exp (-q0 * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hu_sq_ge : ((n : ℝ) / (3 * x)) ^ 2 ≤ u ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hu_lower 2
      have h1 : u ^ 2 / 2 ≥ ((n : ℝ) / (3 * x)) ^ 2 / 2 := by linarith
      have hq0eq : ((n : ℝ) / (3 * x)) ^ 2 / 2 = q0 * ((n : ℝ) ^ 2) := by
        rw [hq0def]
        field_simp
        ring
      have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h2 : q0 * (n : ℝ) ≤ q0 * ((n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hn2 hq0.le
      linarith
    have hT_le : etaT2 u ≤ (9 * (n : ℝ) ^ 2 / x ^ 2) * Real.exp (-q0 * (n : ℝ)) := by
      have htu : etaT2 u = u ^ 2 * Real.exp (-u ^ 2 / 2) := by
        rw [etaT2, if_pos hu_pos]
      rw [htu]
      have h1 : u ^ 2 ≤ (3 * (n : ℝ) / x) ^ 2 := hu_sq_le
      have h2 : Real.exp (-u ^ 2 / 2) ≤ Real.exp (-q0 * (n : ℝ)) := hexp_le
      calc u ^ 2 * Real.exp (-u ^ 2 / 2)
          ≤ (3 * (n : ℝ) / x) ^ 2 * Real.exp (-q0 * (n : ℝ)) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = (9 * (n : ℝ) ^ 2 / x ^ 2) * Real.exp (-q0 * (n : ℝ)) := by ring
    have hmain : (ArithmeticFunction.vonMangoldt n : ℝ) * etaT2 u ≤ maj n := by
      have h1 := mul_le_mul hΛ hT_le (by rw [etaT2, if_pos hu_pos]; positivity) hnpos.le
      have hmaj_eq : maj n = (9 / x ^ 2) * ((n : ℝ) ^ 3 * Real.exp (-q0 * (n : ℝ))) := rfl
      rw [hmaj_eq]
      calc (ArithmeticFunction.vonMangoldt n : ℝ) * etaT2 u
          ≤ (n : ℝ) * ((9 * (n : ℝ) ^ 2 / x ^ 2) * Real.exp (-q0 * (n : ℝ))) := h1
        _ = (9 / x ^ 2) * ((n : ℝ) ^ 3 * Real.exp (-q0 * (n : ℝ))) := by ring
    exact hTnorm.trans hmain
  have hterm0 : Summable (fun n : ℕ => term n 0) := by
    have hc : 0 < 1 / (2 * x ^ 2) := by positivity
    have hmaj0 : Summable (fun n : ℕ =>
        (n : ℝ) * Real.exp (-(1 / (2 * x ^ 2)) * (n : ℝ))) := by
      have h := Real.summable_pow_mul_exp_neg_nat_mul 1 hc
      simpa using h
    refine hmaj0.of_norm_bounded (fun n => ?_)
    by_cases hn : n = 0
    · subst n
      simp [term, ArithmeticFunction.vonMangoldt_apply, not_isPrimePow_zero]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hΛ : ((ArithmeticFunction.vonMangoldt n : ℝ)) ≤ (n : ℝ) := by
        exact_mod_cast vonMangoldt_le_self_z9r4 n
      have hphase : ‖LeanLab.HelfgottArcs.e (δ * (n : ℝ) / x)‖ = 1 := by
        simp [LeanLab.HelfgottArcs.e, Complex.norm_exp, Complex.mul_re]
      have hheart : etaHeart ((n : ℝ) / (x * Real.exp 0)) = etaHeart ((n : ℝ) / x) := by
        simp
      have hexp_le : etaHeart ((n : ℝ) / x) ≤
          Real.exp (-(1 / (2 * x ^ 2)) * (n : ℝ)) := by
        rw [etaHeart, if_pos (by positivity)]
        apply Real.exp_le_exp.mpr
        have hsq : -(((n : ℝ) / x) ^ 2) / 2 = -((n : ℝ) ^ 2 / (2 * x ^ 2)) := by
          field_simp
        have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have h1 : (n : ℝ) / (2 * x ^ 2) ≤ (n : ℝ) ^ 2 / (2 * x ^ 2) :=
          div_le_div_of_nonneg_right hnsq (by positivity)
        have heq : -(1 / (2 * x ^ 2)) * (n : ℝ) = -((n : ℝ) / (2 * x ^ 2)) := by ring
        rw [hsq, heq]; linarith
      have hnorm : ‖term n 0‖ ≤ (n : ℝ) * etaHeart ((n : ℝ) / x) := by
        simp only [term, Real.exp_zero, mul_one]
        rw [norm_mul, norm_mul, norm_mul, hphase, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_nonneg (etaHeart_nonneg_z9r4 _)]
        have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one (n : ZMod q)
        have hΛnn : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) :=
          ArithmeticFunction.vonMangoldt_nonneg
        have hhe : 0 ≤ etaHeart ((n : ℝ) / x) := etaHeart_nonneg_z9r4 _
        have hχle : (ArithmeticFunction.vonMangoldt n : ℝ) * ‖χ (n : ZMod q)‖ ≤
            (ArithmeticFunction.vonMangoldt n : ℝ) := by nlinarith
        have h1 := mul_le_mul_of_nonneg_right hχle hhe
        exact le_trans h1 (mul_le_mul_of_nonneg_right hΛ (etaHeart_nonneg_z9r4 _))
      exact hnorm.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hopen : IsOpen (Metric.ball (0 : ℝ) 1) := Metric.isOpen_ball
  have hconn : IsPreconnected (Metric.ball (0 : ℝ) 1) :=
    (convex_ball (0 : ℝ) 1).isPreconnected
  have h0mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := Metric.mem_ball_self (by norm_num)
  have hderiv := hasDerivAt_tsum_of_isPreconnected (u := maj) hmaj_sum hopen hconn
    (g := term) (g' := term')
    (fun n s hs => schi_term_hasDerivAt_z9r4 q χ x hx0 δ n s)
    (fun n s hs => hnorm_bound n s hs)
    h0mem hterm0 h0mem
  have hsum_eq : (∑' n : ℕ, term' n 0) = Schi etaT2 χ δ x := by
    unfold Schi
    refine tsum_congr fun n => ?_
    simp only [term', Real.exp_zero, mul_one]
  rw [hfun]
  simpa only [hsum_eq] using hderiv
private lemma one_add_im_sq_le_norm_pair_z9r4 (ρ : ℂ) (hre : 0 ≤ ρ.re) :
    1 + ρ.im ^ 2 ≤ ‖(ρ + 1) * (ρ + 2)‖ := by
  rw [norm_mul]
  have h1 : ‖ρ + 1‖ ^ 2 = (ρ.re + 1) ^ 2 + ρ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have h2 : ‖ρ + 2‖ ^ 2 = (ρ.re + 2) ^ 2 + ρ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hsq1 : 1 + ρ.im ^ 2 ≤ ‖ρ + 1‖ ^ 2 := by
    rw [h1]; nlinarith [sq_nonneg (ρ.re)]
  have hsq2 : 1 + ρ.im ^ 2 ≤ ‖ρ + 2‖ ^ 2 := by
    rw [h2]; nlinarith [sq_nonneg (ρ.re)]
  have hpos : 0 ≤ 1 + ρ.im ^ 2 := by positivity
  have hn1 : 0 ≤ ‖ρ + 1‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖ρ + 2‖ := norm_nonneg _
  have hmul : (1 + ρ.im ^ 2) * (1 + ρ.im ^ 2) ≤ ‖ρ + 1‖ ^ 2 * ‖ρ + 2‖ ^ 2 :=
    mul_le_mul hsq1 hsq2 hpos (sq_nonneg _)
  have hsq : (1 + ρ.im ^ 2) ^ 2 ≤ (‖ρ + 1‖ * ‖ρ + 2‖) ^ 2 := by
    rw [sq, mul_pow]
    exact hmul
  exact (sq_le_sq₀ hpos (mul_nonneg hn1 hn2)).mp hsq
private lemma norm_pair_le_four_one_add_sq_z9r4 (ρ : ℂ) (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1)
    (him : 1 ≤ |ρ.im|) :
    ‖(ρ + 1) * (ρ + 2)‖ ≤ 4 * (1 + ρ.im ^ 2) := by
  have h1 : ‖ρ + 1‖ ^ 2 = (ρ.re + 1) ^ 2 + ρ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have h2 : ‖ρ + 2‖ ^ 2 = (ρ.re + 2) ^ 2 + ρ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have him2 : 1 ≤ ρ.im ^ 2 := by
    have hs := sq_abs ρ.im
    nlinarith [abs_nonneg ρ.im]
  have hA : (ρ.re + 1) ^ 2 ≤ 4 := by nlinarith
  have hB : (ρ.re + 2) ^ 2 ≤ 9 := by nlinarith
  have hle1 : (ρ.re + 1) ^ 2 + ρ.im ^ 2 ≤ 4 + ρ.im ^ 2 := by linarith
  have hle2 : (ρ.re + 2) ^ 2 + ρ.im ^ 2 ≤ 9 + ρ.im ^ 2 := by linarith
  have hmul := mul_le_mul hle1 hle2 (by positivity : 0 ≤ (ρ.re + 2) ^ 2 + ρ.im ^ 2)
    (by positivity : 0 ≤ 4 + ρ.im ^ 2)
  have h4 : (4 + ρ.im ^ 2) * (9 + ρ.im ^ 2) ≤ (4 * (1 + ρ.im ^ 2)) ^ 2 := by nlinarith
  have hsq : ‖(ρ + 1) * (ρ + 2)‖ ^ 2 ≤ (4 * (1 + ρ.im ^ 2)) ^ 2 := by
    rw [norm_mul, mul_pow, h1, h2]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
private theorem summable_high_zero_majorant_z9r4 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (T : ℝ) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} =>
        ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) /
          (1 + ρ.val.im ^ 2)) := by
  classical
  let I := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
    0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}
  obtain ⟨C, hC, htot⟩ := Linnik.ExplicitFormula.zero_sum_total
  let i : I → Linnik.ExplicitFormula.Zall χ := fun ρ =>
    ⟨ρ.val, ρ.property.1, by linarith [ρ.property.2.1], by
      intro h; have := ρ.property.2.2.1; rw [h] at this; norm_num at this⟩
  have hi : Function.Injective i := by
    intro a b h
    have hv : a.val = b.val := congrArg (fun x : Linnik.ExplicitFormula.Zall χ => x.val) h
    exact Subtype.ext hv
  have hgZ : Summable (fun z : Linnik.ExplicitFormula.Zall χ =>
      (Linnik.ExplicitFormula.mult χ z : ℝ) / ‖((z : ℂ) + 1) * ((z : ℂ) + 2)‖) := by
    refine summable_of_sum_le (f := fun z : Linnik.ExplicitFormula.Zall χ =>
      (Linnik.ExplicitFormula.mult χ z : ℝ) / ‖((z : ℂ) + 1) * ((z : ℂ) + 2)‖)
      (c := C * Real.log ((q : ℝ) + 2)) ?nonneg ?sum_le
    · intro z
      exact div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    · intro u
      have h := htot q χ hχ (u.map (Function.Embedding.subtype _)) (fun ρ hρ => by
        rw [Finset.mem_map] at hρ
        obtain ⟨a, _, rfl⟩ := hρ
        exact a.2)
      simpa [Finset.sum_map] using h
  have hg : Summable (fun ρ : I => 4 * ((Linnik.ExplicitFormula.mult χ ρ.val : ℝ) /
      ‖(ρ.val + 1) * (ρ.val + 2)‖)) := by
    have hcomp := hgZ.comp_injective hi
    exact hcomp.mul_left 4
  have hfin : {ρ : I | ¬ ‖((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) /
      (1 + ρ.val.im ^ 2)‖ ≤ 4 * ((Linnik.ExplicitFormula.mult χ ρ.val : ℝ) /
        ‖(ρ.val + 1) * (ρ.val + 2)‖)}.Finite := by
    refine ((Linnik.ExplicitFormula.zeros_rect_finite hχ 1).preimage
      (f := fun ρ : I => ρ.val) (Subtype.val_injective.injOn)).subset ?_
    intro ρ hρ
    simp only [Set.mem_setOf_eq] at hρ ⊢
    refine ⟨⟨ρ.2.1, by linarith [ρ.2.2.1], ?_⟩, ?_⟩
    · intro h; simp only at h; have := ρ.2.2.2; rw [h] at this; simp at this
    · by_contra hlt
      apply hρ
      have him : 1 ≤ |ρ.val.im| := le_of_lt (by simpa using hlt)
      have hle := norm_pair_le_four_one_add_sq_z9r4 ρ.val ρ.2.2.1 ρ.2.2.2.1 him
      have hlowe := one_add_im_sq_le_norm_pair_z9r4 ρ.val ρ.2.2.1.le
      have hden1 : 0 < 1 + ρ.val.im ^ 2 := by positivity
      have hden2 : 0 < ‖(ρ.val + 1) * (ρ.val + 2)‖ := by linarith
      have hm : 0 ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) :=
        Nat.cast_nonneg _
      have hnn : 0 ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) /
          (1 + ρ.val.im ^ 2) := div_nonneg hm (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hmul : (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖(ρ.val + 1) * (ρ.val + 2)‖ ≤
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            (4 * (1 + ρ.val.im ^ 2)) := mul_le_mul_of_nonneg_left hle hm
      rw [div_le_iff₀ hden1]
      simp only [Linnik.ExplicitFormula.mult]
      have hrw : 4 * ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) /
          ‖(ρ.val + 1) * (ρ.val + 2)‖) * (1 + ρ.val.im ^ 2) =
          (4 * ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            (1 + ρ.val.im ^ 2))) / ‖(ρ.val + 1) * (ρ.val + 2)‖ := by ring
      rw [hrw, le_div_iff₀ hden2]
      linarith [hmul]
  refine Summable.of_norm_bounded_eventually hg ?_
  exact Filter.eventually_cofinite.mpr hfin
private lemma norm_cpow_mul_exp_le_z9r4 (x : ℝ) (hx : 1 ≤ x) (ρ : ℂ)
    (hρ0 : 0 ≤ ρ.re) (hρ1 : ρ.re ≤ 1) (s : ℝ) (hs : |s| < 1) :
    ‖((x * Real.exp s : ℝ) : ℂ) ^ ρ‖ ≤ x * Real.exp 1 := by
  have hpos : 0 < x * Real.exp s := by
    have : (0 : ℝ) < Real.exp s := Real.exp_pos s
    nlinarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos ρ]
  have hsle : Real.exp s ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (le_of_lt (abs_lt.mp hs).2)
  rcases le_or_gt 1 (x * Real.exp s) with h1 | h1
  · have h2 : (x * Real.exp s) ^ ρ.re ≤ x * Real.exp s :=
      Real.rpow_le_self_of_one_le h1 hρ1
    have h3 : x * Real.exp s ≤ x * Real.exp 1 :=
      mul_le_mul_of_nonneg_left hsle (by linarith)
    linarith
  · have h2 : (x * Real.exp s) ^ ρ.re ≤ 1 := Real.rpow_le_one hpos.le h1.le hρ0
    have h3 : (1 : ℝ) ≤ x * Real.exp 1 := by
      have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith
    linarith
private theorem hasDerivAt_lowZeros_curve_z9r4 (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    HasDerivAt (fun s : ℝ => SplitGaussian123.lowZeros χ (δ * Real.exp s) (x * Real.exp s) T)
      (lowZerosT2 χ δ x T) 0 := by
  classical
  have hx0 : 0 < x := by linarith
  haveI : Finite {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T} := ZeroCount1623.zeroIdx_finite χ T
  let I := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
    0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}
  let term : I → ℝ → ℂ := fun ρ s =>
    SplitGaussian123.zeroTerm χ (δ * Real.exp s) (x * Real.exp s) ρ.val
  let term' : I → ℝ → ℂ := fun ρ s =>
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℂ) *
      (SplitGaussian123.gaussianMellin (δ * Real.exp s) (ρ.val + 2) *
        ((x * Real.exp s : ℝ) : ℂ) ^ ρ.val)
  have hterm_deriv : ∀ (ρ : I) (s : ℝ), HasDerivAt (term ρ) (term' ρ s) s := by
    intro ρ s
    have hbase := hasDerivAt_zeroTermCurve_z9r4 δ x hx0 ρ.val ρ.property.2.1 s
    have hc := hbase.const_mul (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℂ)
    convert hc using 1
    · funext u
      simp only [term, SplitGaussian123.zeroTerm, nsmul_eq_mul]
  set D : ℝ := |δ| * Real.exp 1 with hDdef
  have hD : 0 ≤ D := by rw [hDdef]; positivity
  obtain ⟨K, hK0, hKdec⟩ := gaussianMellin_decay_wide_all_z9r4 D hD
  let u : I → ℝ := fun ρ =>
    (K * (x * Real.exp 1)) * (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)
  have hu_sum : Summable u := Summable.of_finite
  have hbound : ∀ (ρ : I) (s : ℝ), s ∈ Metric.ball (0 : ℝ) 1 → ‖term' ρ s‖ ≤ u ρ := by
    intro ρ s hs
    have hs_abs : |s| < 1 := by
      simpa [Real.dist_eq, sub_zero] using Metric.mem_ball.mp hs
    have hs_lt : s < 1 := (abs_lt.mp hs_abs).2
    have hδabs : |δ * Real.exp s| ≤ D := by
      rw [abs_mul, hDdef]
      have hexp_le : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr hs_lt.le
      have h1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg δ)
      rw [abs_of_pos (Real.exp_pos s)]
      exact h1
    have harg : ρ.val + 2 =
        (((ρ.val.re + 2 : ℝ)) : ℂ) + ((ρ.val.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp <;> ring
    have hGdec' : ‖SplitGaussian123.gaussianMellin (δ * Real.exp s) (ρ.val + 2)‖ ≤
        K / (1 + ρ.val.im ^ 2) := by
      have h := hKdec (δ * Real.exp s) hδabs (ρ.val.re + 2)
        (by linarith [ρ.property.2.1]) (by linarith [ρ.property.2.2.1]) (ρ.val.im)
      rw [harg]
      exact h
    have hcp := norm_cpow_mul_exp_le_z9r4 x hx ρ.val (le_of_lt ρ.property.2.1)
      (le_of_lt ρ.property.2.2.1) s hs_abs
    have hordnorm : ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℂ)‖ =
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) := by
      rw [Complex.norm_natCast]
    simp only [term']
    rw [norm_mul, norm_mul, hordnorm]
    have h1 : ‖SplitGaussian123.gaussianMellin (δ * Real.exp s) (ρ.val + 2)‖ *
        ‖((x * Real.exp s : ℝ) : ℂ) ^ ρ.val‖ ≤
        (K / (1 + ρ.val.im ^ 2)) * (x * Real.exp 1) :=
      mul_le_mul hGdec' hcp (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1
      (Nat.cast_nonneg (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val) :
        (0 : ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ))
    refine h2.trans ?_
    have hfrac : K / (1 + ρ.val.im ^ 2) * (x * Real.exp 1) ≤ K * (x * Real.exp 1) := by
      have hd : (1 : ℝ) ≤ 1 + ρ.val.im ^ 2 := by nlinarith [sq_nonneg ρ.val.im]
      have h1' : K / (1 + ρ.val.im ^ 2) ≤ K := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hK0.le]
      exact mul_le_mul_of_nonneg_right h1' (by positivity)
    calc (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ((K / (1 + ρ.val.im ^ 2)) * (x * Real.exp 1))
        ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            (K * (x * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
      _ = u ρ := by simp only [u]; ring
  have hterm0 : Summable (fun ρ : I => term ρ 0) := by
    have hfun0 : (fun ρ : I => term ρ 0) = fun ρ : I => SplitGaussian123.zeroTerm χ δ x ρ.val := by
      funext ρ
      simp [term]
    rw [hfun0]
    exact Summable.of_finite
  have hopen : IsOpen (Metric.ball (0 : ℝ) 1) := Metric.isOpen_ball
  have hconn : IsPreconnected (Metric.ball (0 : ℝ) 1) :=
    (convex_ball (0 : ℝ) 1).isPreconnected
  have h0mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := Metric.mem_ball_self (by norm_num)
  have hderiv := hasDerivAt_tsum_of_isPreconnected (u := u) hu_sum hopen hconn
    (g := term) (g' := term')
    (fun ρ s hs => hterm_deriv ρ s)
    (fun ρ s hs => hbound ρ s hs)
    h0mem hterm0 h0mem
  have hsum_eq : (∑' ρ : I, term' ρ 0) = lowZerosT2 χ δ x T := by
    unfold lowZerosT2
    refine tsum_congr fun ρ => ?_
    simp only [term', zeroTermT2, nsmul_eq_mul]
    simp only [Real.exp_zero, mul_one]
  have hfun : (fun s : ℝ => SplitGaussian123.lowZeros χ (δ * Real.exp s) (x * Real.exp s) T) =
      (fun s : ℝ => ∑' ρ : I, term ρ s) := by
    funext s
    rfl
  rw [hfun]
  simpa only [hsum_eq] using hderiv
private theorem hasDerivAt_highZeros_curve_z9r4 (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ) :
    HasDerivAt (fun s : ℝ => SplitGaussian123.highZeros χ (δ * Real.exp s) (x * Real.exp s) T)
      (highZerosT2 χ δ x T) 0 := by
  classical
  have hx0 : 0 < x := by linarith
  let I := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
    0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}
  let term : I → ℝ → ℂ := fun ρ s =>
    SplitGaussian123.zeroTerm χ (δ * Real.exp s) (x * Real.exp s) ρ.val
  let term' : I → ℝ → ℂ := fun ρ s =>
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℂ) *
      (SplitGaussian123.gaussianMellin (δ * Real.exp s) (ρ.val + 2) *
        ((x * Real.exp s : ℝ) : ℂ) ^ ρ.val)
  have hterm_deriv : ∀ (ρ : I) (s : ℝ), HasDerivAt (term ρ) (term' ρ s) s := by
    intro ρ s
    have hbase := hasDerivAt_zeroTermCurve_z9r4 δ x hx0 ρ.val ρ.property.2.1 s
    have hc := hbase.const_mul (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℂ)
    convert hc using 1
    · funext u
      simp only [term, SplitGaussian123.zeroTerm, nsmul_eq_mul]
  set D : ℝ := |δ| * Real.exp 1 with hDdef
  have hD : 0 ≤ D := by rw [hDdef]; positivity
  obtain ⟨K, hK0, hKdec⟩ := gaussianMellin_decay_wide_all_z9r4 D hD
  let u : I → ℝ := fun ρ =>
    (K * (x * Real.exp 1)) * ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) /
      (1 + ρ.val.im ^ 2))
  have hu_sum : Summable u := by
    have h := summable_high_zero_majorant_z9r4 χ hχ T
    have h2 := h.mul_left (K * (x * Real.exp 1))
    simpa only [u] using h2
  have hbound : ∀ (ρ : I) (s : ℝ), s ∈ Metric.ball (0 : ℝ) 1 → ‖term' ρ s‖ ≤ u ρ := by
    intro ρ s hs
    have hs_abs : |s| < 1 := by
      simpa [Real.dist_eq, sub_zero] using Metric.mem_ball.mp hs
    have hs_lt : s < 1 := (abs_lt.mp hs_abs).2
    have hδabs : |δ * Real.exp s| ≤ D := by
      rw [abs_mul, hDdef]
      have hexp_le : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr hs_lt.le
      have h1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg δ)
      rw [abs_of_pos (Real.exp_pos s)]
      exact h1
    have harg : ρ.val + 2 =
        (((ρ.val.re + 2 : ℝ)) : ℂ) + ((ρ.val.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp <;> ring
    have hGdec' : ‖SplitGaussian123.gaussianMellin (δ * Real.exp s) (ρ.val + 2)‖ ≤
        K / (1 + ρ.val.im ^ 2) := by
      have h := hKdec (δ * Real.exp s) hδabs (ρ.val.re + 2)
        (by linarith [ρ.property.2.1]) (by linarith [ρ.property.2.2.1]) (ρ.val.im)
      rw [harg]
      exact h
    have hcp := norm_cpow_mul_exp_le_z9r4 x hx ρ.val (le_of_lt ρ.property.2.1)
      (le_of_lt ρ.property.2.2.1) s hs_abs
    have hordnorm : ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℂ)‖ =
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) := by
      rw [Complex.norm_natCast]
    simp only [term']
    rw [norm_mul, norm_mul, hordnorm]
    have h1 : ‖SplitGaussian123.gaussianMellin (δ * Real.exp s) (ρ.val + 2)‖ *
        ‖((x * Real.exp s : ℝ) : ℂ) ^ ρ.val‖ ≤
        (K / (1 + ρ.val.im ^ 2)) * (x * Real.exp 1) :=
      mul_le_mul hGdec' hcp (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1
      (Nat.cast_nonneg (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val) :
        (0 : ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ))
    refine h2.trans (le_of_eq ?_)
    simp only [u]
    ring
  have hterm0 : Summable (fun ρ : I => term ρ 0) := by
    let AllZeros := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1}
    let toAll : I → AllZeros := fun ρ =>
      ⟨ρ.val, ρ.property.1, ρ.property.2.1, ρ.property.2.2.1⟩
    have htoAll_inj : Function.Injective toAll := by
      intro a b h
      have hv : a.val = b.val := congrArg (fun x : AllZeros => x.val) h
      exact Subtype.ext hv
    have hsum_all : Summable (fun ρ : AllZeros => SplitGaussian123.zeroTerm χ δ x ρ.val) :=
      Prep1121DCtDecay.zero_sum_summable_of_pieces χ hχ δ (by linarith : 1 ≤ x)
    have hsum_high : Summable (fun ρ : I => SplitGaussian123.zeroTerm χ δ x ρ.val) := by
      have h := hsum_all.comp_injective htoAll_inj
      simpa [toAll, Function.comp_def] using h
    have hfun0 : (fun ρ : I => term ρ 0) = fun ρ : I => SplitGaussian123.zeroTerm χ δ x ρ.val := by
      funext ρ
      simp [term]
    rw [hfun0]
    exact hsum_high
  have hopen : IsOpen (Metric.ball (0 : ℝ) 1) := Metric.isOpen_ball
  have hconn : IsPreconnected (Metric.ball (0 : ℝ) 1) :=
    (convex_ball (0 : ℝ) 1).isPreconnected
  have h0mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := Metric.mem_ball_self (by norm_num)
  have hderiv := hasDerivAt_tsum_of_isPreconnected (u := u) hu_sum hopen hconn
    (g := term) (g' := term')
    (fun ρ s hs => hterm_deriv ρ s)
    (fun ρ s hs => hbound ρ s hs)
    h0mem hterm0 h0mem
  have hsum_eq : (∑' ρ : I, term' ρ 0) = highZerosT2 χ δ x T := by
    unfold highZerosT2
    refine tsum_congr fun ρ => ?_
    simp only [term', zeroTermT2, nsmul_eq_mul]
    simp only [Real.exp_zero, mul_one]
  have hfun : (fun s : ℝ => SplitGaussian123.highZeros χ (δ * Real.exp s) (x * Real.exp s) T) =
      (fun s : ℝ => ∑' ρ : I, term ρ s) := by
    funext s
    rfl
  rw [hfun]
  simpa only [hsum_eq] using hderiv
private theorem exists_radius_all_z9r4 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r \ {0}, χ.LFunction z ≠ 0 ∧ -1 < z.re) ∧
      (∀ (x : ℝ), 0 < x → ∀ δ : ℝ,
        DifferentiableOn ℂ (MainLemma41Split123.contourIntegrand χ δ x)
          (Metric.closedBall 0 r \ {0})) := by
  have hsmall : ∀ᶠ s : ℂ in nhds 0, -1 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  by_cases hq : q = 1
  · subst q
    have hχ1 : χ = 1 := Subsingleton.elim _ 1
    subst χ
    have hz : AnalyticAt ℂ riemannZeta 0 := analyticOn_riemannZeta 0 (by simp)
    have hz0 : riemannZeta 0 ≠ 0 := by
      rw [riemannZeta_zero]; norm_num
    have hlog : AnalyticAt ℂ (logDeriv riemannZeta) 0 := hz.deriv.div hz hz0
    rw [Complex.analyticAt_iff_eventually_differentiableAt] at hlog
    have hne : ∀ᶠ s : ℂ in nhds 0, riemannZeta s ≠ 0 :=
      hz.continuousAt.eventually_ne hz0
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (hne.and (hlog.and hsmall))
    refine ⟨min r (1 / 8), by positivity, by linarith [min_le_right r (1 / 8)], ?_, ?_⟩
    · intro z hz
      have hzr : z ∈ Metric.closedBall (0 : ℂ) r := by
        have h1 := Metric.mem_closedBall.mp hz.1
        have h2 : min r (1 / 8) ≤ r := min_le_left _ _
        exact Metric.mem_closedBall.mpr (h1.trans h2)
      have hz0 : z ≠ 0 := by simpa using hz.2
      obtain ⟨hL, -, hre⟩ := hsub hzr
      have hL' : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z ≠ 0 := by
        simpa only [DirichletCharacter.LFunction_modOne_eq] using hL
      exact ⟨hL', hre⟩
    · intro x hx δ s hs
      have hs' : s ∈ Metric.closedBall (0 : ℂ) r \ {0} := by
        refine ⟨?_, hs.2⟩
        have h1 := Metric.mem_closedBall.mp hs.1
        have h2 : min r (1 / 8) ≤ r := min_le_left _ _
        exact Metric.mem_closedBall.mpr (h1.trans h2)
      obtain ⟨-, hlogd, hre⟩ := hsub hs'.1
      have hs0 : s ≠ 0 := by simpa using hs.2
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      have hfun : MainLemma41Split123.contourIntegrand (1 : DirichletCharacter ℂ 1) δ x =
          fun z => logDeriv riemannZeta z * MainLemma41Split123.contMellin δ z *
            (x : ℂ) ^ z := by
        funext z
        simp only [MainLemma41Split123.contourIntegrand, DirichletCharacter.LFunction_modOne_eq,
          logDeriv_apply]
      rw [hfun]
      have hd := ((hlogd.mul (Route669.contMellin_differentiableAt δ s hre hs0)).mul
        (differentiableAt_id.const_cpow (c := (x : ℂ)) (Or.inl hx0)))
      exact hd.differentiableWithinAt
  · have hq1 : q ≠ 1 := hq
    have hχ1 := Linnik.ExplicitFormula.ne_one_of_isPrimitive hχ hq
    have hent : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ1
    have hA : AnalyticAt ℂ χ.LFunction 0 :=
      Linnik.ExplicitFormula.analyticAt_LFunction χ (Or.inr hχ1)
    rcases hA.eventually_eq_zero_or_eventually_ne_zero with hzero | hnz
    · exact absurd (analyticOrderAt_eq_top.mpr hzero)
        (Linnik.ExplicitFormula.analyticOrderAt_LFunction_ne_top χ (by norm_num))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hnz.and (hsmall.filter_mono nhdsWithin_le_nhds))
    refine ⟨min (ε / 2) (1 / 8), by positivity,
      by linarith [min_le_right (ε / 2) (1 / 8)], ?_, ?_⟩
    · intro z hz
      have hzb : z ∈ Metric.ball (0 : ℂ) ε := by
        have h1 := Metric.mem_closedBall.mp hz.1
        have h2 : min (ε / 2) (1 / 8) ≤ ε / 2 := min_le_left _ _
        exact Metric.mem_ball.mpr (by linarith [h1, h2, hε])
      have hz0 : z ≠ 0 := by simpa using hz.2
      obtain ⟨hL, hre⟩ := hsub ⟨hzb, by simpa using hz0⟩
      exact ⟨hL, hre⟩
    · intro x hx δ s hs
      have hsb : s ∈ Metric.ball (0 : ℂ) ε := by
        have h1 := Metric.mem_closedBall.mp hs.1
        have h2 : min (ε / 2) (1 / 8) ≤ ε / 2 := min_le_left _ _
        exact Metric.mem_ball.mpr (by linarith [h1, h2, hε])
      have hs0 : s ≠ 0 := by simpa using hs.2
      obtain ⟨hL, hre⟩ := hsub ⟨hsb, hs0⟩
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      have hdL : DifferentiableAt ℂ (deriv χ.LFunction) s :=
        ((hent.analyticAt s).deriv).differentiableAt
      have hd : DifferentiableAt ℂ (MainLemma41Split123.contourIntegrand χ δ x) s := by
        unfold MainLemma41Split123.contourIntegrand
        exact ((hdL.div (hent s) hL).mul
          (Route669.contMellin_differentiableAt δ s hre hs0)).mul
          (differentiableAt_id.const_cpow (c := (x : ℂ)) (Or.inl hx0))
      exact hd.differentiableWithinAt
private theorem contour_shift_fixed_radius_z9r4
    (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T r : ℝ)
    (hr : 0 < r) (hr2 : r < 1 / 2)
    (hF : DifferentiableOn ℂ (MainLemma41Split123.contourIntegrand χ δ x)
      (Metric.closedBall 0 r \ {0})) :
    Schi etaHeart χ δ x - (if q = 1 then fhat etaHeart (-δ) * x else 0) +
      SplitGaussian123.lowZeros χ δ x T + SplitGaussian123.highZeros χ δ x T +
      (2 * π * Complex.I)⁻¹ * circleIntegral
        (MainLemma41Split123.contourIntegrand χ δ x) 0 r =
      -((2 * π : ℂ)⁻¹ * ∫ τ : ℝ,
        MainLemma41Split123.contourIntegrand χ δ x (-1 / 2 + τ * Complex.I)) := by
  rcases eq_or_ne q 1 with hq | hq
  · subst q
    have hχ1 : χ = 1 := Subsingleton.elim _ 1
    subst χ
    have hres := Residue669.residue_at_zero_conductor_one x hx 1 δ r hr hF
    have hshift := SPLIT_principal_contour_identity.principal_explicit_formula_shift
      x hx 1 (1 : DirichletCharacter ℂ 1) δ T rfl
    have heq : Contour457.principalContour δ x =
        (2 * π : ℂ)⁻¹ * ∫ τ : ℝ,
          MainLemma41Split123.contourIntegrand (1 : DirichletCharacter ℂ 1) δ x
            (-1 / 2 + τ * Complex.I) := by
      simp only [Contour457.principalContour, one_div]
      congr 1
      apply integral_congr_ae
      filter_upwards with τ
      rw [MainLemma41Split123.contourIntegrand, DirichletCharacter.LFunction_modOne_eq,
        Route669.contMellin_eq δ _ (by norm_num [Complex.mul_re])]
      rfl
    have hlz : Decomp269a.lowZeros (1 : DirichletCharacter ℂ 1) δ x T =
        SplitGaussian123.lowZeros (1 : DirichletCharacter ℂ 1) δ x T := rfl
    have hhz : Decomp269a.highZeros (1 : DirichletCharacter ℂ 1) δ x T =
        SplitGaussian123.highZeros (1 : DirichletCharacter ℂ 1) δ x T := rfl
    rw [heq, if_pos rfl, hlz, hhz] at hshift
    simp only [if_true] at hshift ⊢
    rw [hres]
    rw [hshift]
    ring
  · obtain ⟨C, hC, hgood⟩ := Linnik.ExplicitFormula.good_heights hχ
    choose! Tf hTfI hTf using hgood
    have hT5 : ∀ n : ℕ, (5 : ℝ) ≤ max (n : ℝ) 5 := fun n => le_max_right _ _
    have hYI : ∀ n : ℕ, Tf (max (n : ℝ) 5) ∈ Icc (max (n : ℝ) 5) (max (n : ℝ) 5 + 1) :=
      fun n => hTfI _ (hT5 n)
    have hYge : ∀ n : ℕ, (n : ℝ) ≤ Tf (max (n : ℝ) 5) :=
      fun n => (le_max_left _ _).trans (hYI n).1
    have hY1 : ∀ n : ℕ, 1 ≤ Tf (max (n : ℝ) 5) := fun n => by
      linarith [(hYI n).1, hT5 n]
    have hYtop : Tendsto (fun n : ℕ => Tf (max (n : ℝ) 5)) atTop atTop :=
      tendsto_atTop_mono hYge tendsto_natCast_atTop_atTop
    have hrect := fun n : ℕ => Prep1121ContourShift.rect_identity χ hχ hq δ hx (hY1 n) hr hr2 hF
      (fun σ hσ τ hτ => (hTf _ (hT5 n) σ hσ τ hτ).1)
    have hA := intervalIntegral_tendsto_integral
      (Prep1121DCtDecay.line_two_integrable_of_pieces χ δ hx)
      (tendsto_neg_atTop_atBot.comp hYtop) hYtop
    have hB := intervalIntegral_tendsto_integral
      (Prep1121ContourShift.line_minus_half_integrable χ δ hx)
      (tendsto_neg_atTop_atBot.comp hYtop) hYtop
    obtain ⟨hH1, hH2⟩ := Prep1121DCtDecay.horizontal_tendsto_of_pieces χ δ hx
      (Prep1121DCtDecay.contMellin_decay_strip_of_pieces δ) hC
      (fun n : ℕ => Tf (max (n : ℝ) 5)) hYI
      (fun n σ hσ τ hτ => (hTf _ (hT5 n) σ hσ τ hτ).2)
    have hs := Prep1121DCtDecay.zero_sum_summable_of_pieces χ hχ δ hx
    have hL := Prep1121ContourShift.low_zeros_tendsto χ δ x hs _ hYtop
    have hlhs := ((hA.const_mul (2 * π : ℂ)⁻¹).sub (hB.const_mul (2 * π : ℂ)⁻¹)).add
      ((hH2.sub hH1).const_mul (2 * π * Complex.I)⁻¹)
    have hrhs : Tendsto (fun n : ℕ => (2 * π * Complex.I)⁻¹ *
        circleIntegral (MainLemma41Split123.contourIntegrand χ δ x) 0 r +
          SplitGaussian123.lowZeros χ δ x (Tf (max (n : ℝ) 5))) atTop
        (nhds ((2 * π * Complex.I)⁻¹ *
          circleIntegral (MainLemma41Split123.contourIntegrand χ δ x) 0 r +
          ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
            SplitGaussian123.zeroTerm χ δ x ρ.val)) :=
      tendsto_const_nhds.add hL
    have heq := tendsto_nhds_unique (hlhs.congr (fun n => hrect n)) hrhs
    have hline := Prep1121ContourShift.line_two_eq χ δ hx
    have hsplit := Prep1121ContourShift.zero_sum_split χ δ x T hs
    rw [if_neg hq]
    linear_combination hline - heq + hsplit
private theorem gaussian_mellin_recurrence_split_z9r4 (δ : ℝ) (s : ℂ) (hs : 0 < s.re) :
    s * SplitGaussian123.gaussianMellin δ s =
      SplitGaussian123.gaussianMellin δ (s + 2) -
        (2 * π * Complex.I * (δ : ℂ)) * SplitGaussian123.gaussianMellin δ (s + 1) := by
  have h := Continuation457.gaussian_mellin_recurrence δ s hs
  simpa only [gaussianMellin_split_eq_decomp_z9r4] using h
private theorem hasDerivAt_cpow_curve_ne_zero_z9r4 (x : ℝ) (hx : 0 < x) (ρ : ℂ) (hρ0 : ρ ≠ 0)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((x * Real.exp s : ℝ) : ℂ) ^ ρ)
      (ρ * ((x * Real.exp t : ℝ) : ℂ) ^ ρ) t := by
  have hy : (0 : ℝ) < x * Real.exp t := by positivity
  have hbase : HasDerivAt (fun s : ℝ => x * Real.exp s) (x * Real.exp t) t := by
    simpa [mul_comm] using (Real.hasDerivAt_exp t).const_mul x
  have hcp := hasDerivAt_ofReal_cpow_const (x := x * Real.exp t) hy.ne' (r := ρ) hρ0
  have hcomp := hcp.scomp t hbase
  have hyc : ((x * Real.exp t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpow : ((x * Real.exp t : ℝ) : ℂ) ^ (ρ - 1) * ((x * Real.exp t : ℝ) : ℂ)
      = ((x * Real.exp t : ℝ) : ℂ) ^ ρ := by
    calc ((x * Real.exp t : ℝ) : ℂ) ^ (ρ - 1) * ((x * Real.exp t : ℝ) : ℂ)
        = ((x * Real.exp t : ℝ) : ℂ) ^ (ρ - 1) *
            ((x * Real.exp t : ℝ) : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
      _ = ((x * Real.exp t : ℝ) : ℂ) ^ ((ρ - 1) + 1) := (Complex.cpow_add _ _ hyc).symm
      _ = ((x * Real.exp t : ℝ) : ℂ) ^ ρ := by congr 1; ring
  convert hcomp using 1
  · funext s
    rfl
  · simp only [Complex.real_smul]
    calc ρ * (((x * Real.exp t : ℝ) : ℂ) ^ ρ)
        = ρ * (((x * Real.exp t : ℝ) : ℂ) ^ (ρ - 1) *
            ((x * Real.exp t : ℝ) : ℂ)) := by rw [hpow]
      _ = (((x * Real.exp t : ℝ) : ℂ)) * (ρ * ((x * Real.exp t : ℝ) : ℂ) ^ (ρ - 1)) := by ring
private theorem hasDerivAt_contMellin_curve_z9r4 (δ x : ℝ) (hx : 0 < x)
    (z : ℂ) (hz : -1 < z.re) (hz0 : z ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => MainLemma41Split123.contMellin (δ * Real.exp s) z *
        ((x * Real.exp s : ℝ) : ℂ) ^ z)
      (SplitGaussian123.gaussianMellin (δ * Real.exp t) (z + 2) *
        ((x * Real.exp t : ℝ) : ℂ) ^ z) t := by
  have hz1pos : 0 < (z + 1).re := by
    have h1 : (z + 1).re = z.re + 1 := by simp
    linarith
  have hz2pos : 0 < (z + 2).re := by
    have h1 : (z + 2).re = z.re + 2 := by simp
    linarith
  have hG2 := hasDerivAt_gaussianMellin_curve_z9r4 δ (z + 2) hz2pos t
  have hG1 := hasDerivAt_gaussianMellin_curve_z9r4 δ (z + 1) hz1pos t
  have hd : HasDerivAt (fun s : ℝ => δ * Real.exp s) (δ * Real.exp t) t := by
    simpa [mul_comm] using (Real.hasDerivAt_exp t).const_mul δ
  have hdc : HasDerivAt (fun s : ℝ => ((δ * Real.exp s : ℝ) : ℂ))
      (((δ * Real.exp t : ℝ)) : ℂ) t := hd.ofReal_comp
  have hc : HasDerivAt (fun s : ℝ => (2 * π * Complex.I) * ((δ * Real.exp s : ℝ) : ℂ))
      ((2 * π * Complex.I) * ((δ * Real.exp t : ℝ) : ℂ)) t := hdc.const_mul (2 * π * Complex.I)
  have hmul := hc.mul hG1
  have hnum : HasDerivAt (fun s : ℝ =>
        SplitGaussian123.gaussianMellin (δ * Real.exp s) (z + 2) -
          (2 * π * Complex.I * ((δ * Real.exp s : ℝ) : ℂ)) *
            SplitGaussian123.gaussianMellin (δ * Real.exp s) (z + 1))
      ((((δ * Real.exp t : ℝ)) : ℂ) * ((2 * π * Complex.I) *
          SplitGaussian123.gaussianMellin (δ * Real.exp t) ((z + 2) + 1)) -
        (((2 * π * Complex.I) * ((δ * Real.exp t : ℝ) : ℂ)) *
            SplitGaussian123.gaussianMellin (δ * Real.exp t) (z + 1) +
          ((2 * π * Complex.I) * ((δ * Real.exp t : ℝ) : ℂ)) *
            ((((δ * Real.exp t : ℝ)) : ℂ) * ((2 * π * Complex.I) *
              SplitGaussian123.gaussianMellin (δ * Real.exp t) ((z + 1) + 1))))) t := by
    have hmul' : HasDerivAt (fun s : ℝ => (2 * π * Complex.I * ((δ * Real.exp s : ℝ) : ℂ)) *
          SplitGaussian123.gaussianMellin (δ * Real.exp s) (z + 1))
        (((2 * π * Complex.I) * ((δ * Real.exp t : ℝ) : ℂ)) *
            SplitGaussian123.gaussianMellin (δ * Real.exp t) (z + 1) +
          ((2 * π * Complex.I) * ((δ * Real.exp t : ℝ) : ℂ)) *
            ((((δ * Real.exp t : ℝ)) : ℂ) * ((2 * π * Complex.I) *
              SplitGaussian123.gaussianMellin (δ * Real.exp t) ((z + 1) + 1)))) t := by
      exact hmul
    exact hG2.sub hmul'
  have hEq : (fun s : ℝ => MainLemma41Split123.contMellin (δ * Real.exp s) z) =
      fun s : ℝ => (SplitGaussian123.gaussianMellin (δ * Real.exp s) (z + 2) -
          (2 * π * Complex.I * ((δ * Real.exp s : ℝ) : ℂ)) *
            SplitGaussian123.gaussianMellin (δ * Real.exp s) (z + 1)) / z := by
    funext s
    rw [Route669.contMellin_eq (δ * Real.exp s) z hz]
    simp only [Contour457.continuedGaussian, gaussianMellin_split_eq_decomp_z9r4]
  have hcm0 := hnum.div_const z
  have hcm : HasDerivAt (fun s : ℝ => MainLemma41Split123.contMellin (δ * Real.exp s) z)
      (((2 * π * Complex.I) * ((δ * Real.exp t : ℝ) : ℂ)) *
        SplitGaussian123.gaussianMellin (δ * Real.exp t) (z + 1)) t := by
    rw [hEq]
    refine hcm0.congr_deriv ?_
    rw [show (z + 2) + 1 = z + 3 by ring, show (z + 1) + 1 = z + 2 by ring]
    set G1 : ℂ := SplitGaussian123.gaussianMellin (δ * Real.exp t) (z + 1) with hG1def
    set G2 : ℂ := SplitGaussian123.gaussianMellin (δ * Real.exp t) (z + 2) with hG2def
    set G3 : ℂ := SplitGaussian123.gaussianMellin (δ * Real.exp t) (z + 3) with hG3def
    set K2 : ℂ := (2 * π * Complex.I) * ((δ * Real.exp t : ℝ) : ℂ) with hK2def
    have hrec2 : G3 = K2 * G2 + (z + 1) * G1 := by
      rw [hG1def, hG2def, hG3def, hK2def]
      have hrec := gaussian_mellin_recurrence_split_z9r4 (δ * Real.exp t) (z + 1) hz1pos
      rw [show (z + 1) + 2 = z + 3 by ring, show (z + 1) + 1 = z + 2 by ring] at hrec
      linear_combination -hrec
    have hnumval : (((δ * Real.exp t : ℝ) : ℂ) * ((2 * π * Complex.I) * G3) -
        (K2 * G1 + K2 * (((δ * Real.exp t : ℝ) : ℂ) * ((2 * π * Complex.I) * G2)))) =
        K2 * G1 * z := by
      rw [hrec2, hK2def]
      ring
    rw [hnumval]
    field_simp [hz0]
  have hCp := hasDerivAt_cpow_curve_ne_zero_z9r4 x hx z hz0 t
  have hprod := hcm.mul hCp
  convert hprod using 1
  have hcmv : z * MainLemma41Split123.contMellin (δ * Real.exp t) z =
      SplitGaussian123.gaussianMellin (δ * Real.exp t) (z + 2) -
        (2 * π * Complex.I * ((δ * Real.exp t : ℝ) : ℂ)) *
          SplitGaussian123.gaussianMellin (δ * Real.exp t) (z + 1) := by
    rw [Route669.contMellin_eq (δ * Real.exp t) z hz]
    simp only [Contour457.continuedGaussian, gaussianMellin_split_eq_decomp_z9r4]
    field_simp [hz0]
  set K : ℂ := (2 * π * Complex.I) * ((δ * Real.exp t : ℝ) : ℂ) with hK
  set G1 : ℂ := SplitGaussian123.gaussianMellin (δ * Real.exp t) (z + 1) with hG1def
  set G2 : ℂ := SplitGaussian123.gaussianMellin (δ * Real.exp t) (z + 2) with hG2def
  set xz : ℂ := ((x * Real.exp t : ℝ) : ℂ) ^ z with hxz
  have hcz : z * MainLemma41Split123.contMellin (δ * Real.exp t) z = G2 - K * G1 := by
    simpa only [hK, hG1def, hG2def] using hcmv
  have hcz' : MainLemma41Split123.contMellin (δ * Real.exp t) z * z = G2 - K * G1 := by
    rw [mul_comm]; exact hcz
  linear_combination -xz * hcz'
private theorem differentiableOn_logDeriv_z9r4 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (r : ℝ) (hr : 0 < r) (hr2 : r < 1 / 4)
    (hgood : ∀ z ∈ Metric.closedBall (0 : ℂ) r \ {0}, χ.LFunction z ≠ 0 ∧ -1 < z.re) :
    DifferentiableOn ℂ (fun z : ℂ => deriv (DirichletCharacter.LFunction χ) z /
      DirichletCharacter.LFunction χ z) (Metric.closedBall 0 r \ {0}) := by
  intro z hz
  have hzre : -1 < z.re := (hgood z hz).2
  by_cases hq : q = 1
  · subst q
    have hχ1 : χ = 1 := Subsingleton.elim _ 1
    subst χ
    have hz1 : z ≠ 1 := by
      have hmem : ‖z‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz.1
      have hle : z.re ≤ r := by
        have := (abs_le.mp (Complex.abs_re_le_norm z)).2
        linarith
      intro h; rw [h] at hle; norm_num at hle; linarith
    have ha : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simpa using hz1)
    have hL0 : riemannZeta z ≠ 0 := by
      simpa only [DirichletCharacter.LFunction_modOne_eq] using (hgood z hz).1
    have hd : DifferentiableAt ℂ (deriv riemannZeta) z := ha.deriv.differentiableAt
    have hres : DifferentiableWithinAt ℂ (fun w : ℂ => deriv riemannZeta w / riemannZeta w)
        (Metric.closedBall 0 r \ {0}) z :=
      (hd.div ha.differentiableAt hL0).differentiableWithinAt
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hres
  · have hχ1 := Linnik.ExplicitFormula.ne_one_of_isPrimitive hχ hq
    have hent : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ1
    have hd : DifferentiableAt ℂ (deriv χ.LFunction) z := (hent.analyticAt z).deriv.differentiableAt
    exact (hd.div (hent z) (hgood z hz).1).differentiableWithinAt
private lemma norm_cpow_sphere_le_z9r4 (x : ℝ) (hx : 1 ≤ x) (r : ℝ) (hr : 0 ≤ r)
    (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) |r|) (lam : ℝ) (hlam : |lam| < 1) :
    ‖((x * Real.exp lam : ℝ) : ℂ) ^ z‖ ≤ max ((x * Real.exp 1) ^ r) (Real.exp r) := by
  have hbpos : 0 < x * Real.exp lam := by positivity
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hbpos]
  have hzn : ‖z‖ = |r| := by simpa [Metric.mem_sphere] using hz
  have hzr : ‖z‖ = r := by rw [hzn, abs_of_nonneg hr]
  have hzabs : |z.re| ≤ r := by
    have := Complex.abs_re_le_norm z
    rw [hzr] at this; exact this
  have hzlo : -r ≤ z.re := (abs_le.mp hzabs).1
  have hzhi : z.re ≤ r := (abs_le.mp hzabs).2
  have hlam_lt : lam < 1 := (abs_lt.mp hlam).2
  have hlam_gt : -1 < lam := (abs_lt.mp hlam).1
  have he_ge : Real.exp (-1) ≤ Real.exp lam := Real.exp_le_exp.mpr hlam_gt.le
  have he_le : Real.exp lam ≤ Real.exp 1 := Real.exp_le_exp.mpr hlam_lt.le
  have hb_ge : Real.exp (-1) ≤ x * Real.exp lam := by
    have hexp1 : (1 : ℝ) ≤ x := hx
    nlinarith [Real.exp_pos lam]
  have hb_le : x * Real.exp lam ≤ x * Real.exp 1 :=
    mul_le_mul_of_nonneg_left he_le (by linarith)
  rcases le_or_gt 1 (x * Real.exp lam) with h1 | h1
  · calc (x * Real.exp lam) ^ z.re ≤ (x * Real.exp lam) ^ r :=
        Real.rpow_le_rpow_of_exponent_le h1 hzhi
      _ ≤ (x * Real.exp 1) ^ r := Real.rpow_le_rpow hbpos.le hb_le hr
      _ ≤ max ((x * Real.exp 1) ^ r) (Real.exp r) := le_max_left _ _
  · have h1le : x * Real.exp lam ≤ 1 := le_of_lt h1
    have hstep1 : (x * Real.exp lam) ^ z.re ≤ (x * Real.exp lam) ^ (-r) :=
      Real.rpow_le_rpow_of_exponent_ge hbpos h1le hzlo
    have hinv : (x * Real.exp lam)⁻¹ ≤ Real.exp 1 := by
      calc (x * Real.exp lam)⁻¹ ≤ (Real.exp (-1))⁻¹ := inv_anti₀ (Real.exp_pos (-1)) hb_ge
        _ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
    have hstep2 : (x * Real.exp lam) ^ (-r) ≤ Real.exp r := by
      rw [Real.rpow_neg_eq_inv_rpow]
      calc ((x * Real.exp lam)⁻¹) ^ r ≤ (Real.exp 1) ^ r :=
            Real.rpow_le_rpow (inv_nonneg.mpr hbpos.le) hinv hr
        _ = Real.exp r := by
            rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    calc (x * Real.exp lam) ^ z.re ≤ (x * Real.exp lam) ^ (-r) := hstep1
      _ ≤ Real.exp r := hstep2
      _ ≤ max ((x * Real.exp 1) ^ r) (Real.exp r) := le_max_right _ _
private theorem hasDerivAt_contourIntegrand_curve_z9r4 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ x : ℝ) (hx : 0 < x) (z : ℂ) (hz : -1 < z.re)
    (hz0 : z ≠ 0) (lam : ℝ) :
    HasDerivAt (fun s : ℝ => MainLemma41Split123.contourIntegrand χ (δ * Real.exp s)
        (x * Real.exp s) z)
      ((deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z) *
        (SplitGaussian123.gaussianMellin (δ * Real.exp lam) (z + 2) *
          ((x * Real.exp lam : ℝ) : ℂ) ^ z)) lam := by
  have h := hasDerivAt_contMellin_curve_z9r4 δ x hx z hz hz0 lam
  have hc := h.const_mul (deriv (DirichletCharacter.LFunction χ) z /
    DirichletCharacter.LFunction χ z)
  convert hc using 1
  · funext s
    simp only [MainLemma41Split123.contourIntegrand]
    ring
private theorem hasDerivAt_circle_curve_z9r4 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (x : ℝ) (hx : 1 ≤ x)
    (δ r : ℝ) (hr : 0 < r) (hr2 : r < 1 / 4)
    (hgood : ∀ z ∈ Metric.closedBall (0 : ℂ) r \ {0}, χ.LFunction z ≠ 0 ∧ -1 < z.re)
    (hdiff : ∀ (x' : ℝ), 0 < x' → ∀ δ' : ℝ,
      DifferentiableOn ℂ (MainLemma41Split123.contourIntegrand χ δ' x')
        (Metric.closedBall 0 r \ {0})) :
    HasDerivAt (fun lam : ℝ => circleIntegral
        (MainLemma41Split123.contourIntegrand χ (δ * Real.exp lam) (x * Real.exp lam)) 0 r)
      (circleIntegral (fun z : ℂ => deriv (DirichletCharacter.LFunction χ) z /
          DirichletCharacter.LFunction χ z *
          (SplitGaussian123.gaussianMellin δ (z + 2) * (x : ℂ) ^ z)) 0 r) 0 := by
  have hx0 : 0 < x := by linarith
  let F : ℝ → ℂ → ℂ := fun lam z =>
    MainLemma41Split123.contourIntegrand χ (δ * Real.exp lam) (x * Real.exp lam) z
  let F' : ℝ → ℂ → ℂ := fun lam z =>
    deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z *
      (SplitGaussian123.gaussianMellin (δ * Real.exp lam) (z + 2) *
        ((x * Real.exp lam : ℝ) : ℂ) ^ z)
  have hsub : Metric.sphere (0 : ℂ) |r| ⊆ Metric.closedBall 0 r \ {0} := by
    intro z hz
    have hzn : ‖z‖ = |r| := by simpa [Metric.mem_sphere] using hz
    have hzr : ‖z‖ = r := by rw [hzn, abs_of_pos hr]
    refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
    · simpa [dist_eq_norm, hzr] using le_rfl
    · intro hz0
      rw [Set.mem_singleton_iff] at hz0
      subst z
      simp at hzr
      exact hr.ne' hzr.symm
  have hlogdiff := differentiableOn_logDeriv_z9r4 χ hχ r hr hr2 hgood
  have hcont_F : ∀ lam : ℝ, ContinuousOn (F lam) (Metric.sphere (0 : ℂ) |r|) := by
    intro lam
    have hd : DifferentiableOn ℂ (F lam) (Metric.closedBall 0 r \ {0}) :=
      hdiff (x * Real.exp lam) (by positivity) (δ * Real.exp lam)
    exact hd.continuousOn.mono hsub
  have hF_meas : ∀ᶠ lam in nhds (0 : ℝ),
      AEStronglyMeasurable (fun θ : ℝ => F lam (circleMap (0 : ℂ) r θ))
        (volume.restrict (Ι 0 (2 * π))) := by
    refine Filter.Eventually.of_forall fun lam => ?_
    have hcomp : Continuous (fun θ : ℝ => F lam (circleMap (0 : ℂ) r θ)) :=
      (hcont_F lam).comp_continuous (continuous_circleMap (0 : ℂ) r)
        (fun θ => by
          simpa [abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ)
    exact hcomp.aestronglyMeasurable
  have hF_int : CircleIntegrable (F 0) 0 r := (hcont_F 0).circleIntegrable'
  have hcont_F'0 : ContinuousOn (F' 0) (Metric.sphere (0 : ℂ) |r|) := by
    have hd : DifferentiableOn ℂ (F' 0) (Metric.closedBall 0 r \ {0}) := by
      intro z hz
      have hzre : -1 < z.re := (hgood z hz).2
      have hlogd := hlogdiff z hz
      have hGdiff : DifferentiableAt ℂ (SplitGaussian123.gaussianMellin δ) (z + 2) := by
        rw [gaussianMellin_split_eq_decomp_z9r4]
        exact Continuation457.gaussian_mellin_differentiable δ (z + 2) (by
          have h2 : (z + 2).re = z.re + 2 := by simp
          linarith)
      have hG : DifferentiableWithinAt ℂ (fun w : ℂ => SplitGaussian123.gaussianMellin δ (w + 2))
          (Metric.closedBall 0 r \ {0}) z :=
        (hGdiff.comp z (differentiableAt_id.add_const 2)).differentiableWithinAt
      have hx0c : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
      have hX : DifferentiableWithinAt ℂ (fun w : ℂ => (x : ℂ) ^ w)
          (Metric.closedBall 0 r \ {0}) z :=
        (differentiableAt_id.const_cpow (Or.inl hx0c)).differentiableWithinAt
      have hres := hlogd.mul (hG.mul hX)
      convert hres using 1
      funext w
      simp only [Pi.mul_apply, F', Real.exp_zero, mul_one, Complex.ofReal_one]
    exact hd.continuousOn.mono hsub
  have hF'_meas : AEStronglyMeasurable (fun θ : ℝ => F' 0 (circleMap (0 : ℂ) r θ))
      (volume.restrict (Ι 0 (2 * π))) := by
    have hcomp : Continuous (fun θ : ℝ => F' 0 (circleMap (0 : ℂ) r θ)) :=
      (hcont_F'0).comp_continuous (continuous_circleMap (0 : ℂ) r)
        (fun θ => by
          simpa [abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ)
    exact hcomp.aestronglyMeasurable
  obtain ⟨B, hB0, hB⟩ := gaussianMellin_uniform_wide_all_z9r4
  let Cx : ℝ := max ((x * Real.exp 1) ^ r) (Real.exp r)
  have hCx0 : 0 ≤ Cx := by
    refine le_trans ?_ (le_max_left _ _)
    exact Real.rpow_nonneg (by positivity) r
  have hlogcont : ContinuousOn (fun z : ℂ => ‖deriv (DirichletCharacter.LFunction χ) z /
      DirichletCharacter.LFunction χ z‖) (Metric.sphere (0 : ℂ) |r|) :=
    (hlogdiff.continuousOn.mono hsub).norm
  have hbound_int : CircleIntegrable (fun z : ℂ => (B * Cx) *
      ‖deriv (DirichletCharacter.LFunction χ) z /
        DirichletCharacter.LFunction χ z‖) 0 r :=
    (continuousOn_const.mul hlogcont).circleIntegrable'
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) |r|, ∀ lam ∈ Metric.ball (0 : ℝ) 1,
      ‖F' lam z‖ ≤ (B * Cx) * ‖deriv (DirichletCharacter.LFunction χ) z /
        DirichletCharacter.LFunction χ z‖ := by
    intro z hz lam hlam
    have hlamabs : |lam| < 1 := by simpa [Real.dist_eq, sub_zero] using Metric.mem_ball.mp hlam
    have hzn : ‖z‖ = r := by
      have h1 : ‖z‖ = |r| := by simpa [Metric.mem_sphere] using hz
      rw [h1, abs_of_pos hr]
    have hre_le : z.re ≤ r := by
      have := Complex.abs_re_le_norm z
      rw [hzn] at this
      exact (abs_le.mp this).2
    have hre_ge : -r ≤ z.re := by
      have := Complex.abs_re_le_norm z
      rw [hzn] at this
      exact (abs_le.mp this).1
    have harge : z + 2 = ((z.re + 2 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp <;> ring
    have hσ1 : (1 / 2 : ℝ) ≤ z.re + 2 := by linarith
    have hσ2 : z.re + 2 ≤ 8 := by linarith
    have hGdec : ‖SplitGaussian123.gaussianMellin (δ * Real.exp lam) (z + 2)‖ ≤ B := by
      rw [harge]
      have hre2 : ((((z.re + 2 : ℝ)) : ℂ) + (z.im : ℂ) * Complex.I).re = z.re + 2 := by simp
      exact hB (δ * Real.exp lam) ((((z.re + 2 : ℝ)) : ℂ) + (z.im : ℂ) * Complex.I)
        (by rw [hre2]; exact hσ1) (by rw [hre2]; exact hσ2)
    have hXle := norm_cpow_sphere_le_z9r4 x hx r hr.le z hz lam hlamabs
    have hXle' : ‖((x * Real.exp lam : ℝ) : ℂ) ^ z‖ ≤ Cx := hXle
    have hnorm : ‖F' lam z‖ = ‖deriv (DirichletCharacter.LFunction χ) z /
        DirichletCharacter.LFunction χ z‖ *
        (‖SplitGaussian123.gaussianMellin (δ * Real.exp lam) (z + 2)‖ *
          ‖((x * Real.exp lam : ℝ) : ℂ) ^ z‖) := by
      simp only [F', norm_mul]
    rw [hnorm]
    calc ‖deriv (DirichletCharacter.LFunction χ) z /
            DirichletCharacter.LFunction χ z‖ *
          (‖SplitGaussian123.gaussianMellin (δ * Real.exp lam) (z + 2)‖ *
            ‖((x * Real.exp lam : ℝ) : ℂ) ^ z‖)
        ≤ ‖deriv (DirichletCharacter.LFunction χ) z /
            DirichletCharacter.LFunction χ z‖ * (B * Cx) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul hGdec hXle' (norm_nonneg _) hB0
      _ = (B * Cx) * ‖deriv (DirichletCharacter.LFunction χ) z /
            DirichletCharacter.LFunction χ z‖ := by ring
  have hdiff_circ : ∀ z ∈ Metric.sphere (0 : ℂ) |r|, ∀ lam ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => F s z) (F' lam z) lam := by
    intro z hz lam hlam
    have hzmem : z ∈ Metric.closedBall 0 r \ {0} := hsub hz
    have hz1 : -1 < z.re := (hgood z hzmem).2
    have hz0 : z ≠ 0 := by simpa using hzmem.2
    have h := hasDerivAt_contourIntegrand_curve_z9r4 q χ δ x hx0 z hz1 hz0 lam
    simpa only [F, F'] using h
  have hres := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (c := (0 : ℂ)) (R := r) (F := F) (F' := F') (x₀ := (0 : ℝ))
    (s := Metric.ball (0 : ℝ) 1) (bound := fun z : ℂ =>
      (B * Cx) * ‖deriv (DirichletCharacter.LFunction χ) z /
        DirichletCharacter.LFunction χ z‖)
    (Metric.ball_mem_nhds 0 zero_lt_one) hF_meas hF_int hF'_meas hbound hbound_int hdiff_circ
  have hF'0 : F' 0 = fun z : ℂ => deriv (DirichletCharacter.LFunction χ) z /
      DirichletCharacter.LFunction χ z *
        (SplitGaussian123.gaussianMellin δ (z + 2) * (x : ℂ) ^ z) := by
    funext z
    simp only [F', Real.exp_zero, mul_one, Complex.ofReal_one]
  exact hres.2.congr_deriv (congrArg (fun f : ℂ → ℂ => circleIntegral f 0 r) hF'0)
private theorem hasDerivAt_lineIntegral_curve_z9r4 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (x : ℝ) (hx : 1 ≤ x) (δ : ℝ) :
    HasDerivAt (fun lam : ℝ => ∫ τ : ℝ,
        MainLemma41Split123.contourIntegrand χ (δ * Real.exp lam) (x * Real.exp lam)
          ((-1 / 2 : ℂ) + τ * Complex.I))
      (∫ τ : ℝ, deriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + τ * Complex.I) /
          DirichletCharacter.LFunction χ ((-1 / 2 : ℂ) + τ * Complex.I) *
          (SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 2) *
            (x : ℂ) ^ ((-1 / 2 : ℂ) + τ * Complex.I))) 0 := by
  have hx0 : 0 < x := by linarith
  let z : ℝ → ℂ := fun τ => (-1 / 2 : ℂ) + τ * Complex.I
  have hzre : ∀ τ : ℝ, (z τ).re = -1 / 2 := by intro τ; simp [z]
  have hzim : ∀ τ : ℝ, (z τ).im = τ := by intro τ; simp [z]
  have hzcont : Continuous z := by simp only [z]; fun_prop
  let F : ℝ → ℝ → ℂ := fun lam τ =>
    MainLemma41Split123.contourIntegrand χ (δ * Real.exp lam) (x * Real.exp lam) (z τ)
  let F' : ℝ → ℝ → ℂ := fun lam τ =>
    deriv (DirichletCharacter.LFunction χ) (z τ) / DirichletCharacter.LFunction χ (z τ) *
      (SplitGaussian123.gaussianMellin (δ * Real.exp lam) (z τ + 2) *
        ((x * Real.exp lam : ℝ) : ℂ) ^ z τ)
  have hcm_cont : ∀ d : ℝ, Continuous (fun τ : ℝ => MainLemma41Split123.contMellin d (z τ)) := by
    intro d
    refine continuous_iff_continuousAt.mpr fun τ => ?_
    have hz1 : -1 < (z τ).re := by rw [hzre]; norm_num
    have hz0 : z τ ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      rw [hzre, Complex.zero_re] at hre
      norm_num at hre
    exact (Route669.contMellin_differentiableAt d (z τ) hz1 hz0).continuousAt.comp
      hzcont.continuousAt
  have hG_cont : ∀ d : ℝ, Continuous (fun τ : ℝ => SplitGaussian123.gaussianMellin d (z τ + 2)) := by
    intro d
    refine continuous_iff_continuousAt.mpr fun τ => ?_
    have hGdiff0 : DifferentiableAt ℂ (SplitGaussian123.gaussianMellin d) (z τ + 2) := by
      rw [gaussianMellin_split_eq_decomp_z9r4]
      exact Continuation457.gaussian_mellin_differentiable d (z τ + 2) (by
        simp only [Complex.add_re, Complex.natCast_re]
        rw [hzre]
        norm_num)
    have hz2 : Continuous (fun τ : ℝ => z τ + 2) := hzcont.add continuous_const
    exact ContinuousAt.comp' hGdiff0.continuousAt hz2.continuousAt
  have hX_cont : ∀ d : ℝ, Continuous (fun τ : ℝ => ((x * Real.exp d : ℝ) : ℂ) ^ z τ) := by
    intro d
    have hbase : ((x * Real.exp d : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < x * Real.exp d := by positivity
      exact_mod_cast this.ne'
    refine continuous_iff_continuousAt.mpr fun τ => ?_
    exact (continuousAt_const_cpow hbase).comp hzcont.continuousAt
  have hF_meas : ∀ᶠ lam in nhds (0 : ℝ), AEStronglyMeasurable (F lam) volume := by
    refine Filter.Eventually.of_forall fun lam => ?_
    have hlog := Prep1121DLineCont.logDeriv_line_continuous hχ
    have hcm := hcm_cont (δ * Real.exp lam)
    have hX := hX_cont lam
    have hcont : Continuous (F lam) := by
      have hfun : F lam = fun τ : ℝ => deriv (DirichletCharacter.LFunction χ) (z τ) /
          DirichletCharacter.LFunction χ (z τ) *
            (MainLemma41Split123.contMellin (δ * Real.exp lam) (z τ) *
              ((x * Real.exp lam : ℝ) : ℂ) ^ z τ) := by
        funext τ
        simp only [F, MainLemma41Split123.contourIntegrand]
        ring
      rw [hfun]
      exact hlog.mul (hcm.mul hX)
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    have h := Prep1121ContourShift.line_minus_half_integrable χ δ hx
    simpa only [F, z, Real.exp_zero, mul_one] using h
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have hlog := Prep1121DLineCont.logDeriv_line_continuous hχ
    have hG := hG_cont δ
    have hX : Continuous (fun τ : ℝ => (x : ℂ) ^ z τ) := by
      simpa only [Real.exp_zero, mul_one, Complex.ofReal_one] using hX_cont 0
    have hcont : Continuous (F' 0) := by
      have hfun : F' 0 = fun τ : ℝ => deriv (DirichletCharacter.LFunction χ) (z τ) /
          DirichletCharacter.LFunction χ (z τ) *
            (SplitGaussian123.gaussianMellin δ (z τ + 2) * (x : ℂ) ^ z τ) := by
        funext τ
        simp only [F', Real.exp_zero, mul_one, Complex.ofReal_one, one_mul]
      rw [hfun]
      exact hlog.mul (hG.mul hX)
    exact hcont.aestronglyMeasurable
  obtain ⟨K, hK0, hKdec⟩ := gaussianMellin_decay_wide_all_z9r4 (|δ| * Real.exp 1)
    (by positivity)
  let f : ℝ → ℂ := fun τ => (deriv (DirichletCharacter.LFunction χ) (z τ) /
      DirichletCharacter.LFunction χ (z τ)) / z τ
  let h : ℝ → ℝ := fun τ => ‖z τ‖ / (1 + τ ^ 2)
  let bound : ℝ → ℝ := fun τ => (K * Real.exp (1 / 2)) * (‖f τ‖ * h τ)
  have hhcont : Continuous h := by
    have hznorm : Continuous (fun τ : ℝ => ‖z τ‖) := hzcont.norm
    exact hznorm.div (by fun_prop) (fun τ => by positivity)
  have hh_sq_int : Integrable (fun τ : ℝ => ‖h τ‖ ^ 2) volume := by
    refine Integrable.mono' integrable_inv_one_add_sq
      ((hhcont.norm).pow 2).aestronglyMeasurable ?_
    filter_upwards with τ
    have hden : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have hzsq : ‖z τ‖ ^ 2 = 1 / 4 + τ ^ 2 := by
      have h1 : ‖z τ‖ ^ 2 = (z τ).re ^ 2 + (z τ).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [h1, hzre, hzim]
      norm_num
    have hle : ‖z τ‖ ^ 2 ≤ 1 + τ ^ 2 := by rw [hzsq]; linarith [sq_nonneg τ]
    have hmain : ‖z τ‖ ^ 2 / (1 + τ ^ 2) ^ 2 ≤ (1 + τ ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 + τ ^ 2) ^ 2)]
      have hstep : (1 + τ ^ 2)⁻¹ * (1 + τ ^ 2) ^ 2 = 1 + τ ^ 2 := by
        field_simp
      rw [hstep]
      exact hle
    have hhv : ‖h τ‖ = ‖z τ‖ / (1 + τ ^ 2) := by
      simp only [h]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hhv]
    have hnm : ‖(‖z τ‖ / (1 + τ ^ 2)) ^ 2‖ = ‖z τ‖ ^ 2 / (1 + τ ^ 2) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow]
    rw [hnm]
    exact hmain
  have hh_mem : MemLp h 2 := (memLp_two_iff_integrable_sq_norm hhcont.aestronglyMeasurable).mpr hh_sq_int
  have hf_mem : MemLp f 2 := by
    obtain ⟨hL, -⟩ := LeanLab.HelfgottMajor.Lemma41Frontier1122.log_energy_wired (q := q) (χ := χ) hχ
    simpa only [f, z] using hL
  haveI : ENNReal.HolderTriple (2 : ℝ≥0∞) (2 : ℝ≥0∞) 1 :=
    ⟨by simpa using ENNReal.inv_two_add_inv_two⟩
  have hint : Integrable (fun τ : ℝ => ‖f τ‖ * h τ) volume :=
    MemLp.integrable_mul hf_mem.norm hh_mem
  have hbound_int : Integrable bound volume := by
    simpa only [bound] using hint.const_mul (K * Real.exp (1 / 2))
  have hbound : ∀ᵐ τ ∂volume, ∀ lam ∈ Metric.ball (0 : ℝ) 1, ‖F' lam τ‖ ≤ bound τ := by
    refine Filter.Eventually.of_forall fun τ => ?_
    intro lam hlam
    have hlamabs : |lam| < 1 := by simpa [Real.dist_eq, sub_zero] using Metric.mem_ball.mp hlam
    have hz0 : z τ ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      rw [hzre, Complex.zero_re] at hre
      norm_num at hre
    have hδabs : |δ * Real.exp lam| ≤ |δ| * Real.exp 1 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos lam)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_lt (abs_lt.mp hlamabs).2))
        (abs_nonneg δ)
    have hzarg : z τ + 2 = ((3 / 2 : ℝ) : ℂ) + τ * Complex.I := by
      apply Complex.ext <;> simp [z] <;> ring
    have hGdec : ‖SplitGaussian123.gaussianMellin (δ * Real.exp lam) (z τ + 2)‖ ≤
        K / (1 + τ ^ 2) := by
      rw [hzarg]
      exact hKdec (δ * Real.exp lam) hδabs (3 / 2) (by norm_num) (by norm_num) τ
    have hbpos : (0 : ℝ) < x * Real.exp lam := by positivity
    have hXle : ‖((x * Real.exp lam : ℝ) : ℂ) ^ z τ‖ ≤ Real.exp (1 / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hbpos, hzre]
      have hb_ge : Real.exp (-1) ≤ x * Real.exp lam := by
        have he_ge : Real.exp (-1) ≤ Real.exp lam :=
          Real.exp_le_exp.mpr (le_of_lt (abs_lt.mp hlamabs).1)
        have hexp1 : (1 : ℝ) ≤ x := hx
        nlinarith [Real.exp_pos lam]
      have hinv : (x * Real.exp lam)⁻¹ ≤ Real.exp 1 := by
        calc (x * Real.exp lam)⁻¹ ≤ (Real.exp (-1))⁻¹ := inv_anti₀ (Real.exp_pos (-1)) hb_ge
          _ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
      rw [show (-1 / 2 : ℝ) = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg_eq_inv_rpow]
      calc ((x * Real.exp lam)⁻¹) ^ ((1 : ℝ) / 2) ≤ (Real.exp 1) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (inv_nonneg.mpr hbpos.le) hinv (by norm_num)
        _ = Real.exp (1 / 2) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    have hnorm : ‖F' lam τ‖ = ‖deriv (DirichletCharacter.LFunction χ) (z τ) /
        DirichletCharacter.LFunction χ (z τ)‖ *
          (‖SplitGaussian123.gaussianMellin (δ * Real.exp lam) (z τ + 2)‖ *
            ‖((x * Real.exp lam : ℝ) : ℂ) ^ z τ‖) := by
      simp only [F', norm_mul]
    have hsplit : ‖deriv (DirichletCharacter.LFunction χ) (z τ) /
        DirichletCharacter.LFunction χ (z τ)‖ = ‖f τ‖ * ‖z τ‖ := by
      have hv : deriv (DirichletCharacter.LFunction χ) (z τ) /
          DirichletCharacter.LFunction χ (z τ) = f τ * z τ := by
        simp only [f]
        field_simp [hz0]
      rw [hv, norm_mul]
    rw [hnorm, hsplit]
    have hprod : ‖SplitGaussian123.gaussianMellin (δ * Real.exp lam) (z τ + 2)‖ *
        ‖((x * Real.exp lam : ℝ) : ℂ) ^ z τ‖ ≤ (K / (1 + τ ^ 2)) * Real.exp (1 / 2) :=
      mul_le_mul hGdec hXle (norm_nonneg _) (by positivity)
    calc ‖f τ‖ * ‖z τ‖ *
          (‖SplitGaussian123.gaussianMellin (δ * Real.exp lam) (z τ + 2)‖ *
            ‖((x * Real.exp lam : ℝ) : ℂ) ^ z τ‖)
        ≤ ‖f τ‖ * ‖z τ‖ * ((K / (1 + τ ^ 2)) * Real.exp (1 / 2)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = bound τ := by
          simp only [bound, h]
          ring
  have hdiff_pt : ∀ᵐ τ ∂volume, ∀ lam ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => F s τ) (F' lam τ) lam := by
    refine Filter.Eventually.of_forall fun τ => ?_
    intro lam hlam
    have hz1 : -1 < (z τ).re := by rw [hzre]; norm_num
    have hz0 : z τ ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      rw [hzre, Complex.zero_re] at hre
      norm_num at hre
    have h := hasDerivAt_contourIntegrand_curve_z9r4 q χ δ x hx0 (z τ) hz1 hz0 lam
    simpa only [F, F'] using h
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (bound := bound) (x₀ := (0 : ℝ))
    (s := Metric.ball (0 : ℝ) 1)
    (Metric.ball_mem_nhds 0 zero_lt_one) hF_meas hF_int hF'_meas hbound hbound_int hdiff_pt
  refine hres.2.congr_deriv ?_
  apply integral_congr_ae
  filter_upwards with τ
  simp only [F', z, Real.exp_zero, mul_one, Complex.ofReal_one]
private lemma gamma_three_half_z9r4 : Gamma (3 / 2 : ℝ) = √π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    Gamma_one_half_eq]
  ring
private lemma gaussian_moment_two_z9r4 :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (2 : ℝ) * Real.exp (-t ^ 2)) = √π / 4 := by
  have h := Gaussian269.gaussian_moment 3 1 (by norm_num) (by norm_num)
  have hR : (1 / 2 : ℝ) * (1 / 1 : ℝ) ^ ((3 : ℝ) / 2) * Gamma (3 / 2) = √π / 4 := by
    rw [gamma_three_half_z9r4, show (1 / 1 : ℝ) = 1 by norm_num, Real.one_rpow]
    ring
  rw [hR] at h
  simpa only [show (3 : ℝ) - 1 = 2 by norm_num, one_mul] using h
private lemma gaussian_moment_four_z9r4 :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (4 : ℝ) * Real.exp (-t ^ 2)) = 3 * √π / 8 := by
  have h := Gaussian269.gaussian_moment 5 1 (by norm_num) (by norm_num)
  have h52 : Gamma (5 / 2 : ℝ) = 3 * √π / 4 := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      gamma_three_half_z9r4]
    ring
  have hR : (1 / 2 : ℝ) * (1 / 1 : ℝ) ^ ((5 : ℝ) / 2) * (3 * √π / 4) = 3 * √π / 8 := by
    rw [show (1 / 1 : ℝ) = 1 by norm_num, Real.one_rpow]
    ring
  rw [h52, hR] at h
  simpa only [show (5 : ℝ) - 1 = 4 by norm_num, one_mul] using h
private lemma gaussian_moment_six_z9r4 :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (6 : ℝ) * Real.exp (-t ^ 2)) = 15 * √π / 16 := by
  have h := Gaussian269.gaussian_moment 7 1 (by norm_num) (by norm_num)
  have h52 : Gamma (5 / 2 : ℝ) = 3 * √π / 4 := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      gamma_three_half_z9r4]
    ring
  have h72 : Gamma (7 / 2 : ℝ) = 15 * √π / 8 := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), h52]
    ring
  have hR : (1 / 2 : ℝ) * (1 / 1 : ℝ) ^ ((7 : ℝ) / 2) * (15 * √π / 8) = 15 * √π / 16 := by
    rw [show (1 / 1 : ℝ) = 1 by norm_num, Real.one_rpow]
    ring
  rw [h72, hR] at h
  simpa only [show (7 : ℝ) - 1 = 6 by norm_num, one_mul] using h
private lemma integrableOn_rpow_exp_half_z9r4 (s : ℝ) (hs : -1 < s) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-t ^ 2 / 2)) (Set.Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) (s := s) hs
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  congr 1
  ring
private theorem profile_exp_half_props_z9r4 (f : ℝ → ℂ) (g : ℝ → ℝ) (hfcont : Continuous f)
    (hbound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖f t‖ ≤ g t)
    (hg1 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ)) * g t) (Set.Ioi (0 : ℝ)))
    (hg2 : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ)) * (g t) ^ 2) (Set.Ioi (0 : ℝ))) :
    Integrable (fun u : ℝ => Real.exp (u / 2) • f (Real.exp (-u))) ∧
    MemLp (fun u : ℝ => Real.exp (u / 2) • f (Real.exp (-u))) 2 := by
  have hp1 : ContinuousOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ)) • f t) (Set.Ioi (0 : ℝ)) := by
    have hrw : (fun t : ℝ => t ^ (-(3 / 2 : ℝ)) • f t) =
        fun t : ℝ => (((t ^ (-(3 / 2 : ℝ)) : ℝ)) : ℂ) * f t := by
      funext t
      rw [Complex.real_smul]
    rw [hrw]
    have h1 : ContinuousOn (fun t : ℝ => (((t ^ (-(3 / 2 : ℝ)) : ℝ)) : ℂ)) (Set.Ioi (0 : ℝ)) :=
      Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const (p := (-(3 / 2 : ℝ))) (fun t ht => Or.inl (ne_of_gt ht)))
    exact h1.mul hfcont.continuousOn
  have hF1 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ)) • f t) (Set.Ioi (0 : ℝ)) := by
    refine Integrable.mono' (μ := volume.restrict (Set.Ioi (0 : ℝ))) hg1
      (hp1.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpos : 0 ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (hbound t ht) hpos
  have hp2 : ContinuousOn (fun t : ℝ => t ^ (-(2 : ℝ)) * ‖f t‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
    (continuousOn_id.rpow_const (p := (-(2 : ℝ))) (fun t ht => Or.inl (ne_of_gt ht))).mul
      ((hfcont.continuousOn.norm).pow 2)
  have hF2 : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ)) * ‖f t‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
    refine Integrable.mono' (μ := volume.restrict (Set.Ioi (0 : ℝ))) hg2
      (hp2.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpos : 0 ≤ t ^ (-(2 : ℝ)) := Real.rpow_nonneg ht.le _
    have hle := hbound t ht
    have hsq : ‖f t‖ ^ 2 ≤ (g t) ^ 2 := by nlinarith [norm_nonneg (f t)]
    have hnonneg : 0 ≤ t ^ (-(2 : ℝ)) * ‖f t‖ ^ 2 := mul_nonneg hpos (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left hsq hpos
  have hint : Integrable (fun u : ℝ => Real.exp (u / 2) • f (Real.exp (-u))) := by
    have hG : Integrable (fun x : ℝ => Real.exp x • (Real.exp x ^ (-(3 / 2 : ℝ)) • f (Real.exp x))) :=
      (integrable_comp_exp (fun t : ℝ => t ^ (-(3 / 2 : ℝ)) • f t)).mpr hF1
    have hcomp := hG.comp_neg
    refine hcomp.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [Function.comp_apply, neg_neg]
    rw [smul_smul]
    have hs : Real.exp (-u) * Real.exp (-u) ^ (-(3 / 2 : ℝ)) = Real.exp (u / 2) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
      congr 1
      ring
    rw [hs]
  have hsq_int : Integrable (fun u : ℝ => ‖Real.exp (u / 2) • f (Real.exp (-u))‖ ^ 2) := by
    let F2 : ℝ → ℝ := fun t => t ^ (-(2 : ℝ)) * ‖f t‖ ^ 2
    have hG : Integrable (fun x : ℝ => Real.exp x • F2 (Real.exp x)) :=
      (integrable_comp_exp F2).mpr (by simpa only [F2] using hF2)
    have hcomp := hG.comp_neg
    refine hcomp.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [Function.comp_apply, neg_neg, F2]
    have hs : Real.exp (-u) * Real.exp (-u) ^ (-(2 : ℝ)) = Real.exp u := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
      congr 1
      ring
    have hnorm : ‖Real.exp (u / 2) • f (Real.exp (-u))‖ ^ 2 =
        Real.exp u * ‖f (Real.exp (-u))‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (u / 2) ^ 2 = Real.exp u := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [mul_pow, hexp]
    rw [hnorm, smul_eq_mul]
    calc Real.exp (-u) * (Real.exp (-u) ^ (-(2 : ℝ)) * ‖f (Real.exp (-u))‖ ^ 2)
        = (Real.exp (-u) * Real.exp (-u) ^ (-(2 : ℝ))) * ‖f (Real.exp (-u))‖ ^ 2 := by ring
      _ = Real.exp u * ‖f (Real.exp (-u))‖ ^ 2 := by rw [hs]
  have hgcont : Continuous (fun u : ℝ => Real.exp (u / 2) • f (Real.exp (-u))) := by
    have h1 : Continuous (fun u : ℝ => Real.exp (u / 2)) := by fun_prop
    have h2 : Continuous (fun u : ℝ => f (Real.exp (-u))) := hfcont.comp (by fun_prop)
    exact h1.smul h2
  exact ⟨hint, (memLp_two_iff_integrable_sq_norm hgcont.aestronglyMeasurable).mpr hsq_int⟩
private theorem integral_norm_sq_exp_half_z9r4 (f : ℝ → ℂ) :
    (∫ u : ℝ, ‖Real.exp (u / 2) • f (Real.exp (-u))‖ ^ 2) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(2 : ℝ)) * ‖f t‖ ^ 2 := by
  rw [← integral_neg_eq_self (fun u : ℝ => ‖Real.exp (u / 2) • f (Real.exp (-u))‖ ^ 2)]
  have hpt : (fun x : ℝ => ‖Real.exp ((-x) / 2) • f (Real.exp (- -x))‖ ^ 2) =
      fun x : ℝ => Real.exp x • (Real.exp x ^ (-(2 : ℝ)) * ‖f (Real.exp x)‖ ^ 2) := by
    funext x
    rw [neg_neg]
    have hnorm : ‖Real.exp ((-x) / 2) • f (Real.exp x)‖ ^ 2 =
        Real.exp (-x) * ‖f (Real.exp x)‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp ((-x) / 2) ^ 2 = Real.exp (-x) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [mul_pow, hexp]
    rw [hnorm, smul_eq_mul]
    have hscal : Real.exp x * Real.exp x ^ (-(2 : ℝ)) = Real.exp (-x) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-x) * ‖f (Real.exp x)‖ ^ 2
        = (Real.exp x * Real.exp x ^ (-(2 : ℝ))) * ‖f (Real.exp x)‖ ^ 2 := by rw [hscal]
      _ = Real.exp x * (Real.exp x ^ (-(2 : ℝ)) * ‖f (Real.exp x)‖ ^ 2) := by ring
  rw [hpt]
  exact integral_comp_exp (fun t : ℝ => t ^ (-(2 : ℝ)) * ‖f t‖ ^ 2)
private theorem mellin_neg_half_plancherel_z9r4 (h : ℝ → ℂ)
    (hint : Integrable (fun u : ℝ => Real.exp (u / 2) • h (Real.exp (-u))))
    (hmem : MemLp (fun u : ℝ => Real.exp (u / 2) • h (Real.exp (-u))) 2) :
    MemLp (fun τ : ℝ => mellin h ((-1 / 2 : ℂ) + τ * Complex.I)) 2 ∧
      (∫ τ : ℝ, ‖mellin h ((-1 / 2 : ℂ) + τ * Complex.I)‖ ^ 2) =
        2 * π * ∫ u : ℝ, ‖Real.exp (u / 2) • h (Real.exp (-u))‖ ^ 2 := by
  let g : ℝ → ℂ := fun u => Real.exp (u / 2) • h (Real.exp (-u))
  have hg_eq : (fun τ : ℝ => mellin h ((-1 / 2 : ℂ) + τ * Complex.I)) =
      fun τ : ℝ => 𝓕 g (τ / (2 * π)) := by
    funext τ
    rw [mellin_eq_fourier]
    have hr : ((-1 / 2 : ℂ) + τ * Complex.I).re = (-1 / 2 : ℝ) := by norm_num
    have hi : ((-1 / 2 : ℂ) + τ * Complex.I).im = τ := by norm_num
    rw [hr, hi]
    apply congrArg (fun f : ℝ → ℂ => 𝓕 f (τ / (2 * π)))
    funext u
    have hexp : -(-1 / 2 : ℝ) * u = u / 2 := by ring
    simp only [g, hexp]
  have hf := Fourier431.fourier_memLp_two (f := g) hint hmem
  have hcont : Continuous (fun τ : ℝ => 𝓕 g (τ / (2 * π))) := by
    have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ hint
    exact hc.comp (by fun_prop)
  have hmem' : MemLp (fun τ : ℝ => 𝓕 g (τ / (2 * π))) 2 := by
    have hi2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    have hscaled := hi2.comp_div (by positivity : (2 * π : ℝ) ≠ 0)
    exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hscaled
  refine ⟨by rw [hg_eq]; exact hmem', ?_⟩
  have hmid : (∫ τ : ℝ, ‖mellin h ((-1 / 2 : ℂ) + τ * Complex.I)‖ ^ 2) =
      ∫ τ : ℝ, ‖𝓕 g (τ / (2 * π))‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards with τ
    rw [congrFun hg_eq τ]
  rw [hmid]
  change (∫ τ : ℝ, ‖𝓕 g (τ / (2 * π))‖ ^ 2) = 2 * π * ∫ u : ℝ, ‖g u‖ ^ 2
  rw [Measure.integral_comp_div (fun t : ℝ => ‖𝓕 g t‖ ^ 2),
    abs_of_pos (by positivity : 0 < 2 * π), smul_eq_mul,
    Fourier431.integral_norm_sq_fourier hint hmem]
private lemma integrableOn_rpow_exp_neg_sq_z9r4 (s : ℝ) (hs : -1 < s) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-t ^ 2)) (Set.Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) (by norm_num) (s := s) hs
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp [one_mul]
private lemma integrableOn_natpow_exp_neg_sq_z9r4 (n : ℕ) (hn : 0 < n) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-t ^ 2)) (Set.Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_exp_neg_sq_z9r4 (n : ℝ) (by
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    linarith)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  dsimp only
  rw [Real.rpow_natCast]
private theorem t2_g_line_L2_z9r4 (δ : ℝ) :
    MemLp (fun τ : ℝ => (-1 / 2 + τ * Complex.I) *
        SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 2)) 2 ∧
    Real.sqrt (∫ τ : ℝ, ‖(-1 / 2 + τ * Complex.I) *
        SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 2)‖ ^ 2) ≤
      Real.sqrt (2 * π) * (Real.sqrt (7 * Real.sqrt π / 16) +
        2 * π * |δ| * Real.sqrt (3 * Real.sqrt π / 8)) := by
  let Efun : ℝ → ℂ := fun t => (Real.exp (-t ^ 2 / 2) : ℂ) * e (δ * t)
  let hu : ℝ → ℂ := fun t => (((2 * t ^ 2 - t ^ 4 : ℝ)) : ℂ) * Efun t
  let hv : ℝ → ℂ := fun t => (((t ^ 3 : ℝ)) : ℂ) * Efun t
  let ghu : ℝ → ℝ := fun t => (2 * t ^ 2 + t ^ 4) * Real.exp (-t ^ 2 / 2)
  let ghv : ℝ → ℝ := fun t => t ^ 3 * Real.exp (-t ^ 2 / 2)
  have hE_norm : ∀ t : ℝ, ‖Efun t‖ = Real.exp (-t ^ 2 / 2) := by
    intro t
    simp only [Efun, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h2 : ‖e (δ * t)‖ = 1 := by simp [e, Complex.norm_exp, Complex.mul_re]
    rw [h2, mul_one]
  have hu_cont : Continuous hu := by
    simp only [hu, Efun, e]
    fun_prop
  have hv_cont : Continuous hv := by
    simp only [hv, Efun, e]
    fun_prop
  have hu_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖hu t‖ ≤ ghu t := by
    intro t ht
    have ht0 : 0 < t := ht
    have ht2 : 0 ≤ t ^ 2 := pow_nonneg ht0.le 2
    have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht0.le 4
    simp only [hu, ghu, norm_mul, hE_norm, Complex.norm_real, Real.norm_eq_abs]
    have habs : |2 * t ^ 2 - t ^ 4| ≤ 2 * t ^ 2 + t ^ 4 := by
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
  have hv_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖hv t‖ ≤ ghv t := by
    intro t ht
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht.le 3
    simp only [hv, ghv, norm_mul, hE_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht3]
    exact le_rfl
  have hg1_hu : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ)) * ghu t) (Set.Ioi (0 : ℝ)) := by
    have hA : IntegrableOn (fun t : ℝ => 2 * (t ^ (1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2)))
        (Set.Ioi (0 : ℝ)) := (integrableOn_rpow_exp_half_z9r4 (1 / 2) (by norm_num)).const_mul 2
    have hB : IntegrableOn (fun t : ℝ => t ^ (5 / 2 : ℝ) * Real.exp (-t ^ 2 / 2))
        (Set.Ioi (0 : ℝ)) := integrableOn_rpow_exp_half_z9r4 (5 / 2) (by norm_num)
    have hAB : IntegrableOn (fun t : ℝ =>
        2 * (t ^ (1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2)) +
          t ^ (5 / 2 : ℝ) * Real.exp (-t ^ 2 / 2)) (Set.Ioi 0) := hA.add hB
    refine IntegrableOn.congr_fun hAB ?_ measurableSet_Ioi
    intro t ht
    symm
    have ht0 : 0 < t := ht
    have h1 : t ^ (-(3 / 2 : ℝ)) * t ^ 2 = t ^ (1 / 2 : ℝ) := by
      rw [show t ^ 2 = t ^ (2 : ℝ) from (Real.rpow_two t).symm, ← Real.rpow_add ht0]
      congr 1
      norm_num
    have h2 : t ^ (-(3 / 2 : ℝ)) * t ^ 4 = t ^ (5 / 2 : ℝ) := by
      have h4 : t ^ 4 = t ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h4, ← Real.rpow_add ht0]
      congr 1
      norm_num
    simp only [ghu]
    calc t ^ (-(3 / 2 : ℝ)) * ((2 * t ^ 2 + t ^ 4) * Real.exp (-t ^ 2 / 2))
        = (2 * (t ^ (-(3 / 2 : ℝ)) * t ^ 2) + t ^ (-(3 / 2 : ℝ)) * t ^ 4) *
            Real.exp (-t ^ 2 / 2) := by ring
      _ = (2 * t ^ (1 / 2 : ℝ) + t ^ (5 / 2 : ℝ)) * Real.exp (-t ^ 2 / 2) := by rw [h1, h2]
      _ = 2 * (t ^ (1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2)) +
            t ^ (5 / 2 : ℝ) * Real.exp (-t ^ 2 / 2) := by ring
  have hg2_hu : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ)) * (ghu t) ^ 2) (Set.Ioi (0 : ℝ)) := by
    have h2 := (integrableOn_natpow_exp_neg_sq_z9r4 2 (by norm_num)).const_mul 4
    have h4 := (integrableOn_natpow_exp_neg_sq_z9r4 4 (by norm_num)).const_mul 4
    have h6 := integrableOn_natpow_exp_neg_sq_z9r4 6 (by norm_num)
    have hsum := (h2.add h4).add h6
    refine IntegrableOn.congr_fun hsum ?_ measurableSet_Ioi
    intro t ht
    simp only [Pi.add_apply]
    have ht0 : 0 < t := ht
    have hneg : t ^ (-(2 : ℝ)) = (t ^ 2)⁻¹ := by
      rw [Real.rpow_neg ht0.le, Real.rpow_two]
    have hexpsq : (Real.exp (-t ^ 2 / 2)) ^ 2 = Real.exp (-t ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    simp only [ghu]
    rw [hneg, mul_pow, hexpsq]
    field_simp [ht0.ne']
    ring
  have hg1_hv : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ)) * ghv t) (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_exp_half_z9r4 (3 / 2) (by norm_num)
    refine IntegrableOn.congr_fun h ?_ measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    have h3 : t ^ (-(3 / 2 : ℝ)) * t ^ 3 = t ^ (3 / 2 : ℝ) := by
      have h3' : t ^ 3 = t ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h3', ← Real.rpow_add ht0]
      congr 1
      norm_num
    simp only [ghv]
    rw [show t ^ (-(3 / 2 : ℝ)) * (t ^ 3 * Real.exp (-t ^ 2 / 2)) =
      (t ^ (-(3 / 2 : ℝ)) * t ^ 3) * Real.exp (-t ^ 2 / 2) by ring, h3]
  have hg2_hv : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ)) * (ghv t) ^ 2) (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_natpow_exp_neg_sq_z9r4 4 (by norm_num)
    refine IntegrableOn.congr_fun h ?_ measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    have hneg : t ^ (-(2 : ℝ)) = (t ^ 2)⁻¹ := by
      rw [Real.rpow_neg ht0.le, Real.rpow_two]
    have hexpsq : (Real.exp (-t ^ 2 / 2)) ^ 2 = Real.exp (-t ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    simp only [ghv]
    rw [hneg, mul_pow, hexpsq]
    field_simp [ht0.ne']
  obtain ⟨hu_int, hu_mem⟩ := profile_exp_half_props_z9r4 hu ghu hu_cont hu_bound hg1_hu hg2_hu
  obtain ⟨hv_int, hv_mem⟩ := profile_exp_half_props_z9r4 hv ghv hv_cont hv_bound hg1_hv hg2_hv
  have hu_norm_sq : ∀ t ∈ Set.Ioi (0 : ℝ), ‖hu t‖ ^ 2 =
      (2 * t ^ 2 - t ^ 4) ^ 2 * Real.exp (-t ^ 2) := by
    intro t ht
    simp only [hu, norm_mul, hE_norm, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, sq_abs]
    have hexpsq : (Real.exp (-t ^ 2 / 2)) ^ 2 = Real.exp (-t ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexpsq]
  have hv_norm_sq : ∀ t ∈ Set.Ioi (0 : ℝ), ‖hv t‖ ^ 2 =
      (t ^ 3) ^ 2 * Real.exp (-t ^ 2) := by
    intro t ht
    simp only [hv, norm_mul, hE_norm, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, sq_abs]
    have hexpsq : (Real.exp (-t ^ 2 / 2)) ^ 2 = Real.exp (-t ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexpsq]
  have hu_sq : (∫ u : ℝ, ‖Real.exp (u / 2) • hu (Real.exp (-u))‖ ^ 2) = 7 * √π / 16 := by
    rw [integral_norm_sq_exp_half_z9r4 hu]
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), t ^ (-(2 : ℝ)) * ‖hu t‖ ^ 2 =
        (4 * t ^ (2 : ℝ) - 4 * t ^ (4 : ℝ) + t ^ (6 : ℝ)) * Real.exp (-t ^ 2) := by
      intro t ht
      have ht0 : 0 < t := ht
      have hneg : t ^ (-(2 : ℝ)) = (t ^ 2)⁻¹ := by
        rw [Real.rpow_neg ht0.le, Real.rpow_two]
      have hr2 : t ^ (2 : ℝ) = t ^ 2 := Real.rpow_two t
      have hr4 : t ^ (4 : ℝ) = t ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hr6 : t ^ (6 : ℝ) = t ^ 6 := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hu_norm_sq t ht, hneg, hr2, hr4, hr6]
      field_simp [ht0.ne']
      ring
    rw [show (∫ t in Set.Ioi (0 : ℝ), t ^ (-(2 : ℝ)) * ‖hu t‖ ^ 2) =
        ∫ t in Set.Ioi (0 : ℝ), (4 * t ^ (2 : ℝ) - 4 * t ^ (4 : ℝ) + t ^ (6 : ℝ)) *
          Real.exp (-t ^ 2) from by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact hpt t ht]
    have hI2 := integrableOn_rpow_exp_neg_sq_z9r4 2 (by norm_num)
    have hI4 := integrableOn_rpow_exp_neg_sq_z9r4 4 (by norm_num)
    have hI6 := integrableOn_rpow_exp_neg_sq_z9r4 6 (by norm_num)
    have hAB : IntegrableOn (fun t : ℝ =>
        (4 : ℝ) * (t ^ (2 : ℝ) * Real.exp (-t ^ 2)) -
          (4 : ℝ) * (t ^ (4 : ℝ) * Real.exp (-t ^ 2))) (Set.Ioi (0 : ℝ)) :=
      (hI2.const_mul 4).sub (hI4.const_mul 4)
    have hEq : (fun t : ℝ => (4 * t ^ (2 : ℝ) - 4 * t ^ (4 : ℝ) + t ^ (6 : ℝ)) *
          Real.exp (-t ^ 2)) =
        fun t : ℝ => (4 : ℝ) * (t ^ (2 : ℝ) * Real.exp (-t ^ 2)) -
          (4 : ℝ) * (t ^ (4 : ℝ) * Real.exp (-t ^ 2)) +
          t ^ (6 : ℝ) * Real.exp (-t ^ 2) := by
      funext t
      ring
    rw [hEq]
    have step1 : (∫ t in Set.Ioi (0 : ℝ), ((4 : ℝ) * (t ^ (2 : ℝ) * Real.exp (-t ^ 2)) -
        (4 : ℝ) * (t ^ (4 : ℝ) * Real.exp (-t ^ 2))) + t ^ (6 : ℝ) * Real.exp (-t ^ 2)) =
        (∫ t in Set.Ioi (0 : ℝ), (4 : ℝ) * (t ^ (2 : ℝ) * Real.exp (-t ^ 2)) -
          (4 : ℝ) * (t ^ (4 : ℝ) * Real.exp (-t ^ 2))) +
          ∫ t in Set.Ioi (0 : ℝ), t ^ (6 : ℝ) * Real.exp (-t ^ 2) :=
      integral_add hAB hI6
    have hAB' : IntegrableOn (fun t : ℝ => (4 : ℝ) * (t ^ (2 : ℝ) * Real.exp (-t ^ 2)))
        (Set.Ioi (0 : ℝ)) := hI2.const_mul 4
    have hB' : IntegrableOn (fun t : ℝ => (4 : ℝ) * (t ^ (4 : ℝ) * Real.exp (-t ^ 2)))
        (Set.Ioi (0 : ℝ)) := hI4.const_mul 4
    have step2 : (∫ t in Set.Ioi (0 : ℝ), (4 : ℝ) * (t ^ (2 : ℝ) * Real.exp (-t ^ 2)) -
          (4 : ℝ) * (t ^ (4 : ℝ) * Real.exp (-t ^ 2))) =
        (∫ t in Set.Ioi (0 : ℝ), (4 : ℝ) * (t ^ (2 : ℝ) * Real.exp (-t ^ 2))) -
          ∫ t in Set.Ioi (0 : ℝ), (4 : ℝ) * (t ^ (4 : ℝ) * Real.exp (-t ^ 2)) :=
      integral_sub hAB' hB'
    have step3 : (∫ t in Set.Ioi (0 : ℝ), (4 : ℝ) * (t ^ (2 : ℝ) * Real.exp (-t ^ 2))) =
        (4 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (2 : ℝ) * Real.exp (-t ^ 2) :=
      integral_const_mul 4 _
    have step4 : (∫ t in Set.Ioi (0 : ℝ), (4 : ℝ) * (t ^ (4 : ℝ) * Real.exp (-t ^ 2))) =
        (4 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (4 : ℝ) * Real.exp (-t ^ 2) :=
      integral_const_mul 4 _
    rw [step1, step2, step3, step4, gaussian_moment_two_z9r4, gaussian_moment_four_z9r4,
      gaussian_moment_six_z9r4]
    ring
  have hv_sq : (∫ u : ℝ, ‖Real.exp (u / 2) • hv (Real.exp (-u))‖ ^ 2) = 3 * √π / 8 := by
    rw [integral_norm_sq_exp_half_z9r4 hv]
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), t ^ (-(2 : ℝ)) * ‖hv t‖ ^ 2 =
        t ^ (4 : ℝ) * Real.exp (-t ^ 2) := by
      intro t ht
      have ht0 : 0 < t := ht
      have hneg : t ^ (-(2 : ℝ)) = (t ^ 2)⁻¹ := by
        rw [Real.rpow_neg ht0.le, Real.rpow_two]
      have hr4 : t ^ (4 : ℝ) = t ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hv_norm_sq t ht, hneg, hr4]
      field_simp [ht0.ne']
    rw [show (∫ t in Set.Ioi (0 : ℝ), t ^ (-(2 : ℝ)) * ‖hv t‖ ^ 2) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ (4 : ℝ) * Real.exp (-t ^ 2) from by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact hpt t ht, gaussian_moment_four_z9r4]
  obtain ⟨hu_memLin, hu_int_eq⟩ := mellin_neg_half_plancherel_z9r4 hu hu_int hu_mem
  obtain ⟨hv_memLin, hv_int_eq⟩ := mellin_neg_half_plancherel_z9r4 hv hv_int hv_mem
  have hu_L2 : (∫ τ : ℝ, ‖mellin hu ((-1 / 2 : ℂ) + τ * Complex.I)‖ ^ 2) =
      2 * π * (7 * Real.sqrt π / 16) := by
    rw [hu_int_eq, hu_sq]
  have hv_L2 : (∫ τ : ℝ, ‖mellin hv ((-1 / 2 : ℂ) + τ * Complex.I)‖ ^ 2) =
      2 * π * (3 * Real.sqrt π / 8) := by
    rw [hv_int_eq, hv_sq]
  have hu_mellin : ∀ τ : ℝ, mellin hu ((-1 / 2 : ℂ) + τ * Complex.I) =
      2 * SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 2) -
        SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 4) := by
    intro τ
    set z : ℂ := (-1 / 2 : ℂ) + τ * Complex.I with hzdef
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (z - 1) • (hu t) =
          2 * ((t : ℂ) ^ ((z + 2) - 1) • Efun t) -
            ((t : ℂ) ^ ((z + 4) - 1) • Efun t) := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
      have h1 : (t : ℂ) ^ (z - 1) * (t : ℂ) ^ (2 : ℂ) = (t : ℂ) ^ ((z + 2) - 1) := by
        rw [← Complex.cpow_add _ _ ht0]
        congr 1
        ring
      have h2 : (t : ℂ) ^ (z - 1) * (t : ℂ) ^ (4 : ℂ) = (t : ℂ) ^ ((z + 4) - 1) := by
        rw [← Complex.cpow_add _ _ ht0]
        congr 1
        ring
      have hc2 : (((t ^ 2 : ℝ)) : ℂ) = (t : ℂ) ^ (2 : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        push_cast
        ring
      have hc4 : (((t ^ 4 : ℝ)) : ℂ) = (t : ℂ) ^ (4 : ℂ) := by
        rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        push_cast
        ring
      have hcast : (((2 * t ^ 2 - t ^ 4 : ℝ)) : ℂ) =
          2 * (t : ℂ) ^ (2 : ℂ) - (t : ℂ) ^ (4 : ℂ) := by
        rw [← hc2, ← hc4]
        push_cast
        ring
      simp only [hu, Efun, smul_eq_mul]
      rw [hcast]
      calc (t : ℂ) ^ (z - 1) * ((2 * (t : ℂ) ^ (2 : ℂ) - (t : ℂ) ^ (4 : ℂ)) *
            ((Real.exp (-t ^ 2 / 2) : ℂ) * e (δ * t)))
          = 2 * ((t : ℂ) ^ (z - 1) * (t : ℂ) ^ (2 : ℂ) *
              ((Real.exp (-t ^ 2 / 2) : ℂ) * e (δ * t))) -
            (t : ℂ) ^ (z - 1) * (t : ℂ) ^ (4 : ℂ) *
              ((Real.exp (-t ^ 2 / 2) : ℂ) * e (δ * t)) := by ring
        _ = 2 * ((t : ℂ) ^ ((z + 2) - 1) *
              ((Real.exp (-t ^ 2 / 2) : ℂ) * e (δ * t))) -
            (t : ℂ) ^ ((z + 4) - 1) *
              ((Real.exp (-t ^ 2 / 2) : ℂ) * e (δ * t)) := by rw [h1, h2]
    calc mellin hu z
        = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) • hu t := rfl
      _ = ∫ t in Set.Ioi (0 : ℝ), (2 * ((t : ℂ) ^ ((z + 2) - 1) • Efun t) -
            ((t : ℂ) ^ ((z + 4) - 1) • Efun t)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          exact hpt t ht
      _ = 2 * (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((z + 2) - 1) • Efun t) -
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((z + 4) - 1) • Efun t := by
          have hz2 : 0 < (z + 2).re := by
            have hh : (z + 2).re = z.re + 2 := by simp
            rw [hh, hzdef]; norm_num
          have hz4 : 0 < (z + 4).re := by
            have hh : (z + 4).re = z.re + 4 := by simp
            rw [hh, hzdef]; norm_num
          have i2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((z + 2) - 1) • Efun t)
              (Set.Ioi (0 : ℝ)) := Gaussian269.mellin_integrable δ (z + 2) hz2
          have i4 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((z + 4) - 1) • Efun t)
              (Set.Ioi (0 : ℝ)) := Gaussian269.mellin_integrable δ (z + 4) hz4
          have hsub : (∫ t in Set.Ioi (0 : ℝ), (2 * ((t : ℂ) ^ ((z + 2) - 1) • Efun t) -
              ((t : ℂ) ^ ((z + 4) - 1) • Efun t))) =
              (∫ t in Set.Ioi (0 : ℝ), 2 * ((t : ℂ) ^ ((z + 2) - 1) • Efun t)) -
                ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((z + 4) - 1) • Efun t :=
            integral_sub (i2.const_mul 2) i4
          have hcm : (∫ t in Set.Ioi (0 : ℝ), 2 * ((t : ℂ) ^ ((z + 2) - 1) • Efun t)) =
              2 * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((z + 2) - 1) • Efun t :=
            integral_const_mul 2 _
          exact hsub.trans (by rw [hcm])
      _ = 2 * SplitGaussian123.gaussianMellin δ (z + 2) -
            SplitGaussian123.gaussianMellin δ (z + 4) := rfl
  have hv_mellin : ∀ τ : ℝ, mellin hv ((-1 / 2 : ℂ) + τ * Complex.I) =
      SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 3) := by
    intro τ
    set z : ℂ := (-1 / 2 : ℂ) + τ * Complex.I with hzdef
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (z - 1) • (hv t) = (t : ℂ) ^ ((z + 3) - 1) • Efun t := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
      have h1 : (t : ℂ) ^ (z - 1) * (t : ℂ) ^ (3 : ℂ) = (t : ℂ) ^ ((z + 3) - 1) := by
        rw [← Complex.cpow_add _ _ ht0]
        congr 1
        ring
      have hc3 : (((t ^ 3 : ℝ)) : ℂ) = (t : ℂ) ^ (3 : ℂ) := by
        rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        push_cast
        ring
      simp only [hv, Efun, smul_eq_mul]
      rw [hc3]
      calc (t : ℂ) ^ (z - 1) * ((t : ℂ) ^ (3 : ℂ) * ((Real.exp (-t ^ 2 / 2) : ℂ) * e (δ * t)))
          = ((t : ℂ) ^ (z - 1) * (t : ℂ) ^ (3 : ℂ)) *
              ((Real.exp (-t ^ 2 / 2) : ℂ) * e (δ * t)) := by ring
        _ = (t : ℂ) ^ ((z + 3) - 1) * ((Real.exp (-t ^ 2 / 2) : ℂ) * e (δ * t)) := by rw [h1]
    calc mellin hv z = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) • hv t := rfl
      _ = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((z + 3) - 1) • Efun t := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          exact hpt t ht
      _ = SplitGaussian123.gaussianMellin δ (z + 3) := rfl
  have hrel : ∀ τ : ℝ, ((-1 / 2 : ℂ) + τ * Complex.I) *
      SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 2) =
      -(mellin hu ((-1 / 2 : ℂ) + τ * Complex.I)) -
        (2 * π * Complex.I * (δ : ℂ)) * mellin hv ((-1 / 2 : ℂ) + τ * Complex.I) := by
    intro τ
    set z : ℂ := (-1 / 2 : ℂ) + τ * Complex.I with hzdef
    have hz2 : 0 < (z + 2).re := by
      have hh : (z + 2).re = z.re + 2 := by simp
      rw [hh, hzdef]; norm_num
    have hrec := gaussian_mellin_recurrence_split_z9r4 δ (z + 2) hz2
    rw [show (z + 2) + 2 = z + 4 by ring, show (z + 2) + 1 = z + 3 by ring] at hrec
    rw [hzdef] at hrec ⊢
    rw [hu_mellin τ, hv_mellin τ]
    linear_combination hrec
  let c : ℂ := 2 * π * Complex.I * (δ : ℂ)
  let Mu : ℝ → ℂ := fun τ => mellin hu ((-1 / 2 : ℂ) + τ * Complex.I)
  let Mv : ℝ → ℂ := fun τ => mellin hv ((-1 / 2 : ℂ) + τ * Complex.I)
  let Gline : ℝ → ℂ := fun τ => (-1 / 2 + τ * Complex.I) *
      SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 2)
  have hG_eq : Gline = fun τ => - Mu τ - c * Mv τ := by
    funext τ
    simp only [Gline, Mu, Mv, c]
    exact hrel τ
  have hmem_Mu : MemLp Mu 2 := hu_memLin
  have hmem_Mv : MemLp Mv 2 := hv_memLin
  have hmem_G : MemLp Gline 2 := by
    have hsub : MemLp (fun τ => - Mu τ - c * Mv τ) 2 :=
      (hmem_Mu.neg).sub (hmem_Mv.const_smul c)
    simpa only [hG_eq] using hsub
  have hnorm (v : ℝ → ℂ) (hv : MemLp v 2) :
      lpNorm v 2 volume = sqrt (∫ τ : ℝ, ‖v τ‖ ^ 2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hv.aestronglyMeasurable]
    norm_num [sqrt_eq_rpow]
  have hG_eq' : Gline = (fun τ => - Mu τ) - (c • Mv) := by
    funext τ
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    exact congrFun hG_eq τ
  have htri := lpNorm_sub_le (f := fun τ => - Mu τ) (g := c • Mv) hmem_Mu.neg
    (by norm_num : (1 : ENNReal) ≤ 2)
  rw [← hG_eq'] at htri
  rw [hnorm Gline hmem_G, lpNorm_const_smul, hnorm (fun τ => - Mu τ) hmem_Mu.neg,
    hnorm Mv hmem_Mv] at htri
  have hnorm_neg_int : (∫ τ : ℝ, ‖- Mu τ‖ ^ 2) = ∫ τ : ℝ, ‖Mu τ‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards with τ
    simp
  have hMu_int : (∫ τ : ℝ, ‖Mu τ‖ ^ 2) = 2 * π * (7 * Real.sqrt π / 16) := by
    simpa only [Mu] using hu_L2
  have hMv_int : (∫ τ : ℝ, ‖Mv τ‖ ^ 2) = 2 * π * (3 * Real.sqrt π / 8) := by
    simpa only [Mv] using hv_L2
  rw [hnorm_neg_int, hMu_int, hMv_int] at htri
  have hc : (‖c‖₊ : ℝ) = 2 * π * |δ| := by
    simp [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hs : sqrt (∫ τ : ℝ, ‖Gline τ‖ ^ 2) ≤
      sqrt (2 * π) * (sqrt (7 * Real.sqrt π / 16) + 2 * π * |δ| * sqrt (3 * Real.sqrt π / 8)) := by
    have hA : 0 ≤ 2 * π := by positivity
    have h1 : sqrt (2 * π * (7 * Real.sqrt π / 16)) =
        sqrt (2 * π) * sqrt (7 * Real.sqrt π / 16) := by
      rw [Real.sqrt_mul hA]
    have h2 : sqrt (2 * π * (3 * Real.sqrt π / 8)) =
        sqrt (2 * π) * sqrt (3 * Real.sqrt π / 8) := by
      rw [Real.sqrt_mul hA]
    rw [h1, h2, hc] at htri
    calc sqrt (∫ τ : ℝ, ‖Gline τ‖ ^ 2)
        ≤ sqrt (2 * π) * sqrt (7 * Real.sqrt π / 16) +
            (2 * π * |δ|) * (sqrt (2 * π) * sqrt (3 * Real.sqrt π / 8)) := htri
      _ = sqrt (2 * π) * (sqrt (7 * Real.sqrt π / 16) +
            2 * π * |δ| * sqrt (3 * Real.sqrt π / 8)) := by ring
  refine ⟨by simpa only [Gline] using hmem_G, by simpa only [Gline] using hs⟩
private lemma t2_g_mellin_tendsto_two_z9r4 (δ : ℝ) :
    Tendsto (fun z : ℂ => SplitGaussian123.gaussianMellin δ (z + 2)) (𝓝[≠] (0 : ℂ))
      (𝓝 (SplitGaussian123.gaussianMellin δ 2)) := by
  have hd : DifferentiableAt ℂ (SplitGaussian123.gaussianMellin δ) 2 := by
    rw [gaussianMellin_split_eq_decomp_z9r4]
    exact Continuation457.gaussian_mellin_differentiable δ 2 (by norm_num)
  have hz : Tendsto (fun z : ℂ => z + 2) (𝓝[≠] (0 : ℂ)) (𝓝 2) := by
    have htid : Tendsto (fun z : ℂ => z) (𝓝 (0 : ℂ)) (𝓝 0) := tendsto_id
    simpa using (htid.mono_left nhdsWithin_le_nhds).add_const 2
  exact hd.continuousAt.tendsto.comp hz
private theorem x_cpow_tendsto_one_z9r4 (x : ℝ) (hx : 1 ≤ x) :
    Tendsto (fun z : ℂ => (x : ℂ) ^ z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < x).ne'
  simpa using (continuousAt_const_cpow hx0 (b := (0 : ℂ))).tendsto.mono_left
    nhdsWithin_le_nhds
open Classical in
private theorem t2_circle_residue_z9r4 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (x : ℝ) (hx : 1 ≤ x)
    (δ r : ℝ) (hr : 0 < r) (hr2 : r < 1 / 4)
    (hgood : ∀ z ∈ Metric.closedBall (0 : ℂ) r \ {0}, χ.LFunction z ≠ 0 ∧ -1 < z.re) :
    (2 * π * Complex.I)⁻¹ * circleIntegral (fun z : ℂ =>
        deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z *
          (SplitGaussian123.gaussianMellin δ (z + 2) * (x : ℂ) ^ z)) 0 r =
      if q ≠ 1 ∧ χ.Even then SplitGaussian123.gaussianMellin δ 2 else 0 := by
  classical
  have hlog := differentiableOn_logDeriv_z9r4 χ hχ r hr hr2 hgood
  have hF : DifferentiableOn ℂ (fun z : ℂ => deriv (DirichletCharacter.LFunction χ) z /
      DirichletCharacter.LFunction χ z *
        (SplitGaussian123.gaussianMellin δ (z + 2) * (x : ℂ) ^ z))
      (Metric.closedBall 0 r \ {0}) := by
    intro z hz
    have hzre : -1 < z.re := (hgood z hz).2
    have hGdiff : DifferentiableAt ℂ (SplitGaussian123.gaussianMellin δ) (z + 2) := by
      rw [gaussianMellin_split_eq_decomp_z9r4]
      exact Continuation457.gaussian_mellin_differentiable δ (z + 2) (by
        have hh : (z + 2).re = z.re + 2 := by simp
        linarith)
    have hG : DifferentiableWithinAt ℂ (fun w : ℂ => SplitGaussian123.gaussianMellin δ (w + 2))
        (Metric.closedBall 0 r \ {0}) z :=
      (hGdiff.comp z (differentiableAt_id.add_const 2)).differentiableWithinAt
    have hx0c : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < x).ne'
    have hX : DifferentiableWithinAt ℂ (fun w : ℂ => (x : ℂ) ^ w)
        (Metric.closedBall 0 r \ {0}) z :=
      (differentiableAt_id.const_cpow (Or.inl hx0c)).differentiableWithinAt
    exact (hlog z hz).mul (hG.mul hX)
  have hGlim := t2_g_mellin_tendsto_two_z9r4 δ
  have hXlim := x_cpow_tendsto_one_z9r4 x hx
  have hlim : Tendsto (fun z : ℂ => z * (deriv (DirichletCharacter.LFunction χ) z /
      DirichletCharacter.LFunction χ z *
        (SplitGaussian123.gaussianMellin δ (z + 2) * (x : ℂ) ^ z))) (𝓝[≠] 0)
      (𝓝 (if q ≠ 1 ∧ χ.Even then SplitGaussian123.gaussianMellin δ 2 else 0)) := by
    have hzid : Tendsto (fun z : ℂ => z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℂ => z) (𝓝 (0 : ℂ)) (𝓝 0) := tendsto_id
      exact h1.mono_left nhdsWithin_le_nhds
    by_cases hq : q = 1
    · subst q
      have hχ1 : χ = 1 := Subsingleton.elim _ 1
      subst χ
      have hz : AnalyticAt ℂ riemannZeta 0 := analyticOn_riemannZeta 0 (by simp)
      have hz0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
      have hcont : ContinuousAt (fun z : ℂ => deriv riemannZeta z / riemannZeta z) 0 :=
        (hz.deriv.div hz hz0).continuousAt
      have hprod := (hzid.mul (hcont.mono_left nhdsWithin_le_nhds)).mul (hGlim.mul hXlim)
      have hzero : (0 : ℂ) * (SplitGaussian123.gaussianMellin δ 2 * 1) = 0 := by ring
      have hne : ¬ (1 ≠ 1 ∧ (1 : DirichletCharacter ℂ 1).Even) := by simp
      rw [if_neg hne]
      simp only [mul_zero, zero_mul, hzero] at hprod ⊢
      refine hprod.congr' (Filter.Eventually.of_forall fun z => ?_)
      simp only [Pi.mul_apply, DirichletCharacter.LFunction_modOne_eq]
      ring
    · have hL := LogResidue669.logDeriv_regular_limit χ hχ hq
      have hzL : Tendsto (fun z : ℂ => z * (logDeriv (DirichletCharacter.LFunction χ) z -
          (if χ.Even then 1 / z else 0))) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hzid.mul hL
      have hzlog : Tendsto (fun z : ℂ => z * logDeriv (DirichletCharacter.LFunction χ) z)
          (𝓝[≠] 0) (𝓝 (if χ.Even then (1 : ℂ) else 0)) := by
        have hsum := hzL.add (tendsto_const_nhds :
          Tendsto (fun _ : ℂ => (if χ.Even then (1 : ℂ) else 0)) (𝓝[≠] 0)
            (𝓝 (if χ.Even then (1 : ℂ) else 0)))
        have hzero : (0 : ℂ) + (if χ.Even then (1 : ℂ) else 0) =
            if χ.Even then (1 : ℂ) else 0 := by ring
        rw [hzero] at hsum
        refine hsum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        change z ≠ 0 at hz
        split_ifs <;> field_simp <;> ring
      have hprod := (hzlog.mul (hGlim.mul hXlim))
      have hval : (if χ.Even then (1 : ℂ) else 0) *
          (SplitGaussian123.gaussianMellin δ 2 * 1) =
          if q ≠ 1 ∧ χ.Even then SplitGaussian123.gaussianMellin δ 2 else 0 := by
        simp only [hq, ne_eq, not_false_eq_true, true_and, mul_one]
        split_ifs <;> ring
      rw [hval] at hprod
      refine hprod.congr' (Filter.Eventually.of_forall fun z => ?_)
      simp only [Pi.mul_apply, logDeriv_apply]
      ring
  have hres := CircleResidue669.circle_residue_of_regular_limit
    (fun z : ℂ => deriv (DirichletCharacter.LFunction χ) z /
      DirichletCharacter.LFunction χ z *
        (SplitGaussian123.gaussianMellin δ (z + 2) * (x : ℂ) ^ z))
    0 (if q ≠ 1 ∧ χ.Even then SplitGaussian123.gaussianMellin δ 2 else 0) r hr hF
    (by simpa only [zero_div, sub_zero] using hlim)
  exact hres
private theorem t2_vertical_bound_z9r4 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℝ) :
    (2 * π)⁻¹ * ∫ τ : ℝ, ‖deriv (DirichletCharacter.LFunction χ) (-1 / 2 + τ * Complex.I) /
        DirichletCharacter.LFunction χ (-1 / 2 + τ * Complex.I) *
        SplitGaussian123.gaussianMellin δ ((-1 / 2 + τ * Complex.I) + 2)‖ ≤
      (Real.log q + 6.01) * (Real.sqrt (7 * Real.sqrt π / 16) +
        2 * π * |δ| * Real.sqrt (3 * Real.sqrt π / 8)) := by
  let f : ℝ → ℂ := fun τ => (deriv (DirichletCharacter.LFunction χ) (-1 / 2 + τ * Complex.I) /
      DirichletCharacter.LFunction χ (-1 / 2 + τ * Complex.I)) / (-1 / 2 + τ * Complex.I)
  let g : ℝ → ℂ := fun τ => (-1 / 2 + τ * Complex.I) *
      SplitGaussian123.gaussianMellin δ ((-1 / 2 + τ * Complex.I) + 2)
  obtain ⟨hL, hB⟩ := LeanLab.HelfgottMajor.Lemma41Frontier1122.log_energy_wired (q := q) (χ := χ) hχ
  have hG := t2_g_line_L2_z9r4 δ
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := volume) (f := f) (g := g)
    (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (by simpa [f, ENNReal.ofReal_ofNat] using hL)
    (by simpa [g, ENNReal.ofReal_ofNat] using hG.1)
  simp only [rpow_two, ← sqrt_eq_rpow] at hcs
  have heq : (∫ τ : ℝ, ‖deriv (DirichletCharacter.LFunction χ) (-1 / 2 + τ * Complex.I) /
        DirichletCharacter.LFunction χ (-1 / 2 + τ * Complex.I) *
        SplitGaussian123.gaussianMellin δ ((-1 / 2 + τ * Complex.I) + 2)‖) =
      ∫ τ : ℝ, ‖f τ‖ * ‖g τ‖ := by
    apply integral_congr_ae
    filter_upwards with τ
    rw [← norm_mul]
    congr 1
    have hz0 : ((-1 / 2 : ℂ) + τ * Complex.I) ≠ 0 := by
      intro h0
      have h1 := congrArg Complex.re h0
      have h2 : ((-1 / 2 : ℂ) + τ * Complex.I).re = -1 / 2 := by simp
      rw [h2, Complex.zero_re] at h1
      exact absurd h1 (by norm_num)
    simp only [f, g]
    rw [← mul_assoc, div_mul_cancel₀ _ hz0]
  rw [heq]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlog := Real.log_nonneg hq1
  have hmul := mul_le_mul hB hG.2 (sqrt_nonneg _)
    (by positivity : 0 ≤ sqrt (2 * π) * (log (q : ℝ) + 6.01))
  have hp : 0 < 2 * π := by positivity
  have hs : sqrt (2 * π) * sqrt (2 * π) = 2 * π := by
    rw [← sq, sq_sqrt hp.le]
  calc (2 * π)⁻¹ * ∫ τ : ℝ, ‖f τ‖ * ‖g τ‖
      ≤ (2 * π)⁻¹ * ((sqrt (2 * π) * (log q + 6.01)) *
          (sqrt (2 * π) * (Real.sqrt (7 * Real.sqrt π / 16) +
            2 * π * |δ| * Real.sqrt (3 * Real.sqrt π / 8)))) :=
        mul_le_mul_of_nonneg_left (hcs.trans hmul) (inv_nonneg.mpr hp.le)
    _ = _ := by
        rw [mul_mul_mul_comm, hs]
        field_simp
open Classical in
private theorem t2_contour_identity_z9r4 (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ) :
    Schi etaT2 χ δ x - (if q = 1 then fhat etaT2 (-δ) * x else 0) +
      lowZerosT2 χ δ x T + highZerosT2 χ δ x T +
      (if q ≠ 1 ∧ χ.Even then SplitGaussian123.gaussianMellin δ 2 else 0) =
    -((2 * π : ℂ)⁻¹ * ∫ τ : ℝ, deriv (DirichletCharacter.LFunction χ) (-1 / 2 + τ * Complex.I) /
        DirichletCharacter.LFunction χ (-1 / 2 + τ * Complex.I) *
        (SplitGaussian123.gaussianMellin δ ((-1 / 2 + τ * Complex.I) + 2) *
          (x : ℂ) ^ ((-1 / 2 : ℂ) + τ * Complex.I))) := by
  classical
  have hx0 : 0 < x := by linarith
  obtain ⟨r, hr, hr2, hgood, hdiff⟩ := exists_radius_all_z9r4 q χ hχ
  let H : ℝ → ℂ := fun lam => Schi etaHeart χ (δ * Real.exp lam) (x * Real.exp lam) -
      (if q = 1 then fhat etaHeart (-(δ * Real.exp lam)) * ((x * Real.exp lam : ℝ) : ℂ) else 0) +
      SplitGaussian123.lowZeros χ (δ * Real.exp lam) (x * Real.exp lam) T +
      SplitGaussian123.highZeros χ (δ * Real.exp lam) (x * Real.exp lam) T +
      (2 * π * Complex.I)⁻¹ * circleIntegral
        (MainLemma41Split123.contourIntegrand χ (δ * Real.exp lam) (x * Real.exp lam)) 0 r
  let K : ℝ → ℂ := fun lam => -((2 * π : ℂ)⁻¹) * ∫ τ : ℝ,
      MainLemma41Split123.contourIntegrand χ (δ * Real.exp lam) (x * Real.exp lam)
        ((-1 / 2 : ℂ) + τ * Complex.I)
  have hD1 : HasDerivAt H
      (Schi etaT2 χ δ x - (if q = 1 then fhat etaT2 (-δ) * (x : ℂ) else 0) +
        lowZerosT2 χ δ x T + highZerosT2 χ δ x T +
        (2 * π * Complex.I)⁻¹ * circleIntegral (fun z : ℂ =>
          deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z *
            (SplitGaussian123.gaussianMellin δ (z + 2) * (x : ℂ) ^ z)) 0 r) 0 := by
    have hS := hasDerivAt_Schi_curve_z9r4 x hx q χ δ
    have hM := hasDerivAt_main_curve_z9r4 x hx0 q δ
    have hL := hasDerivAt_lowZeros_curve_z9r4 x hx q χ δ T
    have hHz := hasDerivAt_highZeros_curve_z9r4 x hx q χ hχ δ T
    have hC := hasDerivAt_circle_curve_z9r4 q χ hχ x hx δ r hr hr2 hgood hdiff
    have hCm := hC.const_mul ((2 * π * Complex.I)⁻¹)
    have hcomb := (((hS.sub hM).add hL).add hHz).add hCm
    convert hcomb using 1
  have hD2 : HasDerivAt K
      (-((2 * π : ℂ)⁻¹) * ∫ τ : ℝ,
        deriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + τ * Complex.I) /
          DirichletCharacter.LFunction χ ((-1 / 2 : ℂ) + τ * Complex.I) *
          (SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 2) *
            (x : ℂ) ^ ((-1 / 2 : ℂ) + τ * Complex.I))) 0 := by
    have hI := hasDerivAt_lineIntegral_curve_z9r4 q χ hχ x hx δ
    have hIc := hI.const_mul (-((2 * π : ℂ)⁻¹))
    simpa only [K] using hIc
  have hHeq : H =ᶠ[𝓝[Set.Ici (0 : ℝ)] 0] K := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hxlam : 1 ≤ x * Real.exp lam := by
      have hlam0 : (0 : ℝ) ≤ lam := hlam
      have he : 1 ≤ Real.exp lam := by
        have := Real.add_one_le_exp lam
        linarith
      nlinarith [Real.exp_pos lam]
    have hFlam := hdiff (x * Real.exp lam) (by positivity) (δ * Real.exp lam)
    have hid := contour_shift_fixed_radius_z9r4 (x * Real.exp lam) hxlam q χ hχ
      (δ * Real.exp lam) T r hr (by linarith) hFlam
    simpa only [H, K, neg_mul] using hid
  have hK' : HasDerivWithinAt K
      (Schi etaT2 χ δ x - (if q = 1 then fhat etaT2 (-δ) * (x : ℂ) else 0) +
        lowZerosT2 χ δ x T + highZerosT2 χ δ x T +
        (2 * π * Complex.I)⁻¹ * circleIntegral (fun z : ℂ =>
          deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z *
            (SplitGaussian123.gaussianMellin δ (z + 2) * (x : ℂ) ^ z)) 0 r)
      (Set.Ici 0) 0 :=
    hD1.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hHeq.symm (by simp)
  have hderiv_eq := (hK'.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
    (hD2.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
  rw [t2_circle_residue_z9r4 q χ hχ x hx δ r hr hr2 hgood] at hderiv_eq
  simpa only [neg_mul] using hderiv_eq

/-- LEAF: P0014 Lemma 4.1, page 31, displays 4.1 to 4.3, for η(t) = t^2 e^(-t^2/2) as applied on
page 46. Since η(0) = 0 the residue R is O*(c0) with c0 of display 4.3 at the norms of display
4.50, and the contour error is (log q + 6.01)(|η'|₂ + 2π abs δ |η|₂) x^(-1/2) with
|η'|₂² = 7√π/16 and |η|₂² = 3√π/8. Class HARD. QUESTION: for an even primitive χ with q above 1,
L'/L has a pole at s = 0 and G_δ(0) = F_δ(2) need not vanish, so the residue there is G_δ(0),
of norm at most 1; check that c0 covers it, as the lab found a missing term for the Gaussian. -/
theorem lemma_4_1_t2 (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ) :
    ∃ R : ℂ, ‖R‖ ≤ Lemma41Terms.c0 1.48469 1.72169 1.07791 1.54568 |δ| ∧
      ‖Schi etaT2 χ δ x - (if q = 1 then fhat etaT2 (-δ) * x else 0) +
        lowZerosT2 χ δ x T + highZerosT2 χ δ x T + R‖ ≤
        (log q + 6.01) * (√(7 * √π / 16) + 2 * π * |δ| * √(3 * √π / 8)) / √x := by
  classical
  have hx0 : 0 < x := by linarith
  set R0 : ℂ := if q ≠ 1 ∧ χ.Even then SplitGaussian123.gaussianMellin δ 2 else 0 with hR0
  refine ⟨R0, ?_, ?_⟩
  · have hG2 : ‖SplitGaussian123.gaussianMellin δ 2‖ ≤ 1 := by
      have h := Gaussian269.mellin_norm_le δ 2
      rw [gaussianMellin_split_eq_decomp_z9r4]
      refine h.trans_eq ?_
      have hgm1 : (∫ t in Set.Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * t ^ 2))) = 1 := by
        have h := Gaussian269.gaussian_moment 2 (1 / 2) (by norm_num) (by norm_num)
        have hR : (1 / 2 : ℝ) * (1 / (1 / 2 : ℝ)) ^ ((2 : ℝ) / 2) * Gamma ((2 : ℝ) / 2) = 1 := by
          rw [show (2 : ℝ) / 2 = 1 by norm_num, Gamma_one]
          norm_num
        rwa [hR] at h
      refine (setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)).trans hgm1
      have h2re : (2 : ℂ).re - 1 = (2 : ℝ) - 1 := by norm_num
      rw [h2re]
      congr 2
      ring
    rw [hR0]
    split_ifs
    · refine hG2.trans ?_
      unfold Lemma41Terms.c0
      have hp := Real.pi_pos
      nlinarith [abs_nonneg δ]
    · simp only [norm_zero]
      unfold Lemma41Terms.c0
      have hp := Real.pi_pos
      nlinarith [abs_nonneg δ]
  · have hid := t2_contour_identity_z9r4 x hx q χ hχ δ T
    rw [hR0]
    rw [hid]
    have hn2 : ‖((2 * π : ℂ)⁻¹)‖ = (2 * π)⁻¹ := by
      rw [norm_inv]
      congr 1
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [norm_neg, norm_mul, hn2]
    have hFnorm : ∀ τ : ℝ, ‖deriv (DirichletCharacter.LFunction χ)
          ((-1 / 2 : ℂ) + τ * Complex.I) /
        DirichletCharacter.LFunction χ ((-1 / 2 : ℂ) + τ * Complex.I) *
        (SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 2) *
          (x : ℂ) ^ ((-1 / 2 : ℂ) + τ * Complex.I))‖ =
        ‖deriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + τ * Complex.I) /
          DirichletCharacter.LFunction χ ((-1 / 2 : ℂ) + τ * Complex.I) *
          SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 2)‖ *
          (√x)⁻¹ := by
      intro τ
      have hxz : ‖(x : ℂ) ^ ((-1 / 2 : ℂ) + τ * Complex.I)‖ = (√x)⁻¹ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        have hr : ((-1 / 2 : ℂ) + τ * Complex.I).re = -1 / 2 := by norm_num
        rw [hr, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hx0.le,
          Real.sqrt_eq_rpow]
      simp only [norm_mul, hxz]
      ring
    have hIntLe := norm_integral_le_integral_norm (μ := volume)
      (fun τ : ℝ => deriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + τ * Complex.I) /
        DirichletCharacter.LFunction χ ((-1 / 2 : ℂ) + τ * Complex.I) *
        (SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 2) *
          (x : ℂ) ^ ((-1 / 2 : ℂ) + τ * Complex.I)))
    simp_rw [hFnorm] at hIntLe
    rw [integral_mul_const] at hIntLe
    have hV := t2_vertical_bound_z9r4 q χ hχ δ
    have hsx : 0 ≤ (√x)⁻¹ := by positivity
    calc (2 * π)⁻¹ * ‖∫ τ : ℝ, deriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + τ * Complex.I) /
          DirichletCharacter.LFunction χ ((-1 / 2 : ℂ) + τ * Complex.I) *
          (SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 2) *
            (x : ℂ) ^ ((-1 / 2 : ℂ) + τ * Complex.I))‖
        ≤ (2 * π)⁻¹ * ((∫ τ : ℝ, ‖deriv (DirichletCharacter.LFunction χ)
              ((-1 / 2 : ℂ) + τ * Complex.I) /
            DirichletCharacter.LFunction χ ((-1 / 2 : ℂ) + τ * Complex.I) *
            SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 2)‖) *
              (√x)⁻¹) :=
          mul_le_mul_of_nonneg_left hIntLe (inv_nonneg.mpr (by positivity))
      _ = ((2 * π)⁻¹ * ∫ τ : ℝ, ‖deriv (DirichletCharacter.LFunction χ)
              ((-1 / 2 : ℂ) + τ * Complex.I) /
            DirichletCharacter.LFunction χ ((-1 / 2 : ℂ) + τ * Complex.I) *
            SplitGaussian123.gaussianMellin δ (((-1 / 2 : ℂ) + τ * Complex.I) + 2)‖) *
              (√x)⁻¹ := by ring
      _ ≤ ((log q + 6.01) * (√(7 * √π / 16) + 2 * π * |δ| * √(3 * √π / 8))) *
              (√x)⁻¹ := mul_le_mul_of_nonneg_right hV hsx
      _ = (log q + 6.01) * (√(7 * √π / 16) + 2 * π * |δ| * √(3 * √π / 8)) / √x := by
          simp only [div_eq_mul_inv]

/-- LEAF: P0014 Lemma 4.4, display 4.29 on page 39, with the norms of display 4.50, as applied
on page 46 in the proof of Proposition 4.8: the zeros up to T, all on the critical line, give at
most (1.22 sqrt T log qT + 5.056 sqrt T + 1.423 log q + 37.19) sqrt x. The page prints 5.053 and
37.188; 5.056 is the lab repair recorded in MajorAssembly and DecompJ521LeavesProp48.errT2.
Class HARD. -/
theorem lemma_4_4_t2 (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    ‖lowZerosT2 χ δ x T‖ ≤
      (1.22 * √T * log (q * T) + 5.056 * √T + 1.423 * log q + 37.19) * √x := by
  unfold lowZerosT2 zeroTermT2
  exact t2_low_zeros_sum_bound_x7m4q x hx q χ hχ δ T hT hzeros

/-- LEAF: P0014 Lemma 4.7, page 45, as used on page 46: the zeros above T contribute at most
T log(qT/2π)(3.5 e^(-0.1598 T) + 0.64 e^(-0.1065 T²/(πδ)²)) x, the last exponential read as its
limit 0 at δ = 0. Class HARD. -/
theorem lemma_4_7 (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    ‖highZerosT2 χ δ x T‖ ≤
      T * log (q * T / (2 * π)) * (3.5 * exp (-0.1598 * T) +
        0.64 * (if δ = 0 then 0 else exp (-0.1065 * (T / (π * |δ|)) ^ 2))) * x := by
  sorry

/-- PROVED. The arithmetic of page 46: residue at most 2.138 + 10.99 abs δ and contour error
with 0.881 + 5.123 abs δ fit in (3 + 11 abs δ) + (log q + 6)(1 + 6 abs δ) x^(-1/2). -/
theorem budget_t2 {L d s : ℝ} (hL : 0 ≤ L) (hd : 0 ≤ d) (hs : 1 ≤ s) :
    (L + 6.01) * (0.881 + 5.123 * d) / s + (2.138 + 10.99 * d) ≤
      (L + 6) * (1 + 6 * d) / s + (3 + 11 * d) := by
  have hs0 : 0 < s := by linarith
  have key : (L + 6.01) * (0.881 + 5.123 * d) / s - (L + 6) * (1 + 6 * d) / s ≤
      0.862 + 0.01 * d := by
    rw [← sub_div, div_le_iff₀ hs0]
    nlinarith [mul_nonneg hd hL, mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 0.862 + 0.01 * d)]
  linarith

/-- The exact parent `prop_4_8` statement from the leaves. -/
theorem prop_4_8_of_leaves (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T0 : ℝ) (hT0 : max (4 * π ^ 2 * |δ|) 100 ≤ T0)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T0 → s.re = 1 / 2) :
    MajorShape etaT2 χ δ x (errT2 q T0 δ x) := by
  unfold MajorShape errT2
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < sqrt x := sqrt_pos.mpr hx0
  have hs1 : 1 ≤ sqrt x := one_le_sqrt.mpr hx
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hL : 0 ≤ log (q : ℝ) := log_nonneg hq1
  obtain ⟨R, hR, hE⟩ := lemma_4_1_t2 x hx q χ hχ δ T0
  have hLz := lemma_4_4_t2 x hx q χ hχ δ T0 hT0 hzeros
  have hHz := lemma_4_7 x hx q χ hχ δ T0 hT0 hzeros
  have hc0 := Lemma41Terms.c0_t2 (abs_nonneg δ)
  have hn := Lemma41Terms.lemma41_t2 (abs_nonneg δ)
  have hE' : (log q + 6.01) * (√(7 * √π / 16) + 2 * π * |δ| * √(3 * √π / 8)) / √x ≤
      (log q + 6.01) * (0.881 + 5.123 * |δ|) / √x :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by linarith)) hs0.le
  have hb := budget_t2 hL (abs_nonneg δ) hs1
  have htri : ‖Schi etaT2 χ δ x -
      (if q = 1 then fhat etaT2 (-δ) * x else 0)‖ ≤
      ‖Schi etaT2 χ δ x - (if q = 1 then fhat etaT2 (-δ) * x else 0) +
        lowZerosT2 χ δ x T0 + highZerosT2 χ δ x T0 + R‖ +
        ‖lowZerosT2 χ δ x T0‖ + ‖highZerosT2 χ δ x T0‖ + ‖R‖ := by
    calc
      _ = ‖(Schi etaT2 χ δ x - (if q = 1 then fhat etaT2 (-δ) * x else 0) +
          lowZerosT2 χ δ x T0 + highZerosT2 χ δ x T0 + R) -
          lowZerosT2 χ δ x T0 - highZerosT2 χ δ x T0 - R‖ := by congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (by
        gcongr
        exact (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _))
  have hsq : sqrt x * sqrt x = x := mul_self_sqrt hx0.le
  set H := T0 * log (q * T0 / (2 * π)) * (3.5 * exp (-0.1598 * T0) +
      0.64 * (if δ = 0 then 0 else exp (-0.1065 * (T0 / (π * |δ|)) ^ 2))) with hH
  set A := 1.22 * √T0 * log (q * T0) + 5.056 * √T0 + 1.423 * log q + 37.19 with hA
  have heq : (H + A / √x + (3 + 11 * |δ|) / x + (log q + 6) * (1 + 6 * |δ|) / (x * √x)) * x =
      H * x + A * √x + (3 + 11 * |δ|) + (log q + 6) * (1 + 6 * |δ|) / √x := by
    generalize hroot : sqrt x = s at hsq hs0
    have hsne : s ≠ 0 := hs0.ne'
    rw [← hsq]
    field_simp
  rw [heq]
  linarith

end LeanLab.HelfgottArcs.DecompJ521LeavesProp48S124Prop48
