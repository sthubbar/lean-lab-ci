import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
The power integral in the explicit formula route to Liu and Zhan 1997
Lemma 5.1, pages 388 and 389. AI wrote the Lean code.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- Express the zero contribution at two square root endpoints as an
integral of one power over the square interval. -/
theorem square_zero_increment_integral {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (ρ : ℂ) (hρ : ρ ≠ 0) :
    (∫ v in t..t + u, (v : ℂ) ^ (ρ / 2 - 1)) / 2 =
      (((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ := by
  have hcut : (0 : ℝ) ∉ Set.uIcc t (t + u) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    linarith [h.1]
  have hexp : ρ / 2 - 1 ≠ -1 := by
    intro h
    apply hρ
    linear_combination 2 * h
  rw [integral_cpow (Or.inr ⟨hexp, hcut⟩), sub_add_cancel]
  field_simp

/-- Control the oscillation of the paired zero term after the two powers
are evaluated at the same shifted point. The estimate holds on any
integration interval contained between Y over four and twice Y. -/
theorem square_zero_kernel_norm_le {Y a b : ℝ} (hY : 0 < Y)
    (ha : Y / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * Y)
    (s : ℂ) (hslo : -1 ≤ s.re) (hshi : s.re ≤ 0) :
    ‖∫ t in a..b, (t : ℂ) ^ (s - 1)‖ ≤ 64 * Y ^ s.re / (1 + |s.im|) := by
  have hap : 0 < a := by linarith
  have hbp := hap.trans_le hab
  have hd : 0 < 1 + |s.im| := by positivity
  have hYr : 0 ≤ Y ^ s.re := Real.rpow_nonneg hY.le _
  have hscale {x r : ℝ} (hx : Y / 4 ≤ x) (hrlo : -2 ≤ r) (hrhi : r ≤ 0) :
      x ^ r ≤ 16 * Y ^ r := by
    have h4 : (1 / 16 : ℝ) ≤ (4 : ℝ) ^ r := by
      calc
        (1 / 16 : ℝ) = (4 : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num [Real.rpow_two]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hrlo
    calc
      x ^ r ≤ (Y / 4) ^ r := Real.rpow_le_rpow_of_nonpos (by positivity) hx hrhi
      _ = Y ^ r / (4 : ℝ) ^ r := Real.div_rpow hY.le (by norm_num) _
      _ ≤ 16 * Y ^ r := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr h4) (Real.rpow_nonneg hY.le r)]
  by_cases him : |s.im| ≤ 1
  · have hpoint : ∀ x ∈ Set.uIoc a b, ‖(x : ℂ) ^ (s - 1)‖ ≤ 16 * Y ^ (s.re - 1) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hap.trans hx.1), Complex.sub_re, Complex.one_re]
      exact hscale (ha.trans hx.1.le) (by linarith) (by linarith)
    calc
      _ ≤ (16 * Y ^ (s.re - 1)) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hpoint
      _ ≤ (16 * Y ^ (s.re - 1)) * (2 * Y) :=
        mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; linarith)
          (by positivity)
      _ = 32 * Y ^ s.re := by
        rw [show (16 * Y ^ (s.re - 1)) * (2 * Y) = 32 * (Y ^ (s.re - 1) * Y ^ (1 : ℝ)) by
          rw [Real.rpow_one]; ring, ← Real.rpow_add hY, sub_add_cancel]
      _ ≤ _ := by
        rw [le_div_iff₀ hd]
        nlinarith only [mul_nonneg (sub_nonneg.mpr him) hYr]
  · have hgap : 0 < |s.im| := by exact zero_lt_one.trans (lt_of_not_ge him)
    have hs : s ≠ 0 := by
      intro h
      simp [h] at hgap
    have hcut : (0 : ℝ) ∉ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]
      intro h
      linarith [h.1]
    have hexp : s - 1 ≠ -1 := by
      intro h
      apply hs
      linear_combination h
    rw [integral_cpow (Or.inr ⟨hexp, hcut⟩), sub_add_cancel, norm_div]
    have hnum : ‖(b : ℂ) ^ s - (a : ℂ) ^ s‖ ≤ 32 * Y ^ s.re := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hbp, Complex.norm_cpow_eq_rpow_re_of_pos hap]
      have h1 := hscale ha (by linarith : -2 ≤ s.re) hshi
      have h2 := hscale (ha.trans hab) (by linarith : -2 ≤ s.re) hshi
      linarith
    calc
      _ ≤ 32 * Y ^ s.re / |s.im| :=
        div_le_div₀ (by positivity) hnum hgap (Complex.abs_im_le_norm _)
      _ ≤ _ := by
        rw [div_le_div_iff₀ hgap hd]
        nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge him))) hYr]

/-- When both zeros use the same shift, their imaginary parts enter only
through their difference. This is the kernel after Cauchy Schwarz in
the shift of the zero increment integral. -/
theorem square_zero_pair_kernel_norm_le {Y w : ℝ} (hY : 0 < Y)
    (hw : 0 ≤ w) (hwY : w ≤ Y) (ρ τ : ℂ)
    (hρ : ρ.re ∈ Set.Icc (0 : ℝ) 1) (hτ : τ.re ∈ Set.Icc (0 : ℝ) 1) :
    ‖∫ t in Y / 4..Y, ((t + w : ℝ) : ℂ) ^ (ρ / 2 - 1) *
      ((t + w : ℝ) : ℂ) ^ (star τ / 2 - 1)‖ ≤
        128 * Y ^ ((ρ.re + τ.re) / 2 - 1) / (1 + |ρ.im - τ.im|) := by
  let s : ℂ := (ρ + star τ) / 2 - 1
  have hsre : s.re = (ρ.re + τ.re) / 2 - 1 := by simp [s]
  have hsim : s.im = (ρ.im - τ.im) / 2 := by simp [s, sub_eq_add_neg]
  have he : (∫ t in Y / 4..Y, ((t + w : ℝ) : ℂ) ^ (ρ / 2 - 1) *
      ((t + w : ℝ) : ℂ) ^ (star τ / 2 - 1)) =
      ∫ t in Y / 4..Y, ((t + w : ℝ) : ℂ) ^ (s - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    dsimp only
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
      (show 0 < t + w by linarith [ht.1]).ne')]
    congr 1
    dsimp [s]
    ring
  rw [he, intervalIntegral.integral_comp_add_right
    (f := fun t : ℝ => (t : ℂ) ^ (s - 1)) w]
  have hslo : -1 ≤ s.re := by rw [hsre]; linarith [hρ.1, hτ.1]
  have hshi : s.re ≤ 0 := by rw [hsre]; linarith [hρ.2, hτ.2]
  apply (square_zero_kernel_norm_le hY (by linarith) (by linarith) (by linarith) s hslo hshi).trans
  rw [hsre, hsim, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [Real.rpow_nonneg hY.le ((ρ.re + τ.re) / 2 - 1)]

/-- Apply the common-shift estimate to a finite zero sum. Multiplicity
can be included in the coefficient of each zero. -/
theorem square_zero_sum_energy_le {ι : Type*} {Y w : ℝ} (hY : 0 < Y)
    (hw : 0 ≤ w) (hwY : w ≤ Y) (S : Finset ι) (ρ c : ι → ℂ)
    (hρ : ∀ i ∈ S, (ρ i).re ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t in Y / 4..Y, ‖∑ i ∈ S, c i * ((t + w : ℝ) : ℂ) ^ (ρ i / 2 - 1)‖ ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ S, (‖c i‖ * ‖c j‖) *
        (128 * Y ^ (((ρ i).re + (ρ j).re) / 2 - 1) / (1 + |(ρ i).im - (ρ j).im|)) := by
  classical
  let F (i : ι) (t : ℝ) := ((t + w : ℝ) : ℂ) ^ (ρ i / 2 - 1)
  let G (j : ι) (t : ℝ) := ((t + w : ℝ) : ℂ) ^ (star (ρ j) / 2 - 1)
  let P (i j : ι) (t : ℝ) := (c i * star (c j)) * (F i t * G j t)
  let E := ∫ t in Y / 4..Y, ‖∑ i ∈ S, c i * F i t‖ ^ 2
  have hy : Y / 4 ≤ Y := by linarith
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc (Y / 4) Y) : 0 < t + w := by
    rw [Set.uIcc_of_le hy] at ht
    linarith [ht.1]
  have hc (s : ℂ) : ContinuousOn (fun t : ℝ => ((t + w : ℝ) : ℂ) ^ s)
      (Set.uIcc (Y / 4) Y) := by
    intro t ht
    have hshift : ContinuousAt (fun x : ℝ => x + w) t :=
      continuousAt_id.add continuousAt_const
    exact ((Complex.continuousAt_ofReal_cpow_const (t + w) s
      (Or.inr (hpos t ht).ne')).comp' (f := fun x : ℝ => x + w) (x := t) hshift).continuousWithinAt
  have hP (i j : ι) : IntervalIntegrable (P i j) MeasureTheory.volume (Y / 4) Y :=
    (continuousOn_const.mul ((hc _).mul (hc _))).intervalIntegrable
  have hexpand (t : ℝ) (ht : t ∈ Set.uIcc (Y / 4) Y) :
      ((‖∑ i ∈ S, c i * F i t‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ S, ∑ j ∈ S, P i j t := by
    have harg : (((t + w : ℝ) : ℂ)).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (hpos t ht).le]
      exact Real.pi_ne_zero.symm
    have hconj (j : ι) : (starRingEnd ℂ) (F j t) = G j t := by
      simpa [F, G, map_sub, map_div₀, map_ofNat] using
        (Complex.cpow_conj (((t + w : ℝ) : ℂ)) (ρ j / 2 - 1) harg).symm
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [map_sum, map_mul, hconj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    change c i * F i t * (star (c j) * G j t) = _
    unfold P
    ring
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg hy fun _ _ => sq_nonneg _
  have hE :
      (E : ℂ) = ∑ i ∈ S, ∑ j ∈ S, ∫ t in Y / 4..Y, P i j t := by
    calc
      _ = ∫ t in Y / 4..Y, ((‖∑ i ∈ S, c i * F i t‖ ^ 2 : ℝ) : ℂ) :=
        intervalIntegral.integral_ofReal.symm
      _ = ∫ t in Y / 4..Y, ∑ i ∈ S, ∑ j ∈ S, P i j t :=
        intervalIntegral.integral_congr hexpand
      _ = ∑ i ∈ S, ∫ t in Y / 4..Y, ∑ j ∈ S, P i j t :=
        intervalIntegral.integral_finsetSum (f := fun i t => ∑ j ∈ S, P i j t) (fun i _ => by
          have heq : (fun t : ℝ => ∑ j ∈ S, P i j t) = ∑ j ∈ S, P i j := by
            ext t
            rw [Finset.sum_apply]
          rw [heq]
          exact IntervalIntegrable.sum S (fun j _ => hP i j))
      _ = _ := Finset.sum_congr rfl fun i _ =>
        intervalIntegral.integral_finsetSum (f := P i) (fun j _ => hP i j)
  change E ≤ _
  rw [← show ‖(E : ℂ)‖ = E by rw [Complex.norm_real, Real.norm_of_nonneg hE0], hE]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_))
  change ‖∫ t in Y / 4..Y, (c i * star (c j)) * (F i t * G j t)‖ ≤ _
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left
    (square_zero_pair_kernel_norm_le hY hw hwY (ρ i) (ρ j) (hρ i hi) (hρ j hj)) (by positivity)

end LeanLab.KumchevLiu2007.BlockSplit628
