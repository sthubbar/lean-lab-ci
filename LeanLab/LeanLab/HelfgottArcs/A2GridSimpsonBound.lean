/-
Quadrature error bounds for the two smooth pieces of the a2 grid certificate.
AI wrote the Lean code for the a2 grid restatement.
-/
import LeanLab.HelfgottArcs.Decomp119bLeavesA2

namespace LeanLab.HelfgottArcs.Decomp119bLeavesA2
open MeasureTheory Set Real Filter

open scoped FourierTransform

private lemma iteratedDeriv_e_neg_mul (δ : ℝ) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ => e (-(s * δ))) =
      fun s : ℝ => (-2 * π * Complex.I * (δ : ℂ)) ^ k * e (-(s * δ)) := by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      have h := (hasDerivAt_e_neg_mul δ x).const_mul
        ((-2 * π * Complex.I * (δ : ℂ)) ^ k)
      rw [h.deriv]
      rw [pow_succ]
      ring

private lemma hasDerivAt_const_div_pow (A : ℂ) {x : ℝ} (hx : x ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    HasDerivAt (fun y : ℝ => A / (y : ℂ) ^ m)
      (-(m : ℂ) * A / (x : ℂ) ^ (m + 1)) x := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hne : (x : ℂ) ^ m ≠ 0 := pow_ne_zero m hxC
  have hid : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hpow : HasDerivAt (fun y : ℝ => (y : ℂ) ^ m)
      ((m : ℂ) * (x : ℂ) ^ (m - 1)) x := by
    have h := hid.pow m
    convert h using 1
    ring
  have hdiv := (hasDerivAt_const x A).div hpow hne
  convert hdiv using 1
  field_simp [hne]
  have hpow2 : ((x : ℂ) ^ m) ^ 2 = (x : ℂ) ^ (m + 1) * (x : ℂ) ^ (m - 1) := by
    rw [sq, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpow2]
  ring

private lemma iteratedDeriv_const_div_sq_aux (A : ℂ) (k : ℕ) (x : ℝ) (hx : x ≠ 0) :
    iteratedDeriv k (fun y : ℝ => A / (y : ℂ) ^ 2) x =
      (A * ((-1 : ℂ) ^ k * (Nat.factorial (k + 1) : ℂ))) / (x : ℂ) ^ (k + 2) := by
  induction k generalizing x with
  | zero =>
      simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_one, mul_one, one_mul]
      ring
  | succ k ih =>
      rw [iteratedDeriv_succ]
      have heq : (fun y : ℝ => iteratedDeriv k (fun y : ℝ => A / (y : ℂ) ^ 2) y)
          =ᶠ[nhds x]
          (fun y : ℝ => (A * ((-1 : ℂ) ^ k * (Nat.factorial (k + 1) : ℂ))) /
            (y : ℂ) ^ (k + 2)) := by
        filter_upwards [isOpen_ne.mem_nhds hx] with y hy
        exact ih y hy
      rw [heq.deriv_eq]
      have hder := hasDerivAt_const_div_pow
        (A * ((-1 : ℂ) ^ k * (Nat.factorial (k + 1) : ℂ))) hx (k + 2) (by omega)
      rw [hder.deriv]
      have hfact : (Nat.factorial (k + 2) : ℂ) =
          ((k : ℂ) + 2) * (Nat.factorial (k + 1) : ℂ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hpow : (-1 : ℂ) ^ (k + 1) = (-1 : ℂ) ^ k * (-1 : ℂ) := by
        rw [pow_succ]
      have hden : (k + 2 + 1 : ℕ) = (k + 1) + 2 := by omega
      rw [hden, hfact, hpow]
      have hxpow : (x : ℂ) ^ (k + 3) ≠ 0 := by
        exact pow_ne_zero _ (by exact_mod_cast hx)
      field_simp [hxpow]
      push_cast
      ring

private lemma contDiff_e_neg_mul (δ : ℝ) :
    ContDiff ℝ 4 (fun s : ℝ => e (-(s * δ))) := by
  unfold e
  have h1 : ContDiff ℝ 4 (fun s : ℝ => (-(s * δ) : ℝ)) := by fun_prop
  have h2 : ContDiff ℝ 4 (fun s : ℝ => ((-(s * δ) : ℝ) : ℂ)) := by
    simpa [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg, Complex.ofReal_mul] using Complex.ofRealCLM.contDiff.comp h1
  have h3 : ContDiff ℝ 4 (fun s : ℝ => Complex.I * ((-(s * δ) : ℝ) : ℂ)) :=
    contDiff_const.mul h2
  have h4 : ContDiff ℝ 4 (fun s : ℝ =>
      (π : ℂ) * (Complex.I * ((-(s * δ) : ℝ) : ℂ))) :=
    contDiff_const.mul h3
  have h5 : ContDiff ℝ 4 (fun s : ℝ =>
      2 * ((π : ℂ) * (Complex.I * ((-(s * δ) : ℝ) : ℂ)))) :=
    contDiff_const.mul h4
  have h5' : ContDiff ℝ 4 (fun s : ℝ =>
      2 * (π : ℂ) * Complex.I * ((-(s * δ) : ℝ) : ℂ)) := by
    simpa only [mul_assoc] using h5
  exact h5'.cexp

private lemma contDiffAt_const_div_sq (A : ℂ) {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ 4 (fun y : ℝ => A / (y : ℂ) ^ 2) x := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hne : (x : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hxC
  have hof : ContDiffAt ℝ 4 (fun y : ℝ => (y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt
  have hpow : ContDiffAt ℝ 4 (fun y : ℝ => (y : ℂ) ^ 2) x := hof.pow 2
  have hconst : ContDiffAt ℝ 4 (fun _ : ℝ => A) x := contDiffAt_const
  have hinv : ContDiffAt ℝ 4 (fun y : ℝ => ((y : ℂ) ^ 2)⁻¹) x := hpow.inv hne
  have hmul : ContDiffAt ℝ 4 (fun y : ℝ => A * ((y : ℂ) ^ 2)⁻¹) x := hconst.mul hinv
  simpa only [div_eq_mul_inv] using hmul

private lemma continuous_cubic (d0 d1 d2 d3 : ℂ) :
    Continuous (fun u : ℝ =>
      d0 + (u : ℂ) * d1 + ((u : ℂ) ^ 2 / 2) * d2 + ((u : ℂ) ^ 3 / 6) * d3) := by
  have hc : Continuous (fun u : ℝ => (u : ℂ)) := Complex.continuous_ofReal
  have h0 : Continuous (fun _ : ℝ => d0) := continuous_const
  have h1 : Continuous (fun u : ℝ => (u : ℂ) * d1) := hc.mul continuous_const
  have h2 : Continuous (fun u : ℝ => ((u : ℂ) ^ 2 / 2) * d2) :=
    ((hc.pow 2).div_const 2).mul continuous_const
  have h3 : Continuous (fun u : ℝ => ((u : ℂ) ^ 3 / 6) * d3) :=
    ((hc.pow 3).div_const 6).mul continuous_const
  exact ((h0.add h1).add h2).add h3

private lemma simpson_exact_cubic (h : ℝ) (d0 d1 d2 d3 : ℂ) :
    (∫ u in (-h)..h,
      (d0 + (u : ℂ) * d1 + ((u : ℂ) ^ 2 / 2) * d2 + ((u : ℂ) ^ 3 / 6) * d3)) =
    (((h / 3 : ℝ) : ℂ) *
      ((d0 + ((-h : ℝ) : ℂ) * d1 + (((-h : ℝ) : ℂ) ^ 2 / 2) * d2 +
          (((-h : ℝ) : ℂ) ^ 3 / 6) * d3) +
       4 * (d0 + ((0 : ℝ) : ℂ) * d1 + (((0 : ℝ) : ℂ) ^ 2 / 2) * d2 +
          (((0 : ℝ) : ℂ) ^ 3 / 6) * d3) +
       (d0 + (h : ℂ) * d1 + ((h : ℂ) ^ 2 / 2) * d2 +
          ((h : ℂ) ^ 3 / 6) * d3))) := by
  let Q : ℝ → ℂ := fun u =>
      d0 + (u : ℂ) * d1 + ((u : ℂ) ^ 2 / 2) * d2 + ((u : ℂ) ^ 3 / 6) * d3
  let F : ℝ → ℂ := fun u =>
      (u : ℂ) * d0 + ((u : ℂ) ^ 2 / 2) * d1 + ((u : ℂ) ^ 3 / 6) * d2 +
        ((u : ℂ) ^ 4 / 24) * d3
  have hid : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := by
    intro u
    simpa using (hasDerivAt_id u).ofReal_comp
  have h2d : ∀ u : ℝ, HasDerivAt (fun u : ℝ => ((u : ℂ) ^ 2 / 2)) (u : ℂ) u := by
    intro u
    have h := ((hid u).pow 2).div_const (2 : ℂ)
    convert h using 1
    ring
  have h3d : ∀ u : ℝ, HasDerivAt (fun u : ℝ => ((u : ℂ) ^ 3 / 6))
      (((u : ℂ) ^ 2 / 2)) u := by
    intro u
    have h := ((hid u).pow 3).div_const (6 : ℂ)
    convert h using 1
    ring
  have h4d : ∀ u : ℝ, HasDerivAt (fun u : ℝ => ((u : ℂ) ^ 4 / 24))
      (((u : ℂ) ^ 3 / 6)) u := by
    intro u
    have h := ((hid u).pow 4).div_const (24 : ℂ)
    convert h using 1
    ring
  have hF : ∀ u : ℝ, HasDerivAt F (Q u) u := by
    intro u
    have hd0 := (hid u).mul_const d0
    have hd1 := (h2d u).mul_const d1
    have hd2 := (h3d u).mul_const d2
    have hd3 := (h4d u).mul_const d3
    have hsum := ((hd0.add hd1).add hd2).add hd3
    convert hsum using 1
    simp only [Q]
    ring
  have hQcont : Continuous Q := continuous_cubic d0 d1 d2 d3
  have hint : (∫ u in (-h)..h, Q u) = F h - F (-h) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u hu
      exact hF u
    · exact hQcont.intervalIntegrable (-h) h
  change (∫ u in (-h)..h, Q u) = _
  rw [hint]
  simp only [F, Q]
  push_cast
  ring_nf

private lemma abs_sub_le_of_mem_uIoc {c x t : ℝ} (ht : t ∈ uIoc c x) :
    |x - t| ≤ |x - c| := by
  rcases le_or_gt c x with hcx | hcx
  · rw [Set.uIoc_of_le hcx] at ht
    rw [abs_of_nonneg (by linarith [ht.2] : 0 ≤ x - t),
      abs_of_nonneg (by linarith : 0 ≤ x - c)]
    linarith [ht.1]
  · have hxl : x ≤ c := le_of_lt hcx
    rw [Set.uIoc_of_ge hxl] at ht
    rw [show x - t = -(t - x) by ring, show x - c = -(c - x) by ring,
      abs_neg, abs_neg, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - x),
      abs_of_nonneg (by linarith : 0 ≤ c - x)]
    linarith [ht.2]

private lemma taylorWithinEval_uIcc_eq_univ
    {f : ℝ → ℂ} {n : ℕ} {c x : ℝ} (hC : ContDiffAt ℝ n f c) :
    taylorWithinEval f n (uIcc c x) c x = taylorWithinEval f n univ c x := by
  by_cases hxc : x = c
  · subst x
    simp
  · have hcx : c ≠ x := Ne.symm hxc
    have hux : UniqueDiffOn ℝ (uIcc c x) := uniqueDiffOn_uIcc hcx
    have hmemc : c ∈ uIcc c x := by simp [uIcc]
    rw [taylor_within_apply, taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hiter : iteratedDerivWithin k f (uIcc c x) c = iteratedDeriv k f c :=
      iteratedDerivWithin_eq_iteratedDeriv hux (hC.of_le (by exact_mod_cast hk_le)) hmemc
    rw [hiter, iteratedDerivWithin_univ]

private lemma taylor_remainder_bound
    (f : ℝ → ℂ) {c h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (hC : ∀ x ∈ Icc (c - h) (c + h), ContDiffAt ℝ 4 f x)
    (hder : ∀ x ∈ Icc (c - h) (c + h), ‖iteratedDeriv 4 f x‖ ≤ M) :
    ∀ x ∈ Icc (c - h) (c + h),
      ‖f x - taylorWithinEval f 3 univ c x‖ ≤ M * |x - c| ^ 4 / 6 := by
  intro x hx
  by_cases hxc : x = c
  · subst x
    simp [taylorWithinEval_self]
  · have hcx : c ≠ x := Ne.symm hxc
    have hsub : uIcc c x ⊆ Icc (c - h) (c + h) := by
      intro y hy
      rcases le_total c x with hcxle | hxcle
      · rw [Set.uIcc_of_le hcxle] at hy
        exact ⟨by linarith [hy.1, hh.le, hx.1], le_trans hy.2 hx.2⟩
      · rw [Set.uIcc_of_ge hxcle] at hy
        exact ⟨le_trans (by linarith [hx.1]) hy.1, by linarith [hy.2, hh.le, hx.2]⟩
    have hfOn : ContDiffOn ℝ 4 f (uIcc c x) := by
      intro y hy
      exact (hC y (hsub hy)).contDiffWithinAt
    have hT := taylor_integral_remainder (f := f) (x := x) (x₀ := c) (n := 3) hfOn
    have hteq : taylorWithinEval f 3 (uIcc c x) c x = taylorWithinEval f 3 univ c x :=
      taylorWithinEval_uIcc_eq_univ ((hC c ⟨by linarith [hh], by linarith [hh]⟩).of_le (by norm_num))
    rw [hteq] at hT
    rw [hT]
    have hu : UniqueDiffOn ℝ (uIcc c x) := uniqueDiffOn_uIcc hcx
    have hCst : ∀ t ∈ Set.uIoc c x,
        ‖((x - t) ^ 3 / (Nat.factorial 3 : ℝ)) • iteratedDerivWithin 4 f (uIcc c x) t‖ ≤
          M * |x - c| ^ 3 / 6 := by
      intro t ht
      have ht_uIcc : t ∈ uIcc c x := Set.uIoc_subset_uIcc ht
      have ht_panel : t ∈ Icc (c - h) (c + h) := hsub ht_uIcc
      have hwithin : iteratedDerivWithin 4 f (uIcc c x) t = iteratedDeriv 4 f t :=
        iteratedDerivWithin_eq_iteratedDeriv hu (hC t ht_panel) ht_uIcc
      have hf4 : ‖iteratedDeriv 4 f t‖ ≤ M := hder t ht_panel
      have htabs : |x - t| ≤ |x - c| := abs_sub_le_of_mem_uIoc ht
      calc ‖((x - t) ^ 3 / (Nat.factorial 3 : ℝ)) • iteratedDerivWithin 4 f (uIcc c x) t‖
          = |(x - t) ^ 3 / (Nat.factorial 3 : ℝ)| * ‖iteratedDerivWithin 4 f (uIcc c x) t‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ = |x - t| ^ 3 / 6 * ‖iteratedDeriv 4 f t‖ := by
            rw [hwithin, abs_div, abs_pow]
            norm_num
        _ ≤ |x - c| ^ 3 / 6 * M := by
            apply mul_le_mul
            · apply div_le_div_of_nonneg_right ?_ (by norm_num : (0 : ℝ) ≤ 6)
              exact pow_le_pow_left₀ (abs_nonneg _) htabs 3
            · exact hf4
            · exact norm_nonneg _
            · positivity
        _ = M * |x - c| ^ 3 / 6 := by ring
    have hInt := intervalIntegral.norm_integral_le_of_norm_le_const hCst
    calc ‖∫ t in c..x, ((x - t) ^ 3 / (Nat.factorial 3 : ℝ)) • iteratedDerivWithin 4 f (uIcc c x) t‖
        ≤ (M * |x - c| ^ 3 / 6) * |x - c| := hInt
      _ = M * |x - c| ^ 4 / 6 := by ring

private lemma simpson_panel_error
    (f : ℝ → ℂ) (c h M : ℝ) (hh : 0 < h) (hM : 0 ≤ M)
    (hC : ∀ x ∈ Icc (c - h) (c + h), ContDiffAt ℝ 4 f x)
    (hder : ∀ x ∈ Icc (c - h) (c + h), ‖iteratedDeriv 4 f x‖ ≤ M) :
    ‖(∫ x in (c - h)..(c + h), f x) -
      ((h / 3 : ℝ) : ℂ) * (f (c - h) + 4 * f c + f (c + h))‖ ≤
        4 * M * h ^ 5 / 9 := by
  let d0 : ℂ := f c
  let d1 : ℂ := iteratedDeriv 1 f c
  let d2 : ℂ := iteratedDeriv 2 f c
  let d3 : ℂ := iteratedDeriv 3 f c
  let Q : ℝ → ℂ := fun u =>
      d0 + (u : ℂ) * d1 + ((u : ℂ) ^ 2 / 2) * d2 + ((u : ℂ) ^ 3 / 6) * d3
  let P : ℝ → ℂ := fun x => Q (x - c)
  have hP_taylor : ∀ x : ℝ, P x = taylorWithinEval f 3 univ c x := by
    intro x
    rw [taylor_within_apply]
    simp only [iteratedDerivWithin_univ]
    have hsum : (∑ k ∈ Finset.range (3 + 1),
        (((Nat.factorial k : ℝ)⁻¹ * (x - c) ^ k) • iteratedDeriv k f c)) =
        (((Nat.factorial 0 : ℝ)⁻¹ * (x - c) ^ 0) • iteratedDeriv 0 f c) +
        (((Nat.factorial 1 : ℝ)⁻¹ * (x - c) ^ 1) • iteratedDeriv 1 f c) +
        (((Nat.factorial 2 : ℝ)⁻¹ * (x - c) ^ 2) • iteratedDeriv 2 f c) +
        (((Nat.factorial 3 : ℝ)⁻¹ * (x - c) ^ 3) • iteratedDeriv 3 f c) := by
      norm_num [Finset.sum_range_succ]
    rw [hsum]
    simp only [P, Q, d0, d1, d2, d3, Complex.real_smul, iteratedDeriv_zero]
    norm_num
    push_cast
    ring
  have hP_int : (∫ x in (c - h)..(c + h), P x) =
      ((h / 3 : ℝ) : ℂ) * (P (c - h) + 4 * P c + P (c + h)) := by
    have hcomp := intervalIntegral.integral_comp_add_right (f := P) (a := -h) (b := h) c
    have hcomp' : (∫ u in (-h)..h, P (u + c)) = ∫ x in (c - h)..(c + h), P x := by
      simpa only [show -h + c = c - h by ring, show h + c = c + h by ring] using hcomp
    have hval : (∫ u in (-h)..h, P (u + c)) = ∫ u in (-h)..h, Q u := by
      apply intervalIntegral.integral_congr
      intro u hu
      simp only [P]
      congr 1
      ring
    calc (∫ x in (c - h)..(c + h), P x)
        = ∫ u in (-h)..h, P (u + c) := hcomp'.symm
      _ = ∫ u in (-h)..h, Q u := hval
      _ = ((h / 3 : ℝ) : ℂ) * (Q (-h) + 4 * Q 0 + Q h) :=
          simpson_exact_cubic h d0 d1 d2 d3
      _ = ((h / 3 : ℝ) : ℂ) * (P (c - h) + 4 * P c + P (c + h)) := by
          congr 1
          have h1 : P (c - h) = Q (-h) := by simp only [P]; congr 1; ring
          have h2 : P c = Q 0 := by simp only [P]; congr 1; ring
          have h3 : P (c + h) = Q h := by simp only [P]; congr 1; ring
          rw [h1, h2, h3]
  have hQcont : Continuous Q := continuous_cubic d0 d1 d2 d3
  have hPcont : Continuous P := by
    change Continuous (fun x : ℝ => Q (x - c))
    exact hQcont.comp (continuous_id.sub continuous_const)
  have hle : c - h ≤ c + h := by linarith
  have hfcont : ContinuousOn f (Icc (c - h) (c + h)) := by
    intro x hx
    exact (hC x hx).continuousAt.continuousWithinAt
  have hRcont : ContinuousOn (fun x => f x - P x) (Icc (c - h) (c + h)) :=
    hfcont.sub hPcont.continuousOn
  have hPint : IntervalIntegrable P volume (c - h) (c + h) :=
    hPcont.intervalIntegrable (c - h) (c + h)
  have hRint : IntervalIntegrable (fun x => f x - P x) volume (c - h) (c + h) :=
    hRcont.intervalIntegrable_of_Icc hle
  have hsplit_int : (∫ x in (c - h)..(c + h), f x) =
      (∫ x in (c - h)..(c + h), P x) +
      (∫ x in (c - h)..(c + h), f x - P x) := by
    rw [← intervalIntegral.integral_add hPint hRint]
    apply intervalIntegral.integral_congr
    intro x hx
    ring
  have hRbound : ∀ x ∈ Icc (c - h) (c + h),
      ‖f x - P x‖ ≤ M * |x - c| ^ 4 / 6 := by
    intro x hx
    have hb := taylor_remainder_bound f hh hM hC hder x hx
    rw [hP_taylor x]
    exact hb
  have hIntR : ‖∫ x in (c - h)..(c + h), f x - P x‖ ≤ M * h ^ 5 / 3 := by
    have hCst : ∀ x ∈ Set.uIoc (c - h) (c + h),
        ‖f x - P x‖ ≤ M * h ^ 4 / 6 := by
      intro x hx
      have hxI : x ∈ Icc (c - h) (c + h) := by
        have h := Set.uIoc_subset_uIcc hx
        rwa [Set.uIcc_of_le hle] at h
      have hb := hRbound x hxI
      have hxabs : |x - c| ≤ h := by
        rw [abs_le]
        constructor <;> linarith [hxI.1, hxI.2]
      have hp : |x - c| ^ 4 ≤ h ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hxabs 4
      calc ‖f x - P x‖ ≤ M * |x - c| ^ 4 / 6 := hb
        _ ≤ M * h ^ 4 / 6 := by gcongr
    have hInt := intervalIntegral.norm_integral_le_of_norm_le_const hCst
    calc ‖∫ x in (c - h)..(c + h), f x - P x‖
        ≤ (M * h ^ 4 / 6) * |(c + h) - (c - h)| := hInt
      _ = M * h ^ 5 / 3 := by
          rw [show (c + h) - (c - h) = 2 * h by ring,
            abs_of_pos (by linarith : 0 < 2 * h)]
          ring
  have hRc : f c - P c = 0 := by
    rw [show f c - P c = f c - taylorWithinEval f 3 univ c c by rw [hP_taylor c]]
    simp [taylorWithinEval_self]
  have hRm : ‖f (c - h) - P (c - h)‖ ≤ M * h ^ 4 / 6 := by
    have hb := hRbound (c - h) ⟨by linarith, by linarith⟩
    rwa [show (c - h) - c = -h by ring, abs_neg, abs_of_pos hh] at hb
  have hRp : ‖f (c + h) - P (c + h)‖ ≤ M * h ^ 4 / 6 := by
    have hb := hRbound (c + h) ⟨by linarith, by linarith⟩
    rwa [show (c + h) - c = h by ring, abs_of_pos hh] at hb
  have hSR : ‖((h / 3 : ℝ) : ℂ) *
      ((f (c - h) - P (c - h)) + 4 * (f c - P c) + (f (c + h) - P (c + h)))‖
        ≤ M * h ^ 5 / 9 := by
    rw [hRc]
    have hsum_eq : (f (c - h) - P (c - h)) + 4 * 0 +
        (f (c + h) - P (c + h)) =
        (f (c - h) - P (c - h)) + (f (c + h) - P (c + h)) := by ring
    rw [hsum_eq]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ h / 3)]
    have htri : ‖(f (c - h) - P (c - h)) + (f (c + h) - P (c + h))‖ ≤
        M * h ^ 4 / 6 + M * h ^ 4 / 6 := by
      calc ‖(f (c - h) - P (c - h)) + (f (c + h) - P (c + h))‖
          ≤ ‖f (c - h) - P (c - h)‖ + ‖f (c + h) - P (c + h)‖ := norm_add_le _ _
        _ ≤ M * h ^ 4 / 6 + M * h ^ 4 / 6 := add_le_add hRm hRp
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ h / 3)
    calc (h / 3) * ‖(f (c - h) - P (c - h)) + (f (c + h) - P (c + h))‖
        ≤ (h / 3) * (M * h ^ 4 / 6 + M * h ^ 4 / 6) := hmul
      _ = M * h ^ 5 / 9 := by ring
  have hAlg : (∫ x in (c - h)..(c + h), f x) -
      ((h / 3 : ℝ) : ℂ) * (f (c - h) + 4 * f c + f (c + h)) =
    ((∫ x in (c - h)..(c + h), P x) -
      ((h / 3 : ℝ) : ℂ) * (P (c - h) + 4 * P c + P (c + h))) +
    ((∫ x in (c - h)..(c + h), f x - P x) -
      ((h / 3 : ℝ) : ℂ) *
        ((f (c - h) - P (c - h)) + 4 * (f c - P c) + (f (c + h) - P (c + h)))) := by
    rw [hsplit_int]
    ring
  rw [hAlg]
  calc ‖((∫ x in (c - h)..(c + h), P x) -
        ((h / 3 : ℝ) : ℂ) * (P (c - h) + 4 * P c + P (c + h))) +
      ((∫ x in (c - h)..(c + h), f x - P x) -
        ((h / 3 : ℝ) : ℂ) *
          ((f (c - h) - P (c - h)) + 4 * (f c - P c) + (f (c + h) - P (c + h))))‖
      ≤ ‖(∫ x in (c - h)..(c + h), P x) -
          ((h / 3 : ℝ) : ℂ) * (P (c - h) + 4 * P c + P (c + h))‖ +
        ‖(∫ x in (c - h)..(c + h), f x - P x) -
          ((h / 3 : ℝ) : ℂ) *
            ((f (c - h) - P (c - h)) + 4 * (f c - P c) + (f (c + h) - P (c + h)))‖ :=
        norm_add_le _ _
    _ ≤ 0 + (M * h ^ 5 / 3 + M * h ^ 5 / 9) := by
        have h0 : ‖(∫ x in (c - h)..(c + h), P x) -
            ((h / 3 : ℝ) : ℂ) * (P (c - h) + 4 * P c + P (c + h))‖ = 0 := by
          rw [hP_int, sub_self, norm_zero]
        have h2 : ‖(∫ x in (c - h)..(c + h), f x - P x) -
            ((h / 3 : ℝ) : ℂ) *
              ((f (c - h) - P (c - h)) + 4 * (f c - P c) + (f (c + h) - P (c + h)))‖
            ≤ M * h ^ 5 / 3 + M * h ^ 5 / 9 :=
          (norm_sub_le _ _).trans (add_le_add hIntR hSR)
        rw [h0]
        linarith
    _ = 4 * M * h ^ 5 / 9 := by ring

private lemma simpson_sum_step (g : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (2 * (n + 1) + 1),
        (if i = 0 ∨ i = 2 * (n + 1) then (1 : ℂ)
          else if i % 2 = 1 then 4 else 2) * g i) =
      (∑ i ∈ Finset.range (2 * n + 1),
        (if i = 0 ∨ i = 2 * n then (1 : ℂ)
          else if i % 2 = 1 then 4 else 2) * g i) +
      (g (2 * n) + 4 * g (2 * n + 1) + g (2 * n + 2)) := by
  have h1 : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
  rw [h1, Finset.sum_range_succ]
  have h2 : 2 * n + 2 = (2 * n + 1) + 1 := by omega
  rw [h2, Finset.sum_range_succ]
  rw [show 2 * n + 1 = (2 * n) + 1 by omega, Finset.sum_range_succ]
  rw [show 2 * n + 1 = (2 * n) + 1 by omega, Finset.sum_range_succ]
  have hsum_eq : (∑ i ∈ Finset.range (2 * n),
        (if i = 0 ∨ i = 2 * (n + 1) then (1 : ℂ)
          else if i % 2 = 1 then 4 else 2) * g i) =
      (∑ i ∈ Finset.range (2 * n),
        (if i = 0 ∨ i = 2 * n then (1 : ℂ)
          else if i % 2 = 1 then 4 else 2) * g i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hi1 : i ≠ 2 * n := by omega
    have hi2 : i ≠ 2 * (n + 1) := by omega
    simp [hi1, hi2]
  rw [hsum_eq]
  have hne0 : ¬ (2 * n = 0 ∨ 2 * n = 2 * (n + 1)) := by omega
  have hmod2 : ¬ (2 * n) % 2 = 1 := by omega
  have hne1 : ¬ (2 * n + 1 = 0 ∨ 2 * n + 1 = 2 * (n + 1)) := by omega
  have hmod1 : (2 * n + 1) % 2 = 1 := by omega
  have he2 : 2 * n + 2 = 2 * (n + 1) := by omega
  have hpref_end : 2 * n = 0 ∨ 2 * n = 2 * n := by simp
  simp only [hne0, hmod2, hne1, hmod1, he2, hpref_end, if_false, if_true,
    or_true, true_or]
  ring

private lemma simpson_fixed_panels_aux
    (f : ℝ → ℂ) (a Δ M : ℝ) (hΔ : 0 < Δ) (hM : 0 ≤ M) :
    ∀ p : ℕ, 1 ≤ p →
      (∀ x ∈ Icc a (a + (2 * (p : ℝ)) * Δ), ContDiffAt ℝ 4 f x) →
      (∀ x ∈ Icc a (a + (2 * (p : ℝ)) * Δ), ‖iteratedDeriv 4 f x‖ ≤ M) →
      ‖(∫ x in a..(a + (2 * (p : ℝ)) * Δ), f x) -
        (((Δ / 3 : ℝ) : ℂ) *
          (∑ i ∈ Finset.range (2 * p + 1),
            (if i = 0 ∨ i = 2 * p then (1 : ℂ)
              else if i % 2 = 1 then 4 else 2) *
              f (a + (i : ℝ) * Δ)))‖ ≤
        (p : ℝ) * (4 * M * Δ ^ 5 / 9) := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base =>
      intro hC hder
      simp only [Nat.cast_one, mul_one] at hC hder ⊢
      have hsum : (∑ i ∈ Finset.range (2 * 1 + 1),
          (if i = 0 ∨ i = 2 * 1 then (1 : ℂ)
            else if i % 2 = 1 then 4 else 2) *
            f (a + (i : ℝ) * Δ)) =
          f a + 4 * f (a + Δ) + f (a + 2 * Δ) := by
        norm_num [Finset.sum_range_succ]
      rw [hsum]
      have hsubp : Icc ((a + Δ) - Δ) ((a + Δ) + Δ) ⊆ Icc a (a + 2 * Δ) := by
        have e1 : (a + Δ) - Δ = a := by ring
        have e2 : (a + Δ) + Δ = a + 2 * Δ := by ring
        rw [e1, e2]
      have hpan := simpson_panel_error f (a + Δ) Δ M hΔ hM
        (fun x hx => hC x (hsubp hx)) (fun x hx => hder x (hsubp hx))
      simpa [show (a + Δ) - Δ = a by ring, show (a + Δ) + Δ = a + 2 * Δ by ring]
        using hpan
  | succ p hp ih =>
      intro hC hder
      let L : ℝ := a + 2 * (p : ℝ) * Δ
      let R : ℝ := a + 2 * ((p + 1 : ℕ) : ℝ) * Δ
      let c : ℝ := L + Δ
      have hcast : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
      have hLR : L ≤ R := by
        simp only [L, R]
        rw [hcast]
        nlinarith [hΔ]
      have hsub_pref : Icc a L ⊆ Icc a R := by
        intro x hx
        exact ⟨hx.1, le_trans hx.2 hLR⟩
      have hpref := ih (fun x hx => hC x (hsub_pref hx))
        (fun x hx => hder x (hsub_pref hx))
      have hc_left : c - Δ = L := by simp only [c]; ring
      have hc_right : c + Δ = R := by
        simp only [c, L, R]
        rw [hcast]
        ring
      have hsub_last : Icc (c - Δ) (c + Δ) ⊆ Icc a R := by
        rw [hc_left, hc_right]
        intro x hx
        have haL : a ≤ L := by simp only [L]; nlinarith [hΔ]
        exact ⟨le_trans haL hx.1, hx.2⟩
      have hpan := simpson_panel_error f c Δ M hΔ hM
        (fun x hx => hC x (hsub_last hx))
        (fun x hx => hder x (hsub_last hx))
      have hpann : ‖(∫ x in L..R, f x) -
          ((Δ / 3 : ℝ) : ℂ) * (f L + 4 * f (L + Δ) + f R)‖ ≤
            4 * M * Δ ^ 5 / 9 := by
        have hpanel' : ‖(∫ x in c - Δ..c + Δ, f x) -
            ((Δ / 3 : ℝ) : ℂ) * (f (c - Δ) + 4 * f c + f (c + Δ))‖ ≤
              4 * M * Δ ^ 5 / 9 := hpan
        simpa [hc_left, hc_right, c, show L + Δ = c from rfl] using hpanel'
      have hcontBig : ContinuousOn f (Icc a R) := by
        intro x hx
        exact (hC x hx).continuousAt.continuousWithinAt
      have haL : a ≤ L := by simp only [L]; nlinarith [hΔ]
      have hIntPref : IntervalIntegrable f volume a L :=
        (hcontBig.mono hsub_pref).intervalIntegrable_of_Icc haL
      have hsub_last_Icc : Icc L R ⊆ Icc a R := by
        intro x hx
        exact ⟨le_trans haL hx.1, hx.2⟩
      have hIntLast : IntervalIntegrable f volume L R :=
        (hcontBig.mono hsub_last_Icc).intervalIntegrable_of_Icc hLR
      have hadj : (∫ x in a..L, f x) + (∫ x in L..R, f x) =
          ∫ x in a..R, f x :=
        intervalIntegral.integral_add_adjacent_intervals hIntPref hIntLast
      have hsum_step := simpson_sum_step (fun i : ℕ => f (a + (i : ℝ) * Δ)) p hp
      have hSbig : (∑ i ∈ Finset.range (2 * (p + 1) + 1),
          (if i = 0 ∨ i = 2 * (p + 1) then (1 : ℂ)
            else if i % 2 = 1 then 4 else 2) *
            f (a + (i : ℝ) * Δ)) =
          (∑ i ∈ Finset.range (2 * p + 1),
            (if i = 0 ∨ i = 2 * p then (1 : ℂ)
              else if i % 2 = 1 then 4 else 2) *
              f (a + (i : ℝ) * Δ)) +
            (f L + 4 * f (L + Δ) + f R) := by
        have hLcast : a + ((2 * p : ℕ) : ℝ) * Δ = L := by
          simp only [L]; push_cast; ring
        have h1cast : a + ((2 * p + 1 : ℕ) : ℝ) * Δ = L + Δ := by
          simp only [L]; push_cast; ring
        have h2cast : a + ((2 * p + 2 : ℕ) : ℝ) * Δ = R := by
          simp only [R, L]; push_cast; ring
        simpa only [hLcast, h1cast, h2cast] using hsum_step
      have hRcast : a + (2 * ((p + 1 : ℕ) : ℝ)) * Δ = R := by
        simp only [R]
      calc ‖(∫ x in a..(a + (2 * ((p + 1 : ℕ) : ℝ)) * Δ), f x) -
            (((Δ / 3 : ℝ) : ℂ) *
              (∑ i ∈ Finset.range (2 * (p + 1) + 1),
                (if i = 0 ∨ i = 2 * (p + 1) then (1 : ℂ)
                  else if i % 2 = 1 then 4 else 2) *
                  f (a + (i : ℝ) * Δ)))‖
          = ‖((∫ x in a..L, f x) - (((Δ / 3 : ℝ) : ℂ) *
                (∑ i ∈ Finset.range (2 * p + 1),
                  (if i = 0 ∨ i = 2 * p then (1 : ℂ)
                    else if i % 2 = 1 then 4 else 2) *
                    f (a + (i : ℝ) * Δ)))) +
              ((∫ x in L..R, f x) -
                (((Δ / 3 : ℝ) : ℂ) * (f L + 4 * f (L + Δ) + f R)))‖ := by
            rw [hRcast, hSbig]
            congr 1
            rw [← hadj]
            ring
        _ ≤ ‖(∫ x in a..L, f x) - (((Δ / 3 : ℝ) : ℂ) *
                (∑ i ∈ Finset.range (2 * p + 1),
                  (if i = 0 ∨ i = 2 * p then (1 : ℂ)
                    else if i % 2 = 1 then 4 else 2) *
                    f (a + (i : ℝ) * Δ)))‖ +
              ‖(∫ x in L..R, f x) -
                (((Δ / 3 : ℝ) : ℂ) * (f L + 4 * f (L + Δ) + f R))‖ :=
            norm_add_le _ _
        _ ≤ (p : ℝ) * (4 * M * Δ ^ 5 / 9) + 4 * M * Δ ^ 5 / 9 :=
            add_le_add hpref hpann
        _ = ((p + 1 : ℕ) : ℝ) * (4 * M * Δ ^ 5 / 9) := by
            push_cast
            ring

theorem a2_contDiff_e_neg_mul (δ : ℝ) :
    ContDiff ℝ 4 (fun s : ℝ => e (-(s * δ))) :=
  contDiff_e_neg_mul δ

theorem a2_contDiffAt_const_div_sq (A : ℂ) {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ 4 (fun y : ℝ => A / (y : ℂ) ^ 2) x :=
  contDiffAt_const_div_sq A hx

theorem a2_iteratedDeriv_e_neg_mul (δ : ℝ) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ => e (-(s * δ))) =
      fun s : ℝ => (-2 * π * Complex.I * (δ : ℂ)) ^ k * e (-(s * δ)) :=
  iteratedDeriv_e_neg_mul δ k

theorem a2_iteratedDeriv_const_div_sq (A : ℂ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv k (fun y : ℝ => A / (y : ℂ) ^ 2) x =
      (A * ((-1 : ℂ) ^ k * (Nat.factorial (k + 1) : ℂ))) / (x : ℂ) ^ (k + 2) :=
  iteratedDeriv_const_div_sq_aux A k x hx

theorem a2_simpson_error_bound
    (f : ℝ → ℂ) (a b M : ℝ) (hab : a < b) (hM : 0 ≤ M)
    (m : ℕ) (hm : 1 ≤ m)
    (hC : ∀ x ∈ Icc a b, ContDiffAt ℝ 4 f x)
    (hder : ∀ x ∈ Icc a b, ‖iteratedDeriv 4 f x‖ ≤ M) :
    ‖(∫ x in a..b, f x) -
      ((((b - a) / (3 * ((200 * m : ℕ) : ℝ))) : ℝ) : ℂ) *
        (∑ i ∈ Finset.range (200 * m + 1),
          (if i = 0 ∨ i = 200 * m then (1 : ℂ)
            else if i % 2 = 1 then 4 else 2) *
            f (a + (i : ℝ) * ((b - a) / ((200 * m : ℕ) : ℝ))))‖ ≤
      2 * (b - a) * M * (((b - a) / ((200 * m : ℕ) : ℝ)) ^ 4) / 9 := by
  have hb0 : 0 < b - a := sub_pos.mpr hab
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < ((200 * m : ℕ) : ℝ) := by
    have hN : 0 < 200 * m := Nat.mul_pos (by norm_num) hm
    exact_mod_cast hN
  have hNne : ((200 * m : ℕ) : ℝ) ≠ 0 := ne_of_gt hNpos
  let Δ : ℝ := (b - a) / ((200 * m : ℕ) : ℝ)
  have hΔ : 0 < Δ := div_pos hb0 hNpos
  have h100 : 1 ≤ 100 * m := le_trans (by norm_num) (Nat.mul_le_mul_left 100 hm)
  have hcast2 : 2 * ((100 * m : ℕ) : ℝ) * Δ = b - a := by
    simp only [Δ]
    have h200 : ((200 * m : ℕ) : ℝ) = 200 * (m : ℝ) := by push_cast; ring
    have h100c : ((100 * m : ℕ) : ℝ) = 100 * (m : ℝ) := by push_cast; ring
    rw [h200, h100c]
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm0
    field_simp [hmne]
    ring
  have hb_eq : a + (2 * ((100 * m : ℕ) : ℝ)) * Δ = b := by linarith
  have hCfix : ∀ x ∈ Icc a (a + (2 * ((100 * m : ℕ) : ℝ)) * Δ),
      ContDiffAt ℝ 4 f x := by
    simpa only [hb_eq] using hC
  have hderfix : ∀ x ∈ Icc a (a + (2 * ((100 * m : ℕ) : ℝ)) * Δ),
      ‖iteratedDeriv 4 f x‖ ≤ M := by
    simpa only [hb_eq] using hder
  have hfix := simpson_fixed_panels_aux f a Δ M hΔ hM (100 * m) h100 hCfix hderfix
  rw [hb_eq] at hfix
  have h2p : 2 * (100 * m) = 200 * m := by omega
  have hfix' : ‖(∫ x in a..b, f x) -
      (((Δ / 3 : ℝ) : ℂ) *
        (∑ i ∈ Finset.range (200 * m + 1),
          (if i = 0 ∨ i = 200 * m then (1 : ℂ)
            else if i % 2 = 1 then 4 else 2) *
            f (a + (i : ℝ) * Δ)))‖ ≤
      ((100 * m : ℕ) : ℝ) * (4 * M * Δ ^ 5 / 9) := by
    simpa only [h2p] using hfix
  have hcoef : ((Δ / 3 : ℝ) : ℂ) =
      ((((b - a) / (3 * ((200 * m : ℕ) : ℝ))) : ℝ) : ℂ) := by
    congr 1
    simp only [Δ]
    field_simp [hNne]
  have hstep : ∀ i : ℕ, a + (i : ℝ) * Δ =
      a + (i : ℝ) * ((b - a) / ((200 * m : ℕ) : ℝ)) := by
    intro i; rfl
  have hrhs_eq : ((100 * m : ℕ) : ℝ) * (4 * M * Δ ^ 5 / 9) =
      2 * (b - a) * M * (((b - a) / ((200 * m : ℕ) : ℝ)) ^ 4) / 9 := by
    simp only [Δ]
    have h200 : ((200 * m : ℕ) : ℝ) = 200 * (m : ℝ) := by push_cast; ring
    have h100c : ((100 * m : ℕ) : ℝ) = 100 * (m : ℝ) := by push_cast; ring
    rw [h200, h100c]
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm0
    field_simp [hmne]
    ring
  calc ‖(∫ x in a..b, f x) -
        ((((b - a) / (3 * ((200 * m : ℕ) : ℝ))) : ℝ) : ℂ) *
          (∑ i ∈ Finset.range (200 * m + 1),
            (if i = 0 ∨ i = 200 * m then (1 : ℂ)
              else if i % 2 = 1 then 4 else 2) *
              f (a + (i : ℝ) * ((b - a) / ((200 * m : ℕ) : ℝ))))‖
      = ‖(∫ x in a..b, f x) -
        (((Δ / 3 : ℝ) : ℂ) *
          (∑ i ∈ Finset.range (200 * m + 1),
            (if i = 0 ∨ i = 200 * m then (1 : ℂ)
              else if i % 2 = 1 then 4 else 2) *
              f (a + (i : ℝ) * Δ)))‖ := by
          rw [hcoef]
    _ ≤ ((100 * m : ℕ) : ℝ) * (4 * M * Δ ^ 5 / 9) := hfix'
    _ = 2 * (b - a) * M * (((b - a) / ((200 * m : ℕ) : ℝ)) ^ 4) / 9 := hrhs_eq
