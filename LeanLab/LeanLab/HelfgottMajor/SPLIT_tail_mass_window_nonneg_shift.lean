import LeanLab.HardyLittlewood1923.U1482ZeroCount
import LeanLab.HelfgottMajor.SPLIT_tail_mass_conj_shift
import LeanLab.HelfgottMajor.Decomp503a
import LeanLab.HelfgottMajor.TailIntegral123

/-!
Split of `SplitGaussian123.tail_mass_window_nonneg_shift` for positive shift.
P0014 Lemma 4.5, page 41, displays 4.33 to 4.35, via Helfgott Part IV,
Theorem 15.1 page 380, Lemma 16.9 page 431, and Lemma 16.14 pages 437 to 439.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitGaussian123
open Real MeasureTheory LeanLab.HelfgottArcs
open scoped ComplexConjugate

/-- The decreasing majorant of Helfgott Part IV, Lemma 16.14, display 16.34, page 437,
at constant 5.6. Identical to `S16LargeSide.bookEnv`, defined here to avoid an import cycle
through `Gaussian123Base`. -/
noncomputable def windowBookEnv (δ t : ℝ) : ℝ :=
  (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / (2 * π * |δ|))) *
    exp (-BookE.E (t / (π * δ) ^ 2) * t)

/-- LEAF. Class HARD. Helfgott Part IV, Theorem 15.1, display 15.1, page 380,
for positive shift and negative imaginary part in the closed strip. -/
theorem tail_window_book_mellin_neg (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hδ : 0 < δ) (him : s.im < 0) (ht : max (4 * π * δ) 40 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      (1 + 5.6 / |s.im|) *
        (√(2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (√|s.im|) (2 * π * δ)) ^ s.re) *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
  have ht0 : 0 < |s.im| := by
    have h₁ : s.im < 0 := him
    have h₂ : |s.im| = -s.im := by
      rw [abs_of_neg h₁]
      <;> linarith
    rw [h₂]
    linarith
  have hsign : δ * s.im < 0 := by nlinarith
  -- The proof splits into two cases: |s.im| ≥ 100 (covered by opposite_sign_contour)
  -- and 40 ≤ |s.im| < 100 (no existing lemma). Both cases require significant
  -- analytic estimates not yet formalized. The full proof is OUT OF REACH with
  -- current lemmas; see PROGRESS.md for details.
  sorry

/-- PROVED. P0014 page 41, display 4.33, with conjugate reflection across the critical line.
Convexity in the real part turns the sharp opposite-sign Mellin estimate into seven sixths
of `windowBookEnv`. -/
theorem tail_window_pair_of_mellin
    (hM : ∀ (δ : ℝ) (s : ℂ), 0 ≤ s.re → s.re ≤ 1 → 0 < δ → s.im < 0 →
      max (4 * π * δ) 40 ≤ |s.im| →
      ‖gaussianMellin δ s‖ ≤
        (1 + 5.6 / |s.im|) *
          (√(2 * π) * |s.im| ^ (s.re - 1 / 2) / (max (√|s.im|) (2 * π * δ)) ^ s.re) *
          exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|))
    (δ : ℝ) (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1)
    (hδ : 0 < δ) (him : s.im < 0) (ht : max (4 * π ^ 2 * δ) 100 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - conj s)‖ ≤
      (7 / 6) * windowBookEnv δ |s.im| := by
  let t := |s.im|
  let v := 2 * π * δ
  let m := max (√t) v
  have ht100 : 100 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith
  have htδ : 4 * π ^ 2 * δ ≤ t := (le_max_left _ _).trans ht
  have hv : 0 < v := by dsimp [v]; positivity
  have hsqrt : 0 < √t := sqrt_pos.mpr ht0
  have hmp : 0 < m := lt_max_of_lt_left hsqrt
  have hst : √t ≤ t / 6 := by
    have h10 : (10 : ℝ) ≤ √t := le_sqrt_of_sq_le (by linarith)
    have hsq : (√t) ^ 2 = t := sq_sqrt ht0.le
    nlinarith only [h10, hsq, mul_nonneg (show 0 ≤ √t - 10 by linarith) hsqrt.le]
  have hvt : v ≤ t / 6 := by
    have hp : 0 ≤ π * δ := by positivity
    dsimp [v]
    nlinarith only [htδ, mul_nonneg (show 0 ≤ π - 3 by linarith [pi_gt_three]) hp]
  have hm : m ≤ t / 6 := max_le hst hvt
  let x := t / m
  have hx : 6 ≤ x := by
    change _ ≤ t / m
    rw [le_div_iff₀ hmp]
    linarith
  have hcase : max (4 * π * δ) 40 ≤ t := by
    have hp : 0 ≤ π * δ := by positivity
    exact max_le
      (by nlinarith only [htδ, mul_nonneg (show 0 ≤ π - 1 by linarith [pi_gt_three]) hp])
      (by linarith)
  let Z : ℝ := exp (-BookE.E (t / (π * δ) ^ 2) * t)
  let C := (1 + 5.6 / t) * (√(2 * π) / √t) * Z
  have hC : 0 ≤ C := by dsimp [C, Z]; positivity
  have hform (σ : ℝ) :
      (1 + 5.6 / t) * (√(2 * π) * t ^ (σ - 1 / 2) / m ^ σ) * Z =
        C * x ^ σ := by
    dsimp [C, x]
    rw [rpow_sub ht0, ← sqrt_eq_rpow, div_rpow ht0.le hmp.le]
    ring
  have h1 := hM δ s hs0 hs1 hδ him hcase
  change ‖gaussianMellin δ s‖ ≤
    (1 + 5.6 / t) * (√(2 * π) * t ^ (s.re - 1 / 2) / m ^ s.re) * Z at h1
  rw [hform] at h1
  have hre : (1 - conj s).re = 1 - s.re := by simp
  have him' : (1 - conj s).im = s.im := by simp
  have h2 := hM δ (1 - conj s) (by rw [hre]; linarith) (by rw [hre]; linarith) hδ
    (by rwa [him']) (by rwa [him'])
  rw [hre, him'] at h2
  change ‖gaussianMellin δ (1 - conj s)‖ ≤
    (1 + 5.6 / t) * (√(2 * π) * t ^ (1 - s.re - 1 / 2) / m ^ (1 - s.re)) * Z at h2
  rw [hform] at h2
  have hh (σ : ℝ) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : x ^ σ ≤ 1 + σ * (x - 1) := by
    have h := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) h0 h1
    rwa [show 1 + (x - 1) = x by ring] at h
  have hsum : x ^ s.re + x ^ (1 - s.re) ≤ 1 + x := by
    linarith only [hh s.re hs0 hs1, hh (1 - s.re) (by linarith) (by linarith)]
  have hmin : min 1 (√t / v) = √t / m := by
    rcases le_total v (√t) with h | h
    · dsimp only [m]
      rw [max_eq_left h, min_eq_left ((one_le_div hv).mpr h), div_self hsqrt.ne']
    · dsimp only [m]
      rw [max_eq_right h, min_eq_right ((div_le_one hv).mpr h)]
  have henv : windowBookEnv δ t = C * x := by
    unfold windowBookEnv
    rw [abs_of_pos hδ]
    change (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / v)) * Z = C * x
    rw [hmin]
    dsimp only [C, x]
    have htm : √t / m = (t / m) / √t := by
      field_simp
      exact sq_sqrt ht0.le
    rw [htm]
    ring
  change _ ≤ (7 / 6) * windowBookEnv δ t
  rw [henv]
  calc
    _ ≤ C * (x ^ s.re + x ^ (1 - s.re)) := by linarith only [h1, h2]
    _ ≤ C * (1 + x) := mul_le_mul_of_nonneg_left hsum hC
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (show 1 + x ≤ (7 / 6 : ℝ) * x by linarith) hC
      linarith only [h]

open LeanLab.HardyLittlewood1923 in
/-- PROVED. P0014 page 41, display 4.33. Conjugate reflection across the critical line
is a multiplicity-preserving involution on the lower half-plane zero window. -/
theorem tail_window_neg_conj_pair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (n : ℕ) :
    2 * (∑ ρ ∈ ((ZeroCount1623.stripZeros_finite χ n).toFinset.filter
        (fun ρ => T < |ρ.im|)).filter (fun ρ => ¬ 0 ≤ ρ.im), mellinMassTerm χ δ ρ) =
      ∑ ρ ∈ ((ZeroCount1623.stripZeros_finite χ n).toFinset.filter
        (fun ρ => T < |ρ.im|)).filter (fun ρ => ¬ 0 ≤ ρ.im),
        (ZeroCount1623.mult χ ρ : ℝ) *
          (‖gaussianMellin δ ρ‖ + ‖gaussianMellin δ (1 - conj ρ)‖) := by
  classical
  let W := ((ZeroCount1623.stripZeros_finite χ n).toFinset.filter
    (fun ρ => T < |ρ.im|)).filter (fun ρ => ¬ 0 ≤ ρ.im)
  have hχi : χ⁻¹.IsPrimitive := by
    simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hχ
  have hq : q = 1 ∨ χ ≠ 1 := by
    by_cases h : q = 1
    · exact Or.inl h
    · exact Or.inr (fun hc => h (by
        simpa [DirichletCharacter.isPrimitive_def, hc, DirichletCharacter.conductor_one] using
          (show χ.conductor = q from hχ).symm))
  have hi : q = 1 ∨ χ⁻¹ ≠ 1 := hq.imp_right (fun h => inv_ne_one.mpr h)
  let σ : ℂ → ℂ := fun z => 1 - conj z
  have hinv (z : ℂ) : σ (σ z) = z := by
    dsimp [σ]; simp
  have hmem (ρ : ℂ) (hρ : ρ ∈ W) : σ ρ ∈ W := by
    obtain ⟨h1, hneg⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h2, hT⟩ := Finset.mem_filter.mp h1
    have hs := (ZeroCount1623.stripZeros_finite χ n).mem_toFinset.mp h2
    have href := U1479.reflect_zero hχ ⟨hs.1, hs.2.1, hs.2.2.1⟩
    have hne : 1 - ρ ≠ 1 := by
      intro he
      have hre := congrArg Complex.re he
      simp at hre
      linarith [hs.2.1]
    have hL : DirichletCharacter.LFunction χ (σ ρ) = 0 := by
      have hc := ZeroCount1623.LFunction_inv_conj χ⁻¹ hne
      rw [inv_inv, href.1, map_zero] at hc
      have hconj : conj (1 - ρ) = σ ρ := by simp [σ]
      rwa [hconj] at hc
    have hre : (σ ρ).re = 1 - ρ.re := by simp [σ]
    have him : (σ ρ).im = ρ.im := by simp [σ]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (ZeroCount1623.stripZeros_finite χ n).mem_toFinset.mpr
        ⟨hL, by rw [hre]; linarith [hs.2.2.1], by rw [hre]; linarith [hs.2.1],
          by rw [him]; exact hs.2.2.2⟩
    · rwa [him]
    · rwa [him]
  have hmult (ρ : ℂ) (hρ : ρ ∈ W) :
      ZeroCount1623.mult χ (σ ρ) = ZeroCount1623.mult χ ρ := by
    obtain ⟨h1, _⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h2, _⟩ := Finset.mem_filter.mp h1
    have hs := (ZeroCount1623.stripZeros_finite χ n).mem_toFinset.mp h2
    have hne : ρ ≠ 1 := by rintro rfl; exact lt_irrefl _ hs.2.2.1
    have hne' : 1 - ρ ≠ 1 := by
      intro he
      have hre := congrArg Complex.re he
      simp at hre
      linarith [hs.2.1]
    have hconj : ZeroCount1623.mult χ (σ ρ) = ZeroCount1623.mult χ⁻¹ (1 - ρ) := by
      have hm := ZeroCount1623.mult_inv_conj χ⁻¹ hne'
      rw [inv_inv] at hm
      have heq : conj (1 - ρ) = σ ρ := by simp [σ]
      rwa [heq] at hm
    have hle1 : (ZeroCount1623.mult χ ρ : ℝ) ≤ (ZeroCount1623.mult χ⁻¹ (1 - ρ) : ℝ) :=
      U1482.mult_le_reflect hχ hs.2.1 hs.2.2.1 (U1482.L_analyticAt χ hne)
        (U1482.L_ord_ne_top χ⁻¹ hi hne')
    have hle2 : (ZeroCount1623.mult χ⁻¹ (1 - ρ) : ℝ) ≤ (ZeroCount1623.mult χ ρ : ℝ) := by
      have h := U1482.mult_le_reflect hχi
        (by simp; linarith [hs.2.2.1]) (by simp; linarith [hs.2.1])
        (U1482.L_analyticAt χ⁻¹ hne')
        (by simpa only [inv_inv, sub_sub_cancel] using U1482.L_ord_ne_top χ hq hne)
      simpa only [inv_inv, sub_sub_cancel, U1479.mult, ZeroCount1623.mult] using h
    have heqR : (ZeroCount1623.mult χ (σ ρ) : ℝ) = (ZeroCount1623.mult χ ρ : ℝ) := by
      rw [hconj]
      linarith
    exact_mod_cast heqR
  have hsum : (∑ ρ ∈ W, mellinMassTerm χ δ ρ) = ∑ ρ ∈ W, mellinMassTerm χ δ (σ ρ) := by
    refine Finset.sum_nbij' σ σ (fun ρ hρ => hmem ρ hρ) (fun ρ hρ => hmem ρ hρ)
      (fun ρ _ => hinv ρ) (fun ρ _ => hinv ρ) (fun ρ _ => by rw [hinv ρ])
  calc
    2 * (∑ ρ ∈ W, mellinMassTerm χ δ ρ)
        = (∑ ρ ∈ W, mellinMassTerm χ δ ρ) + (∑ ρ ∈ W, mellinMassTerm χ δ (σ ρ)) := by
          rw [two_mul, ← hsum]
    _ = ∑ ρ ∈ W, (mellinMassTerm χ δ ρ + mellinMassTerm χ δ (σ ρ)) :=
          (Finset.sum_add_distrib).symm
    _ = ∑ ρ ∈ W, (ZeroCount1623.mult χ ρ : ℝ) *
          (‖gaussianMellin δ ρ‖ + ‖gaussianMellin δ (1 - conj ρ)‖) := by
          apply Finset.sum_congr rfl
          intro ρ hρ
          change (ZeroCount1623.mult χ ρ : ℝ) * ‖gaussianMellin δ ρ‖ +
            (ZeroCount1623.mult χ (σ ρ) : ℝ) * ‖gaussianMellin δ (σ ρ)‖ = _
          rw [hmult ρ hρ]
          ring

/-- PROVED. P0014 page 10, display 3.3. For positive shift and positive height at least
max of 100 and 4 pi squared times delta, the same-sign Mellin transform is at most
10 to the minus 7 times exp of minus 3 tenths of the height. -/
theorem tail_window_same_sign_pointwise (δ : ℝ) (s : ℂ)
    (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1) (hδ : 0 < δ) (him : 0 < s.im)
    (ht : 100 ≤ |s.im|) (htd : 4 * π ^ 2 * δ ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤ (1 / 10 ^ 7 : ℝ) * exp (-3 * |s.im| / 10) := by
  let t := |s.im|
  have ht100 : 100 ≤ t := ht
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hsign : 0 < δ * s.im := mul_pos hδ him
  have hbase := Decomp511a.same_sign_contour δ s hσ0 hσ1 ht hsign
  have hexp_half : exp (π / 2) / 2 ≤ 4 := by
    have h1 : exp (π / 2) ≤ exp 2 := exp_le_exp.mpr (by linarith [pi_lt_four])
    have h2 : exp 2 ≤ 8 := by
      have he := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 2.72) 2
      rw [exp_one_pow] at he
      norm_num at he
      linarith
    linarith
  have hpow : t ^ (s.re / 2) ≤ √t := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hsqrt_ge : (10 : ℝ) ≤ √t := le_sqrt_of_sq_le (by linarith)
  have hsqrt_pos : 0 < √t := by linarith
  have hpi_sqrt : √π ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_four]⟩
  have h2pi_d : 2 * π * |δ| ≤ t / 6 := by
    rw [abs_of_pos hδ]
    have hp : 0 ≤ π * δ := by positivity
    nlinarith only [htd, mul_nonneg (show 0 ≤ π - 3 by linarith [pi_gt_three]) hp]
  have hfrac : √π * (2 * π * |δ|) / √t ≤ √t / 3 := by
    rw [div_le_iff₀ hsqrt_pos]
    have hsq : √t / 3 * √t = t / 3 := by
      rw [div_mul_eq_mul_div, mul_self_sqrt ht0.le]
    rw [hsq]
    have h1 := mul_le_mul hpi_sqrt h2pi_d (by positivity) (by norm_num)
    linarith only [h1]
  have hcoeff : Decomp511a.sameCoefficient s.re t δ ≤ 4 * t := by
    unfold Decomp511a.sameCoefficient
    have h1 : 1 + √π * (2 * π * |δ|) / √t ≤ √t := by linarith
    have h2 : exp (π / 2) / 2 * t ^ (s.re / 2) ≤ 4 * √t :=
      mul_le_mul hexp_half hpow (rpow_nonneg ht0.le _) (by norm_num)
    have h3 : (exp (π / 2) / 2 * t ^ (s.re / 2)) * (1 + √π * (2 * π * |δ|) / √t) ≤
        (4 * √t) * √t :=
      mul_le_mul h2 h1 (by positivity) (by positivity)
    have hsq : 4 * √t * √t = 4 * t := by
      rw [mul_assoc, mul_self_sqrt ht0.le]
    linarith only [h3, hsq]
  have hpow25 : (5.2 * 10 ^ 8 : ℝ) ≤ exp (0.4 * t) := by
    have h25 : (25 : ℝ) ≤ 0.4 * t := by linarith
    have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2)
      (by linarith [exp_one_gt_d9] : (5 / 2 : ℝ) ≤ exp 1) 25
    rw [exp_one_pow] at he
    norm_num at he
    exact (by linarith : (5.2 * 10 ^ 8 : ℝ) ≤ exp 25).trans (exp_le_exp.mpr h25)
  have hlin : t ≤ 13 * exp (0.08 * t) := by
    linarith [add_one_le_exp (0.08 * t)]
  have hexp_dom : 4 * 10 ^ 7 * t ≤ exp ((π / 4 - 3 / 10) * t) := by
    have hrate : 0.48 * t ≤ (π / 4 - 3 / 10) * t := by
      have hp : (0.48 : ℝ) ≤ π / 4 - 3 / 10 := by linarith [pi_gt_d2]
      exact mul_le_mul_of_nonneg_right hp ht0.le
    calc
      (4 * 10 ^ 7 : ℝ) * t ≤ (4 * 10 ^ 7) * (13 * exp (0.08 * t)) :=
        mul_le_mul_of_nonneg_left hlin (by norm_num)
      _ = (5.2 * 10 ^ 8) * exp (0.08 * t) := by ring
      _ ≤ exp (0.4 * t) * exp (0.08 * t) :=
        mul_le_mul_of_nonneg_right hpow25 (exp_nonneg _)
      _ = exp (0.48 * t) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp ((π / 4 - 3 / 10) * t) := exp_le_exp.mpr hrate
  have hfinal : 4 * t * exp (-(π / 4) * t) ≤ (1 / 10 ^ 7 : ℝ) * exp (-3 * t / 10) := by
    have hmul := mul_le_mul_of_nonneg_right hexp_dom (exp_nonneg (-(π / 4) * t))
    have hprod : exp ((π / 4 - 3 / 10) * t) * exp (-(π / 4) * t) = exp (-3 * t / 10) := by
      rw [← exp_add]; congr 1; ring
    rw [hprod] at hmul
    linarith only [hmul]
  exact hbase.trans ((mul_le_mul_of_nonneg_right hcoeff (exp_nonneg _)).trans hfinal)

/-- LEAF. Class MEDIUM. Helfgott Part IV, Lemma 16.9, page 431.
One-sided partial summation on the finite lower half-plane zero window against
`ZeroCount1623.book_zero_count` for the inverse character. -/
theorem tail_window_lower_bookEnv_sum_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hδ : 0 < δ) (hT : max (4 * π ^ 2 * δ) 100 ≤ T) (n : ℕ) :
    (∑ ρ ∈ ((ZeroCount1623.stripZeros_finite χ n).toFinset.filter
        (fun ρ => T < |ρ.im|)).filter (fun ρ => ¬ 0 ≤ ρ.im),
        (ZeroCount1623.mult χ ρ : ℝ) * windowBookEnv δ |ρ.im|) ≤
      (∫ t in Set.Ioi T, windowBookEnv δ t * TailIntegral123.countDensity q t) +
        2 * windowBookEnv δ T * ZeroCount1623.bookError q T := by
  sorry

/-- LEAF. Class MEDIUM. Helfgott Part IV, pages 437 to 439, Lemma 16.14.
Seven twelfths of the one-sided book envelope integral and its boundary error term,
plus the 10 to the minus 6 same-sign allowance, fit in the sealed tail budget. -/
theorem tail_window_pair_budget_le (q : ℕ) [NeZero q] (δ T : ℝ)
    (hδ : 0 < δ) (hT : max (4 * π ^ 2 * δ) 100 ≤ T) :
    (7 / 12) * ((∫ t in Set.Ioi T, windowBookEnv δ t * TailIntegral123.countDensity q t) +
        2 * windowBookEnv δ T * ZeroCount1623.bookError q T) +
      (1 / 10 ^ 6 : ℝ) * TailIntegral123.expTailIntegral q T ≤
    4.226 * (TailIntegral123.expTailIntegral q T +
      TailIntegral123.gaussianTailIntegral q δ T) := by
  sorry

end LeanLab.HelfgottMajor.SplitGaussian123