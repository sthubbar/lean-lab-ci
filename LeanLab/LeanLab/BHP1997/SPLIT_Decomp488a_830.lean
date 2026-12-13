/-
P0069 page 22, Lemma 7. CODEX task830.
Ramachandra 1974, pages 81 to 86, supplies the primitive character route.
The change of level uses a divisor sum that preserves the fourth power.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.MeanValue132
import LeanLab.BHP1997.HybridWindow605
import LeanLab.BHP1997.EnergyLogC165
import LeanLab.BHP1997.Decomp530a
import LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles
import LeanLab.PNTPort.ExplicitPsi1.CharRect1122
import LeanLab.PNTPort.ZetaZeros.Digamma2
import Mathlib.Analysis.Complex.Liouville

namespace LeanLab.BHP1997.SplitDecomp488a830

open Classical Complex Finset MeasureTheory Filter Topology
open LeanLab.BHP1997.Gallagher605
open scoped RealInnerProductSpace

/-- Ramachandra 1974 page 84, Lemma 3, convergence of the right vertical
Gamma integral after two recurrences. -/
theorem gamma_vertical_integrable_two : VerticalIntegrable Gamma 2 := by
  let z (v : ℝ) : ℂ := 2 + (v : ℂ) * I
  have hzre (v : ℝ) : (z v).re = 2 := by simp [z]
  have hzim (v : ℝ) : (z v).im = v := by simp [z]
  have hcont : Continuous (fun v : ℝ => Gamma (z v)) := by
    have hz : Continuous z := by dsimp [z]; fun_prop
    refine continuous_iff_continuousAt.mpr (fun v => ?_)
    exact ((hasDerivAt_Gamma_of_re_pos (by rw [hzre]; norm_num)).continuousAt.comp
      hz.continuousAt)
  have hnorm (v : ℝ) : ‖Gamma (z v)‖ ≤ 6 * (1 + v ^ 2)⁻¹ := by
    have hz0 : z v ≠ 0 := ne_zero_of_re_pos (by rw [hzre]; norm_num)
    have hz1 : z v + 1 ≠ 0 := ne_zero_of_re_pos (by norm_num [hzre])
    have hnorm0 : ‖z v‖ ^ 2 = 4 + v ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hzre, hzim]
      ring
    have hnorm1 : ‖z v + 1‖ ^ 2 = 9 + v ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, add_zero, hzre, hzim]
      ring
    have hab : ‖z v‖ ≤ ‖z v + 1‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      linarith
    have hden : 1 + v ^ 2 ≤ ‖z v‖ * ‖z v + 1‖ := by
      calc
        _ ≤ ‖z v‖ ^ 2 := by linarith
        _ ≤ _ := by rw [pow_two]; gcongr
    have hG4 : ‖Gamma (z v + 1 + 1)‖ ≤ 6 := by
      have h := Decomp560a.norm_Gamma_le_real (s := z v + 1 + 1) (by norm_num [hzre])
      have h4 : Real.Gamma 4 = 6 := by
        calc
          _ = Real.Gamma ((↑(3 : ℕ) : ℝ) + 1) := congrArg Real.Gamma (by norm_num)
          _ = (Nat.factorial 3 : ℝ) := Real.Gamma_nat_eq_factorial 3
          _ = _ := by norm_num [Nat.factorial]
      simpa only [add_re, one_re, hzre, show (2 : ℝ) + 1 + 1 = 4 by norm_num, h4] using h
    rw [Gamma_add_one _ hz1, Gamma_add_one _ hz0, norm_mul, norm_mul] at hG4
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ ‖Gamma (z v)‖ * (‖z v‖ * ‖z v + 1‖) :=
        mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ ≤ 6 := by simpa only [mul_left_comm, mul_comm, mul_assoc] using hG4
  change Integrable (fun v : ℝ => Gamma (z v))
  exact
    (integrable_inv_one_add_sq.const_mul 6).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall hnorm)

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, exponential smoothing.
Invert the Gamma transform on the right line of real part two. Class EASY. -/
theorem leaf_exponential_mellin {y : ℝ} (hy : 0 < y) :
    mellinInv 2 Gamma y = (Real.exp (-y) : ℂ) := by
  let f (x : ℝ) : ℂ := (Real.exp (-x) : ℂ)
  let z (v : ℝ) : ℂ := 2 + (v : ℂ) * I
  have hzre (v : ℝ) : (z v).re = 2 := by simp [z]
  have hint : Integrable (fun v : ℝ => Gamma (z v)) := gamma_vertical_integrable_two
  have hM : MellinConvergent f (2 : ℂ) := by
    simpa [MellinConvergent, f, smul_eq_mul, mul_comm] using
      (Complex.GammaIntegral_convergent (s := (2 : ℂ)) (by norm_num))
  have heq (v : ℝ) : mellin f (z v) = Gamma (z v) := by
    rw [Gamma_eq_integral (by rw [hzre]; norm_num), GammaIntegral_eq_mellin]
  have hv : VerticalIntegrable (mellin f) 2 := by
    change Integrable (fun v : ℝ => mellin f (z v))
    simpa only [heq] using hint
  calc
    mellinInv 2 Gamma y = mellinInv 2 (mellin f) y := by
      unfold mellinInv
      apply congrArg (fun w : ℂ => (1 / (2 * Real.pi)) • w)
      apply integral_congr_ae
      filter_upwards [] with v
      change (y : ℂ) ^ (-z v) • Gamma (z v) = (y : ℂ) ^ (-z v) • mellin f (z v)
      rw [heq]
    _ = _ := mellinInv_mellin_eq 2 f hy hM hv (by dsimp [f]; fun_prop)

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, right of absolute convergence.
The coefficients of the square are the character times the divisor count.
Class EASY. -/
theorem leaf_square_dirichlet_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ => χ n * (n.divisors.card : ℂ)) s (χ.LFunction s ^ 2) := by
  have hsum := (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
  rw [pow_two, χ.LFunction_eq_LSeries hs]
  have heq : LSeries.convolution (fun n : ℕ => χ n) (fun n : ℕ => χ n) =
      (fun n : ℕ => χ n * (n.divisors.card : ℂ)) := by
    funext n
    rw [LSeries.convolution_def]
    calc
      _ = ∑ _p ∈ n.divisorsAntidiagonal, χ n := by
        apply sum_congr rfl
        intro p hp
        rw [← map_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
      _ = _ := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ _ => χ n), sum_const, nsmul_eq_mul, mul_comm]
  rw [← heq]
  exact hsum.convolution hsum

/-- LEAF. Ramachandra 1974 page 83, Lemma 1, first display.
Gallagher 1970 page 331 gives the stronger coefficient weights.
Translation of the time interval changes only the phases. Class EASY. -/
theorem leaf_hybrid_mean_value (q N : ℕ) [NeZero q] (a : ℕ → ℂ)
    (u : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    (∑ χ : DirichletCharacter ℂ q,
      ∫ t in (u - T)..(u + T), ‖characterPolynomial χ a N t‖ ^ 2) ≤
      (2 * Real.pi ^ 3) * ∑ n ∈ Icc 1 N, ((q : ℝ) * T + n) * ‖a n‖ ^ 2 := by
  let b (n : ℕ) : ℂ := a n * exp (-((Real.log n * u : ℝ) : ℂ) * I)
  have hshift (χ : DirichletCharacter ℂ q) (t : ℝ) :
      characterPolynomial χ a N (t + u) = characterPolynomial χ b N t := by
    unfold characterPolynomial
    apply sum_congr rfl
    intro n _
    have he : -((Real.log n * (t + u) : ℝ) : ℂ) * I =
        -((Real.log n * u : ℝ) : ℂ) * I + -((Real.log n * t : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [he, exp_add]
    dsimp [b]
    ring
  have hnorm (n : ℕ) : ‖b n‖ = ‖a n‖ := by
    simp only [b, norm_mul, norm_exp, mul_re, neg_re, ofReal_re, I_re, mul_zero,
      neg_im, ofReal_im, neg_zero, zero_mul, sub_zero, Real.exp_zero, mul_one]
  have hint (χ : DirichletCharacter ℂ q) :
      (∫ t in (u - T)..(u + T), ‖characterPolynomial χ a N t‖ ^ 2) =
        ∫ t in (-T)..T, ‖characterPolynomial χ b N t‖ ^ 2 := by
    simpa only [hshift, sub_eq_add_neg, add_comm u] using
      (intervalIntegral.integral_comp_add_right (a := -T) (b := T)
        (f := fun t => ‖characterPolynomial χ a N t‖ ^ 2) u).symm
  simpa only [hint, hnorm] using Decomp513a.fixed_modulus_hybrid_mean_value q N b hT

/-- Ramachandra 1974 page 84, passage from an integral to one sample.
Use a unit time interval and the derivative of the squared norm. -/
theorem sample_energy_le (f g : ℝ → ℂ) (hg : Continuous g)
    (hderiv : ∀ t, HasDerivAt f (g t) t) (t : ℝ) :
    ‖f t‖ ^ 2 ≤ 2 * ∫ u in t..(t + 1), (‖f u‖ ^ 2 + ‖g u‖ ^ 2) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun u => (hderiv u).continuousAt)
  let E (u : ℝ) := ‖f u‖ ^ 2 + ‖g u‖ ^ 2
  let D (u : ℝ) := -(2 * inner ℝ (f u) (g u))
  have hE : Continuous E := (hf.norm.pow 2).add (hg.norm.pow 2)
  have hE0 (u : ℝ) : 0 ≤ E u := by dsimp [E]; positivity
  have hD : Continuous D := by dsimp [D]; fun_prop
  have hDE (u : ℝ) : D u ≤ E u := by
    have hinner := (neg_le_abs (inner ℝ (f u) (g u))).trans (abs_real_inner_le_norm (f u) (g u))
    change -(2 * inner ℝ (f u) (g u)) ≤ ‖f u‖ ^ 2 + ‖g u‖ ^ 2
    nlinarith [sq_nonneg (‖f u‖ - ‖g u‖)]
  let A := ∫ u in t..(t + 1), E u
  have hpoint (u : ℝ) (hu : u ∈ Set.Icc t (t + 1)) : ‖f t‖ ^ 2 ≤ E u + A := by
    have hFTC : (∫ v in t..u, D v) = -(‖f u‖ ^ 2) - -(‖f t‖ ^ 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ => (hderiv v).norm_sq.neg) (hD.intervalIntegrable _ _)
    have hfirst := intervalIntegral.integral_mono_on (μ := volume) hu.1
      (hD.intervalIntegrable t u) (hE.intervalIntegrable t u) (fun v _ => hDE v)
    have hsecond := intervalIntegral.integral_mono_interval (μ := volume) (le_refl t) hu.1 hu.2
      (Filter.Eventually.of_forall hE0) (hE.intervalIntegrable t (t + 1))
    change (∫ v in t..u, E v) ≤ A at hsecond
    rw [hFTC] at hfirst
    have he : ‖f u‖ ^ 2 ≤ E u := le_add_of_nonneg_right (sq_nonneg _)
    linarith
  have h := intervalIntegral.integral_mono_on (by linarith : t ≤ t + 1)
    (continuous_const.intervalIntegrable t (t + 1) :
      IntervalIntegrable (fun _ : ℝ => ‖f t‖ ^ 2) volume t (t + 1))
    ((hE.add continuous_const).intervalIntegrable t (t + 1)) hpoint
  change (∫ u in t..(t + 1), ‖f t‖ ^ 2) ≤ ∫ u in t..(t + 1), (E u + A) at h
  rw [intervalIntegral.integral_add (hE.intervalIntegrable t (t + 1))
    (continuous_const.intervalIntegrable t (t + 1))] at h
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at h
  change ‖f t‖ ^ 2 ≤ 2 * A
  change ‖f t‖ ^ 2 ≤ A + A at h
  linarith

/-- LEAF. Ramachandra 1974 pages 83 and 84, Lemma 2, sampling step.
One unit interval per sample fits within the enlarged height range.
Class EASY. -/
theorem leaf_well_spaced_energy (f g : ℝ → ℂ) (hg : Continuous g)
    (hderiv : ∀ t, HasDerivAt f (g t) t) (S : Finset ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hspace : (↑S : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|))
    (hheight : ∀ t ∈ S, |t| ≤ T) :
    ∑ t ∈ S, ‖f t‖ ^ 2 ≤ 2 * ∫ u in (-(T + 1))..(T + 1), (‖f u‖ ^ 2 + ‖g u‖ ^ 2) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun u => (hderiv u).continuousAt)
  let E (u : ℝ) := ‖f u‖ ^ 2 + ‖g u‖ ^ 2
  have hE : Continuous E := (hf.norm.pow 2).add (hg.norm.pow 2)
  have hE0 (u : ℝ) : 0 ≤ E u := by dsimp [E]; positivity
  let J (t : ℝ) := Set.Ioc t (t + 1)
  have hJ (t : ℝ) : MeasurableSet (J t) := measurableSet_Ioc
  have hdisj : (↑S : Set ℝ).PairwiseDisjoint J := by
    intro t ht u hu hne
    have h : 1 ≤ |t - u| := hspace ht hu hne
    rcases le_total t u with htu | hut
    · rw [abs_of_nonpos (sub_nonpos.mpr htu)] at h
      exact Set.Ioc_disjoint_Ioc_of_le (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr hut)] at h
      exact (Set.Ioc_disjoint_Ioc_of_le (by linarith : u + 1 ≤ t)).symm
  have hsub : (⋃ t ∈ S, J t) ⊆ Set.Ioc (-(T + 1)) (T + 1) := by
    intro v hv
    simp only [Set.mem_iUnion] at hv
    obtain ⟨t, ht, hv⟩ := hv
    have h := abs_le.mp (hheight t ht)
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  calc
    _ ≤ ∑ t ∈ S, 2 * ∫ u in t..(t + 1), E u :=
      sum_le_sum (fun t _ => sample_energy_le f g hg hderiv t)
    _ = 2 * ∫ u in ⋃ t ∈ S, J t, E u := by
      have hconvert (t : ℝ) : (∫ u in t..(t + 1), E u) = ∫ u in J t, E u :=
        intervalIntegral.integral_of_le (by linarith)
      simp only [hconvert]
      rw [← mul_sum, integral_biUnion_finset S (fun t _ => hJ t) hdisj
        (fun t _ => hE.integrableOn_Ioc)]
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le (by linarith : -(T + 1) ≤ T + 1)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact setIntegral_mono_set hE.integrableOn_Ioc (Filter.Eventually.of_forall hE0) hsub.eventuallyLE

/-- Ramachandra 1974 page 84, vertical sampling of Lemma 1.
The derivative multiplies each coefficient by minus i times log n. -/
theorem characterPolynomial_hasDerivAt {q : ℕ} (χ : DirichletCharacter ℂ q)
    (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    HasDerivAt (characterPolynomial χ a N)
      (characterPolynomial χ (fun n => (-((Real.log n : ℝ) : ℂ) * I) * a n) N t) t := by
  unfold characterPolynomial
  apply HasDerivAt.fun_sum
  intro n _
  let k : ℂ := -((Real.log n : ℝ) : ℂ) * I
  have hcast : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa using! (hasDerivAt_id (x := t)).ofReal_comp
  have hphase (u : ℝ) : k * (u : ℂ) = -((Real.log n * u : ℝ) : ℂ) * I := by
    dsimp [k]
    push_cast
    ring
  have hd := ((hcast.const_mul k).cexp.const_mul (a n * χ n))
  have hfun : (fun u : ℝ => a n * χ n * exp (k * (u : ℂ))) =
      (fun u : ℝ => a n * χ n * exp (-((Real.log n * u : ℝ) : ℂ) * I)) := by
    funext u
    rw [hphase]
  rw [hfun] at hd
  convert hd using 1
  rw [hphase]
  dsimp [k]
  ring

/-- LEAF. Ramachandra 1974 pages 83 and 84, Lemma 2 on a vertical line.
The arbitrary coefficient weights of Gallagher's estimate preserve the
length gain in a dyadic block. Class MEDIUM. -/
theorem leaf_sampled_hybrid_mean_value (q N : ℕ) [NeZero q] (a : ℕ → ℂ)
    (S : DirichletCharacter ℂ q → Finset ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hspace : ∀ χ, (↑(S χ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|))
    (hheight : ∀ χ t, t ∈ S χ → |t| ≤ T) :
    (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, ‖characterPolynomial χ a N t‖ ^ 2) ≤
      (4 * Real.pi ^ 3) * ∑ n ∈ Icc 1 N,
        ((q : ℝ) * (T + 1) + n) * (1 + Real.log n ^ 2) * ‖a n‖ ^ 2 := by
  let b (n : ℕ) : ℂ := (-((Real.log n : ℝ) : ℂ) * I) * a n
  let E (c : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t : ℝ) := ‖characterPolynomial χ c N t‖ ^ 2
  have hE (c : ℕ → ℂ) (χ : DirichletCharacter ℂ q) : Continuous (E c χ) := by
    dsimp [E, characterPolynomial]
    fun_prop
  have hχ (χ : DirichletCharacter ℂ q) :
      (∑ t ∈ S χ, E a χ t) ≤ 2 * ((∫ t in (-(T + 1))..(T + 1), E a χ t) +
        (∫ t in (-(T + 1))..(T + 1), E b χ t)) := by
    rw [← intervalIntegral.integral_add ((hE a χ).intervalIntegrable _ _)
      ((hE b χ).intervalIntegrable _ _)]
    exact leaf_well_spaced_energy _ _ (by unfold characterPolynomial; fun_prop)
      (characterPolynomial_hasDerivAt χ a N) (S χ) hT (hspace χ) (hheight χ)
  have hbound (c : ℕ → ℂ) :
      (∑ χ : DirichletCharacter ℂ q, ∫ t in (-(T + 1))..(T + 1), E c χ t) ≤
        (2 * Real.pi ^ 3) * ∑ n ∈ Icc 1 N, ((q : ℝ) * (T + 1) + n) * ‖c n‖ ^ 2 :=
    Decomp513a.fixed_modulus_hybrid_mean_value q N c (by linarith)
  have hb (n : ℕ) : ‖b n‖ ^ 2 = Real.log n ^ 2 * ‖a n‖ ^ 2 := by
    simp only [b, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      mul_one, mul_pow, sq_abs]
  change (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, E a χ t) ≤ _
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, 2 * ((∫ t in (-(T + 1))..(T + 1), E a χ t) +
        (∫ t in (-(T + 1))..(T + 1), E b χ t)) := sum_le_sum (fun χ _ => hχ χ)
    _ ≤ 2 * ((2 * Real.pi ^ 3) * (∑ n ∈ Icc 1 N, ((q : ℝ) * (T + 1) + n) * ‖a n‖ ^ 2) +
            (2 * Real.pi ^ 3) * (∑ n ∈ Icc 1 N, ((q : ℝ) * (T + 1) + n) * ‖b n‖ ^ 2)) := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (hbound a) (hbound b)) (by norm_num)
    _ = _ := by
      rw [← mul_add, ← mul_assoc, show (2 : ℝ) * (2 * Real.pi ^ 3) = 4 * Real.pi ^ 3 by ring]
      congr 1
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun n _ => by rw [hb]; ring)

/-- Ramachandra 1974 pages 84 and 85, the exponentially smoothed main polynomial.
The cutoff is X times the square of one plus log X. -/
noncomputable def smoothedSquare {q : ℕ} (χ : DirichletCharacter ℂ q) (X t : ℝ) : ℂ :=
  characterPolynomial χ (fun n =>
    (((n.divisors.card : ℝ) / Real.sqrt n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ))
    ⌊X * (1 + Real.log X) ^ 2⌋₊ t

/-- LEAF. Ramachandra 1974 page 85, Lemma 4, main smoothed polynomial.
Apply the fixed-modulus hybrid mean value and the harmonic divisor moment.
Class MEDIUM. -/
theorem leaf_smoothed_square_mean_value (q : ℕ) [NeZero q] {T : ℝ} (hT : 3 ≤ T)
    (S : DirichletCharacter ℂ q → Finset ℝ)
    (hspace : ∀ χ, (↑(S χ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|))
    (hheight : ∀ χ t, t ∈ S χ → |t| ≤ T) :
    (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, ‖smoothedSquare χ ((q : ℝ) * T) t‖ ^ 2) ≤
      (9720 * Real.pi ^ 3) * ((q : ℝ) * T) * (1 + Real.log ((q : ℝ) * T)) ^ 8 := by
  let X : ℝ := (q : ℝ) * T
  let L : ℝ := 1 + Real.log X
  let N : ℕ := ⌊X * L ^ 2⌋₊
  let a (n : ℕ) : ℂ :=
    (((n.divisors.card : ℝ) / Real.sqrt n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hX : 3 ≤ X := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hX0 : 0 < X := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hN : 1 ≤ N := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact (by linarith : (1 : ℝ) ≤ X).trans (le_mul_of_one_le_right hX0.le hL2)
  have hNX : (N : ℝ) ≤ X * L ^ 2 := Nat.floor_le (by positivity)
  have hlogN : Real.log N ≤ 3 * Real.log X := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hlogL : Real.log L ≤ Real.log X := by
      simpa only [L, add_sub_cancel_left] using
        Real.log_le_sub_one_of_pos (by linarith : 0 < L)
    have hb := Real.log_le_log hN0 hNX
    rw [Real.log_mul hX0.ne' (by positivity : L ^ 2 ≠ 0), Real.log_pow] at hb
    norm_num at hb
    linarith
  have hcoef (n : ℕ) : ‖a n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ 2 / n := by
    have harg : -(n : ℝ) / X ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg n)) hX0.le
    have he := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr harg) 2
    dsimp only [a]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simpa using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n.divisors.card : ℝ) ^ 2 / n)
  have hweight (n : ℕ) (hn : n ∈ Icc 1 N) :
      ((q : ℝ) * (T + 1) + n) * (1 + Real.log n ^ 2) ≤ 30 * X * L ^ 4 := by
    have hnR : (n : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have hlogn := (Real.log_le_log (by linarith : (0 : ℝ) < n) hnR).trans hlogN
    have hlogn0 := Real.log_nonneg hn1
    have hlognL : Real.log n ≤ 3 * L := by dsimp [L]; linarith
    have hlogn2 := pow_le_pow_left₀ hlogn0 hlognL 2
    have hb1 : (q : ℝ) * (T + 1) + n ≤ 3 * X * L ^ 2 := by
      have ht := mul_le_mul_of_nonneg_left (show T + 1 ≤ 2 * T by linarith) (Nat.cast_nonneg q)
      have hxL := mul_le_mul_of_nonneg_left hL2 hX0.le
      dsimp [X] at hxL ⊢ hNX
      linarith
    have hb2 : 1 + Real.log n ^ 2 ≤ 10 * L ^ 2 := by nlinarith
    calc
      _ ≤ (3 * X * L ^ 2) * (10 * L ^ 2) := mul_le_mul hb1 hb2 (by positivity) (by positivity)
      _ = _ := by ring
  have hsum : (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2 / n) ≤ (3 * L) ^ 4 := by
    refine (EnergyLogC165.harmonicDivisorMoment_le 2 N).trans ?_
    apply pow_le_pow_left₀
    · have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith [Real.log_nonneg hNr]
    · dsimp [L]
      linarith
  change (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, ‖characterPolynomial χ a N t‖ ^ 2) ≤ _
  apply (leaf_sampled_hybrid_mean_value q N a S (by linarith) hspace hheight).trans
  calc
    _ ≤ (4 * Real.pi ^ 3) * ∑ n ∈ Icc 1 N,
        (30 * X * L ^ 4) * ((n.divisors.card : ℝ) ^ 2 / n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun n hn => mul_le_mul (hweight n hn) (hcoef n) (by positivity) (by positivity))
    _ ≤ (4 * Real.pi ^ 3) * ((30 * X * L ^ 4) * (3 * L) ^ 4) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = _ := by change _ = (9720 * Real.pi ^ 3) * X * L ^ 8; ring

/-- LEAF. P0069 page 22, Lemma 7, summation over inducing conductors.
Ramachandra 1974 page 86 gives the Euler factors. Weight the primitive bound
by the fourth power of the number of divisors of the complementary modulus.
Class EASY. -/
theorem leaf_conductor_budget (q : ℕ) :
    (∑ d ∈ q.divisors, (d : ℝ) * (((q / d).divisors.card : ℕ) : ℝ) ^ 4) ≤
      (q : ℝ) * (1 + Real.log q) ^ 16 := by
  have hterm (d : ℕ) (hd : d ∈ q.divisors) :
      (d : ℝ) * (((q / d).divisors.card : ℕ) : ℝ) ^ 4 =
        (q : ℝ) * ((((q / d).divisors.card : ℕ) : ℝ) ^ 4 / (q / d : ℕ)) := by
    have hmul := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    have hpos : 0 < q / d := by
      exact Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
    have hmulR : ((q / d : ℕ) : ℝ) * d = q := by exact_mod_cast hmul
    rw [← hmulR, mul_comm ((q / d : ℕ) : ℝ)]
    field_simp
  calc
    _ = (q : ℝ) * ∑ d ∈ q.divisors, ((((q / d).divisors.card : ℕ) : ℝ) ^ 4 / (q / d : ℕ)) := by
      rw [mul_sum]
      exact sum_congr rfl hterm
    _ = (q : ℝ) * ∑ r ∈ q.divisors, (((r.divisors.card : ℕ) : ℝ) ^ 4 / r) := by
      exact congrArg (fun y : ℝ => (q : ℝ) * y)
        (Nat.sum_div_divisors q (fun r => (((r.divisors.card : ℕ) : ℝ) ^ 4 / r)))
    _ ≤ (q : ℝ) * EnergyLogC165.harmonicDivisorMoment 4 q := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
      unfold EnergyLogC165.harmonicDivisorMoment
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun d hd => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
      · intro d _ _
        positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (EnergyLogC165.harmonicDivisorMoment_le 4 q)
      (Nat.cast_nonneg q)

/-- LEAF. P0069 page 22, Lemma 7, and Ramachandra 1974 page 86.
For a character induced from a divisor d of q, the change of level costs
at most the number of divisors of q divided by d. Class EASY. -/
theorem leaf_induced_critical_line {d q : ℕ} [NeZero d] [NeZero q] (hdq : d ∣ q)
    (χ : DirichletCharacter ℂ d) (t : ℝ) :
    ‖(χ.changeLevel hdq).LFunction (Thm4.half t)‖ ≤
      ((q / d).divisors.card : ℝ) * ‖χ.LFunction (Thm4.half t)‖ := by
  have hr : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hdq) (NeZero.pos d)
  have hmul := Nat.div_mul_cancel hdq
  have hparts : q.primeFactors = (q / d).primeFactors ∪ d.primeFactors := by
    rw [← Nat.primeFactors_mul hr.ne' (NeZero.ne d), hmul]
  have hsub : d.primeFactors ⊆ q.primeFactors := by
    rw [hparts]
    exact subset_union_right
  have hcomp : q.primeFactors \ d.primeFactors ⊆ (q / d).primeFactors := by
    intro p hp
    rw [hparts] at hp
    exact (mem_union.mp (mem_sdiff.mp hp).1).resolve_right (mem_sdiff.mp hp).2
  have hs : (Thm4.half t).re = 1 / 2 := by simp [Thm4.half]
  have hsne : Thm4.half t ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs
    norm_num at hs
  let e (p : ℕ) : ℂ := 1 - χ p * (p : ℂ) ^ (-Thm4.half t)
  have heone (p : ℕ) (hp : p ∈ d.primeFactors) : e p = 1 := by
    have hnu : ¬ IsUnit (p : ZMod d) :=
      fun h => (ZMod.isUnit_prime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp)).mp h
        (Nat.dvd_of_mem_primeFactors hp)
    simp [e, MulChar.map_nonunit χ hnu]
  have he (p : ℕ) (hp : p ∈ q.primeFactors) : ‖e p‖ ≤ 2 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpow : ‖(p : ℂ) ^ (-Thm4.half t)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hprime.pos, neg_re, hs]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hprime.one_le) (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul]
    have hb := mul_le_mul (χ.norm_le_one (p : ZMod d)) hpow (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hdiv : 2 ^ (q / d).primeFactors.card ≤ (q / d).divisors.card := by
    rw [Nat.card_divisors hr.ne', ← Finset.prod_const]
    apply Finset.prod_le_prod
    intro p hp
    exact Nat.succ_le_succ (Nat.Prime.factorization_pos_of_dvd
      (Nat.prime_of_mem_primeFactors hp) hr.ne' (Nat.dvd_of_mem_primeFactors hp))
  have hprod : ‖∏ p ∈ q.primeFactors, e p‖ ≤ ((q / d).divisors.card : ℝ) := by
    have hh : (∏ p ∈ d.primeFactors, e p) = 1 := prod_eq_one heone
    rw [← prod_sdiff hsub, hh, mul_one, norm_prod]
    calc
      _ ≤ ∏ _p ∈ q.primeFactors \ d.primeFactors, (2 : ℝ) :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => he p (mem_sdiff.mp hp).1)
      _ = (2 : ℝ) ^ (q.primeFactors \ d.primeFactors).card := prod_const 2
      _ ≤ (2 : ℝ) ^ (q / d).primeFactors.card :=
        pow_le_pow_right₀ (by norm_num) (card_le_card hcomp)
      _ ≤ _ := by exact_mod_cast hdiv
  rw [DirichletCharacter.LFunction_changeLevel hdq χ (Or.inr hsne), norm_mul]
  simpa only [e, mul_comm] using
    (mul_le_mul_of_nonneg_left hprod (norm_nonneg (χ.LFunction (Thm4.half t))))

/-- LEAF. P0069 page 22, Lemma 7, summation over all characters.
Group by conductor as on Ramachandra 1974 page 86 and keep the Euler factor
majorant inside the divisor sum. Class EASY. -/
theorem leaf_sum_over_characters (q : ℕ) [NeZero q] {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hprimitive : ∀ (d : ℕ) [NeZero d], d ∣ q →
      (∑ χ ∈ univ.filter (DirichletCharacter.IsPrimitive (R := ℂ) (n := d)),
        ∫ t in (-T)..T, ‖χ.LFunction (Thm4.half t)‖ ^ 4) ≤ (d : ℝ) * M) :
    (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T, ‖χ.LFunction (Thm4.half t)‖ ^ 4) ≤
      M * (q : ℝ) * (1 + Real.log q) ^ 16 := by
  let moment (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : ℝ :=
    ∫ t in (-T)..T, ‖χ.LFunction (Thm4.half t)‖ ^ 4
  have hcont (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) :
      Continuous (fun t : ℝ => ‖χ.LFunction (Thm4.half t)‖ ^ 4) := by
    have hhalf : Continuous Thm4.half := by unfold Thm4.half; fun_prop
    apply Continuous.pow _ 4
    apply Continuous.norm
    refine continuous_iff_continuousAt.mpr (fun t => ?_)
    have hne : Thm4.half t ≠ 1 := by
      intro heq
      have h := congrArg Complex.re heq
      norm_num [Thm4.half] at h
    exact (χ.differentiableAt_LFunction _ (Or.inl hne)).continuousAt.comp hhalf.continuousAt
  have hgroup : (∑ χ : DirichletCharacter ℂ q, moment q χ) =
      ∑ d ∈ q.divisors, ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.conductor = d),
        moment q χ := by
    symm
    apply sum_fiberwise_of_maps_to
    intro χ _
    exact Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩
  have hfiber (d : ℕ) (hd : d ∈ q.divisors) :
      (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.conductor = d), moment q χ) ≤
        (((q / d).divisors.card : ℕ) : ℝ) ^ 4 * ((d : ℝ) * M) := by
    have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    let P := univ.filter (DirichletCharacter.IsPrimitive (R := ℂ) (n := d))
    have hP : P.image (DirichletCharacter.changeLevel hdq) =
        univ.filter (fun χ : DirichletCharacter ℂ q => χ.conductor = d) := by
      ext χ
      simp only [P, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨ψ, hψ, rfl⟩
        simpa only [DirichletCharacter.conductor_changeLevel, DirichletCharacter.IsPrimitive] using hψ
      · intro h
        subst d
        exact ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩
    let W : ℝ := (((q / d).divisors.card : ℕ) : ℝ) ^ 4
    have hW : 0 ≤ W := by dsimp [W]; positivity
    have hterm (χ : DirichletCharacter ℂ d) :
        moment q (χ.changeLevel hdq) ≤ W * moment d χ := by
      dsimp only [moment]
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith)
        ((hcont q _).intervalIntegrable _ _)
        ((continuous_const.mul (hcont d _)).intervalIntegrable _ _)
      intro t _
      dsimp [W]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (leaf_induced_critical_line hdq χ t) 4
    rw [← hP, sum_image (DirichletCharacter.changeLevel_injective hdq).injOn]
    calc
      _ ≤ ∑ χ ∈ P, W * moment d χ := sum_le_sum (fun χ _ => hterm χ)
      _ = W * ∑ χ ∈ P, moment d χ := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hprimitive d hdq) hW
  change (∑ χ : DirichletCharacter ℂ q, moment q χ) ≤ _
  rw [hgroup]
  calc
    _ ≤ ∑ d ∈ q.divisors, (((q / d).divisors.card : ℕ) : ℝ) ^ 4 * ((d : ℝ) * M) :=
      sum_le_sum hfiber
    _ = M * ∑ d ∈ q.divisors, (d : ℝ) * (((q / d).divisors.card : ℕ) : ℝ) ^ 4 := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ M * ((q : ℝ) * (1 + Real.log q) ^ 16) :=
      mul_le_mul_of_nonneg_left (leaf_conductor_budget q) hM
    _ = _ := by ring

/-- LEAF. P0069 page 22, Lemma 7, the passage to the continuous moment.
Average translated unit lattices for an interval of length at least one.
Use the one-point bound on a shorter interval. Class MEDIUM. -/
theorem leaf_integrate_samples {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hf₀ : ∀ i t, 0 ≤ f i t) {T M : ℝ} (hT : 0 ≤ T)
    (hsample : ∀ S : ι → Finset ℝ,
      (∀ i, (↑(S i) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|)) →
      (∀ i t, t ∈ S i → |t| ≤ T + 1) →
      (∑ i, ∑ t ∈ S i, f i t) ≤ M) :
    (∑ i, ∫ t in (-T)..T, f i t) ≤ min (2 * T) 1 * M := by
  let F (t : ℝ) := ∑ i, f i t
  have hF : Continuous F := continuous_finsetSum _ (fun i _ => hf i)
  have hF₀ (t : ℝ) : 0 ≤ F t := sum_nonneg (fun i _ => hf₀ i t)
  rw [← intervalIntegral.integral_finsetSum (fun i (_ : i ∈ univ) => (hf i).intervalIntegrable (-T) T)]
  change (∫ t in (-T)..T, F t) ≤ _
  by_cases hsmall : 2 * T ≤ 1
  · rw [min_eq_left hsmall]
    have hFbound (t : ℝ) (ht : t ∈ Set.Icc (-T) T) : F t ≤ M := by
      have ht' : |t| ≤ T + 1 := (abs_le.mpr ht).trans (by linarith)
      have hp (_i : ι) : (↑({t} : Finset ℝ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|) := by
        intro u hu v hv hne
        simp only [coe_singleton, Set.mem_singleton_iff] at hu hv
        exact (hne (hu.trans hv.symm)).elim
      have hheight (_i : ι) (u : ℝ) (hu : u ∈ ({t} : Finset ℝ)) : |u| ≤ T + 1 := by
        rw [mem_singleton.mp hu]
        exact ht'
      simpa only [sum_singleton] using hsample (fun _ => {t}) hp hheight
    calc
      _ ≤ ∫ _t in (-T)..T, M := intervalIntegral.integral_mono_on (by linarith)
        (hF.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hFbound
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  · rw [min_eq_right (by linarith)]
    let n : ℕ := ⌈2 * T⌉₊
    let a (k : ℕ) : ℝ := -T + k
    have hn₁ : 2 * T ≤ (n : ℝ) := Nat.le_ceil _
    have hn₂ : (n : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by positivity)
    have ha₀ : a 0 = -T := by simp [a]
    have haₙ : T ≤ a n := by dsimp [a]; linarith
    have hs (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
        (∑ k ∈ range n, F (a k + v)) ≤ M := by
      let b (k : ℕ) := a k + v
      let S := (range n).image b
      have hinj : Function.Injective b := by
        intro k l h
        have he : (k : ℝ) = l := by dsimp [b, a] at h; linarith
        exact_mod_cast he
      have hspace : (↑S : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|) := by
        intro t ht u hu hne
        obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hu
        have hkl : k ≠ l := fun h => hne (congrArg b h)
        change 1 ≤ |b k - b l|
        rcases lt_or_gt_of_ne hkl with h | h
        · have h' : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
          rw [abs_of_nonpos (by dsimp [b, a]; linarith)]
          dsimp [b, a]
          linarith
        · have h' : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
          rw [abs_of_nonneg (by dsimp [b, a]; linarith)]
          dsimp [b, a]
          linarith
      have hheight (t : ℝ) (ht : t ∈ S) : |t| ≤ T + 1 := by
        obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
        have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hk
        apply abs_le.mpr
        dsimp [b, a]
        constructor <;> linarith [hv.1, hv.2, Nat.cast_nonneg (α := ℝ) k]
      have hb := hsample (fun _ => S) (fun _ => hspace) (fun _ => hheight)
      simp_rw [S, sum_image hinj.injOn] at hb
      rw [sum_comm] at hb
      exact hb
    have htranslate (k : ℕ) :
        (∫ t in a k..a (k + 1), F t) = ∫ v in (0 : ℝ)..1, F (a k + v) := by
      have ha (k : ℕ) : a (k + 1) = a k + 1 := by simp [a, Nat.cast_add, add_assoc]
      simpa only [zero_add, add_comm (a k), ha] using
        (intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1) (f := F) (a k)).symm
    have hC : Continuous (fun v : ℝ => ∑ k ∈ range n, F (a k + v)) :=
      continuous_finsetSum _ (fun k _ => hF.comp (continuous_const.add continuous_id))
    calc
      _ ≤ ∫ t in a 0..a n, F t := by
        rw [ha₀]
        exact intervalIntegral.integral_mono_interval (le_refl _) (by linarith) haₙ
          (Filter.Eventually.of_forall hF₀) (hF.intervalIntegrable _ _)
      _ = ∑ k ∈ range n, ∫ t in a k..a (k + 1), F t :=
        (intervalIntegral.sum_integral_adjacent_intervals
          (fun _ _ => hF.intervalIntegrable _ _)).symm
      _ = ∫ v in (0 : ℝ)..1, ∑ k ∈ range n, F (a k + v) := by
        simp only [htranslate]
        exact (intervalIntegral.integral_finsetSum
          (fun k _ => (hF.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)).symm
      _ ≤ ∫ _v in (0 : ℝ)..1, M := intervalIntegral.integral_mono_on (by norm_num)
        (hC.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hs
      _ = 1 * M := by simp


/-- Ramachandra 1974 page 84, the factor in the primitive functional equation. -/
noncomputable def reflectionFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) : ℂ :=
  (q : ℂ) ^ (1 / 2 - s) * χ.rootNumber *
    (χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s)

/-- LEAF. Ramachandra 1974 page 85, bound for the reflection factor.
Use the proved Gamma ratio estimate on the part of the strip needed for
both shifted lines. Class MEDIUM. -/
theorem leaf_reflection_factor_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {s : ℂ} (hsl : -(1 / 2 : ℝ) ≤ s.re) (hsu : s.re ≤ 1 / 2) :
    ‖reflectionFactor χ s‖ ≤ ((q : ℝ) * (|s.im| + 2)) ^ (1 / 2 - s.re) := by
  have hexp : 0 ≤ 1 / 2 - s.re := sub_nonneg.mpr hsu
  have haux (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
      ‖Gammaℝ ((a : ℂ) + 1 - s) / Gammaℝ ((a : ℂ) + s)‖ ≤
        (|s.im| + 2) ^ (1 / 2 - s.re) := by
    have hg := Decomp560a.rademacher_gamma_ratio_proved a ha₀ s hsl hsu
    have hbase : ‖(a : ℂ) + 1 + s‖ / 2 ≤ |s.im| + 2 := by
      have hn := Complex.norm_le_abs_re_add_abs_im ((a : ℂ) + 1 + s)
      simp only [add_re, ofReal_re, one_re, add_im, ofReal_im, one_im, zero_add] at hn
      rw [abs_of_nonneg (by linarith : 0 ≤ a + 1 + s.re)] at hn
      linarith [abs_nonneg s.im]
    have hratio := hg.trans (Real.rpow_le_rpow (by positivity) hbase hexp)
    have hpi : Real.pi ^ (s.re - 1 / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
    rw [Gammaℝ_def, Gammaℝ_def, mul_div_mul_comm,
      ← Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    rw [show -((a : ℂ) + 1 - s) / 2 - (-((a : ℂ) + s) / 2) = s - 1 / 2 by ring,
      norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    rw [show (s - 1 / 2).re = s.re - 1 / 2 by simp,
      show ((a : ℂ) + 1 - s) / 2 = (a : ℂ) / 2 + (1 - s) / 2 by ring,
      show ((a : ℂ) + s) / 2 = (a : ℂ) / 2 + s / 2 by ring]
    simpa only [one_mul] using mul_le_mul hpi hratio (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have hχinv : χ⁻¹.Even ↔ χ.Even := by
    simp only [DirichletCharacter.Even, MulChar.inv_apply_eq_inv', inv_eq_one]
  have hG : ‖χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s‖ ≤
      (|s.im| + 2) ^ (1 / 2 - s.re) := by
    by_cases he : χ.Even
    · simpa only [DirichletCharacter.gammaFactor, ite_eq_left he,
        ite_eq_left (hχinv.mpr he), ofReal_zero, zero_add] using haux 0 (by norm_num) (by norm_num)
    · simp only [DirichletCharacter.gammaFactor, ite_eq_right he,
        ite_eq_right (fun h => he (hχinv.mp h))]
      rw [show (1 - s) + 1 = (1 : ℂ) + 1 - s by ring,
        show s + 1 = (1 : ℂ) + s by ring]
      exact haux 1 (by norm_num) (by norm_num)
  unfold reflectionFactor
  rw [norm_mul, norm_mul, Decomp530a.rootNumber_norm χ hχ, mul_one,
    Complex.norm_natCast_cpow_of_pos (NeZero.pos q),
    show ((1 / 2 : ℂ) - s).re = 1 / 2 - s.re by simp,
    Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
  exact mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Ramachandra 1974 pages 84 and 85, reflected vertical integrals.
The set of indices selects the short sum or the convergent tail.
The inverse Mellin argument one over X contributes X to the power w. -/
noncomputable def reflectedSquareIntegral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (X t σ : ℝ) (A : Set ℕ) : ℂ :=
  mellinInv σ (fun w =>
    reflectionFactor χ (Thm4.half t + w) ^ 2 *
      LSeries (fun n : ℕ => if n ∈ A then χ⁻¹ n * (n.divisors.card : ℂ) else 0)
        (1 - (Thm4.half t + w)) * Gamma w) (1 / X)

/-- LEAF. Ramachandra 1974 pages 83 and 84, the constant-polynomial case
of the sampled mean value bound counts the samples. Class EASY. -/
theorem leaf_hybrid_sample_count (q : ℕ) [NeZero q] {T : ℝ} (hT : 0 ≤ T)
    (S : DirichletCharacter ℂ q → Finset ℝ)
    (hspace : ∀ χ, (↑(S χ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|))
    (hheight : ∀ χ t, t ∈ S χ → |t| ≤ T) :
    (∑ χ : DirichletCharacter ℂ q, ((S χ).card : ℝ)) ≤
      (4 * Real.pi ^ 3) * ((q : ℝ) * (T + 1) + 1) := by
  have h := leaf_sampled_hybrid_mean_value q 1 (fun _ => 1) S hT hspace hheight
  have hI : Icc (1 : ℕ) 1 = {1} := Icc_self 1
  simpa [characterPolynomial, hI] using h

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, low heights for the principal
primitive character. The conductor is one. Class EASY. -/
theorem leaf_principal_low_height :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ = 1 → ∀ T t : ℝ, 3 ≤ T →
      |t| ≤ (1 + Real.log ((q : ℝ) * T)) ^ 2 →
      ‖χ.LFunction (Thm4.half t)‖ ^ 4 ≤ C * (1 + Real.log ((q : ℝ) * T)) ^ 8 := by
  obtain ⟨K, hK, hbound⟩ := Decomp530a.convexity_from_edges (1 / 4) (by norm_num)
  refine ⟨(4 * K) ^ 4, by positivity, ?_⟩
  intro q _ χ hprim hχ T t hT ht
  have hq : q = 1 := by
    change χ.conductor = q at hprim
    rwa [hχ, DirichletCharacter.conductor_one, eq_comm] at hprim
  let L := 1 + Real.log ((q : ℝ) * T)
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [hq, Nat.cast_one, one_mul]
    linarith [Real.log_nonneg (by linarith : 1 ≤ T)]
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hdist : 1 / 2 ≤ ‖Thm4.half t - 1‖ := by
    have h := Complex.abs_re_le_norm (Thm4.half t - 1)
    norm_num [Thm4.half] at h ⊢
    exact h
  have hsne : Thm4.half t ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hdist
    norm_num at hdist
  have hpole : 1 / ‖Thm4.half t - 1‖ ≤ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < ‖Thm4.half t - 1‖)).mpr
    linarith
  have hc : ‖χ.LFunction (Thm4.half t)‖ ≤
      K * ((((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ)) + 1 / ‖Thm4.half t - 1‖) := by
    have hb := hbound q (NeZero.pos q) χ (1 / 2) t (by norm_num) (by norm_num)
    have hrepr : Thm4.half t = ((1 / 2 : ℝ) : ℂ) + t * I := by
      simp [Thm4.half]
    rw [← hrepr] at hb
    norm_num at hb
    simpa only [one_div] using hb hsne
  have hqpow : ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) ≤ |t| + 1 := by
    rw [hq, Nat.cast_one, one_mul]
    calc
      _ ≤ (|t| + 1) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by norm_num)
      _ = _ := Real.rpow_one _
  have hnorm : ‖χ.LFunction (Thm4.half t)‖ ≤ (4 * K) * L ^ 2 := by
    refine hc.trans ?_
    have hterm : ((q : ℝ) * (|t| + 1)) ^ (1 / 2 : ℝ) + 1 / ‖Thm4.half t - 1‖ ≤ 4 * L ^ 2 := by
      change |t| ≤ L ^ 2 at ht
      linarith
    exact (mul_le_mul_of_nonneg_left hterm hK.le).trans_eq (by ring)
  calc
    _ ≤ ((4 * K) * L ^ 2) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
    _ = _ := by change _ = (4 * K) ^ 4 * L ^ 8; ring

/-- P0069 page 22, Lemma 7, continuity on the critical line. -/
theorem continuous_critical_fourth {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => ‖χ.LFunction (Thm4.half t)‖ ^ 4) := by
  have hhalf : Continuous Thm4.half := by unfold Thm4.half; fun_prop
  apply Continuous.pow _ 4
  apply Continuous.norm
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  have hne : Thm4.half t ≠ 1 := by
    intro heq
    have h := congrArg Complex.re heq
    norm_num [Thm4.half] at h
  exact (χ.differentiableAt_LFunction _ (Or.inl hne)).continuousAt.comp hhalf.continuousAt

/-- P0069 page 22, Lemma 7, from the primitive samples in Ramachandra 1974
page 81, Theorem 3. Averaging and change of level give the sealed conclusion. -/
theorem lemma7_of_primitive_samples (C : ℝ) (hC : 0 < C)
    (hsamples : ∀ (q : ℕ) [NeZero q], ∀ (H : ℝ), 3 ≤ H →
      ∀ S : DirichletCharacter ℂ q → Finset ℝ,
      (∀ χ, (↑(S χ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|)) →
      (∀ χ t, t ∈ S χ → |t| ≤ H) →
      (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ,
        if χ.IsPrimitive then ‖χ.LFunction (Thm4.half t)‖ ^ 4 else 0) ≤
        C * (q : ℝ) * H * (1 + Real.log ((q : ℝ) * H)) ^ 50) :
    MeanValue132.Lemma7 := by
  refine ⟨66, C * (6 * 5 ^ 50 * 3 ^ 16), by norm_num, by positivity, ?_⟩
  intro x T q _ hx hT hTx hq hqx
  let H := max (T + 1) 3
  let M := C * (6 * 5 ^ 50) * T * Real.log x ^ 50
  have hH : 3 ≤ H := le_max_right _ _
  have hHT : T + 1 ≤ H := le_max_left _ _
  have hHx : H ≤ 2 * x := max_le (by linarith) (by linarith)
  have hx₀ : 0 < x := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlx : (1 / 2 : ℝ) ≤ Real.log x := hlog2.trans (Real.log_le_log (by norm_num) hx)
  have hm : min (2 * T) 1 * H ≤ 6 * T := by
    by_cases hT₂ : T ≤ 2
    · have hH3 : H = 3 := max_eq_right (by linarith)
      rw [hH3]
      linarith [min_le_left (2 * T) (1 : ℝ)]
    · have hH' : H = T + 1 := max_eq_left (by linarith)
      rw [hH']
      have hh := mul_le_mul_of_nonneg_right (min_le_right (2 * T) (1 : ℝ)) (by positivity : 0 ≤ T + 1)
      linarith
  have hqlog : (1 + Real.log q) ^ 16 ≤ (3 * Real.log x) ^ 16 := by
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hle := Real.log_le_log (by linarith : (0 : ℝ) < q) hqx
    apply pow_le_pow_left₀ (by linarith [Real.log_nonneg hqR]) (by linarith)
  have hpred (d : ℕ) [NeZero d] (hdq : d ∣ q) :
      (∑ χ ∈ univ.filter (DirichletCharacter.IsPrimitive (R := ℂ) (n := d)),
        ∫ t in (-T)..T, ‖χ.LFunction (Thm4.half t)‖ ^ 4) ≤ (d : ℝ) * M := by
    let f (χ : DirichletCharacter ℂ d) (t : ℝ) :=
      if χ.IsPrimitive then ‖χ.LFunction (Thm4.half t)‖ ^ 4 else 0
    have hf (χ : DirichletCharacter ℂ d) : Continuous (f χ) := by
      by_cases hp : χ.IsPrimitive
      · simpa only [f, ite_eq_left hp] using continuous_critical_fourth χ
      · simpa only [f, ite_eq_right hp] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    have hf₀ (χ : DirichletCharacter ℂ d) (t : ℝ) : 0 ≤ f χ t := by
      dsimp [f]
      split_ifs <;> positivity
    have hint := leaf_integrate_samples f hf hf₀ hT
      (fun S hspace hheight => hsamples d H hH S hspace (fun χ t ht => (hheight χ t ht).trans hHT))
    have hid : (∑ χ : DirichletCharacter ℂ d, ∫ t in (-T)..T, f χ t) =
        ∑ χ ∈ univ.filter (DirichletCharacter.IsPrimitive (R := ℂ) (n := d)),
          ∫ t in (-T)..T, ‖χ.LFunction (Thm4.half t)‖ ^ 4 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro χ _
      by_cases hp : χ.IsPrimitive <;> simp [f, hp]
    rw [← hid]
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
    have hd₀ : (0 : ℝ) < d := by linarith
    have hdx : (d : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hdq) hqx
    have hdH : (d : ℝ) * H ≤ 2 * x ^ 2 := by
      calc
        _ ≤ x * (2 * x) := mul_le_mul hdx hHx (by linarith) hx₀.le
        _ = _ := by ring
    have hlogdH : 1 + Real.log ((d : ℝ) * H) ≤ 5 * Real.log x := by
      have hh := Real.log_le_log (by positivity : 0 < (d : ℝ) * H) hdH
      rw [Real.log_mul (by norm_num) (by positivity : x ^ 2 ≠ 0), Real.log_pow] at hh
      norm_num at hh
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx]
    have hpen : (1 + Real.log ((d : ℝ) * H)) ^ 50 ≤ (5 * Real.log x) ^ 50 := by
      have hdH₁ : (1 : ℝ) ≤ (d : ℝ) * H := le_trans (by linarith : (1 : ℝ) ≤ H)
        (le_mul_of_one_le_left (by linarith) hd₁)
      exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hdH₁]) hlogdH 50
    refine hint.trans ?_
    calc
      _ = C * (d : ℝ) * ((min (2 * T) 1 * H) * (1 + Real.log ((d : ℝ) * H)) ^ 50) := by ring
      _ ≤ C * (d : ℝ) * ((6 * T) * (5 * Real.log x) ^ 50) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul hm hpen (by positivity) (by positivity)) (by positivity)
      _ = _ := by dsimp [M]; ring
  refine (leaf_sum_over_characters q hT (by dsimp [M]; positivity) hpred).trans ?_
  calc
    _ ≤ M * (q : ℝ) * (3 * Real.log x) ^ 16 :=
      mul_le_mul_of_nonneg_left hqlog (by dsimp [M]; positivity)
    _ = _ := by
      rw [show (66 : ℝ) = (66 : ℕ) by norm_num, Real.rpow_natCast]
      dsimp [M]
      ring


/-- LEAF. Ramachandra 1974 page 84, first identity in the proof of Lemma 3.
On the right line, smoothing the absolute series is Mellin inversion term
by term. Class MEDIUM. -/
theorem leaf_mellin_dirichlet_square {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : -1 < s.re) {y : ℝ} (hy : 0 < y) :
    mellinInv 2 (fun w => χ.LFunction (s + w) ^ 2 * Gamma w) y =
      ∑' n : ℕ, LSeries.term (fun n : ℕ => χ n * (n.divisors.card : ℂ)) s n *
        (Real.exp (-((n : ℝ) * y)) : ℂ) := by
  let f (n : ℕ) : ℂ := χ n * (n.divisors.card : ℂ)
  let z (v : ℝ) : ℂ := 2 + (v : ℂ) * I
  let A (n : ℕ) (v : ℝ) : ℂ := LSeries.term f (s + z v) n * ((y : ℂ) ^ (-z v) * Gamma (z v))
  have hΓ : Integrable (fun v : ℝ => Gamma (z v)) := gamma_vertical_integrable_two
  have hzre (v : ℝ) : (z v).re = 2 := by simp [z]
  have htwo : (2 : ℂ).re = 2 := by norm_num
  have hs₂ : 1 < (s + 2).re := by simp only [add_re, htwo]; linarith
  have hsum : Summable (fun n => ‖LSeries.term f (s + 2) n‖) :=
    (leaf_square_dirichlet_series χ hs₂).LSeriesSummable.norm
  have hnorm (n : ℕ) (v : ℝ) :
      ‖A n v‖ = (‖LSeries.term f (s + 2) n‖ * y ^ (-2 : ℝ)) * ‖Gamma (z v)‖ := by
    have hterm : ‖LSeries.term f (s + z v) n‖ = ‖LSeries.term f (s + 2) n‖ := by
      simp only [LSeries.norm_term_eq, add_re, hzre, htwo]
    dsimp only [A]
    rw [norm_mul, norm_mul, hterm, Complex.norm_cpow_eq_rpow_re_of_pos hy, neg_re, hzre, mul_assoc]
  have hA (n : ℕ) : Integrable (A n) := by
    have hcont : Continuous (A n) := by
      have hz : Continuous z := by dsimp [z]; fun_prop
      have hG : Continuous (fun v : ℝ => Gamma (z v)) := by
        apply continuous_iff_continuousAt.mpr
        intro v
        exact (hasDerivAt_Gamma_of_re_pos (by rw [hzre]; norm_num)).continuousAt.comp hz.continuousAt
      have hpow : Continuous (fun v : ℝ => (y : ℂ) ^ (-z v)) :=
        Continuous.const_cpow hz.neg (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
      by_cases hn : n = 0
      · subst n
        simpa [A] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
      · simp only [A, LSeries.term_of_ne_zero hn]
        apply Continuous.mul _ (hpow.mul hG)
        exact continuous_const.div
          (Continuous.const_cpow (continuous_const.add hz) (Or.inl (by exact_mod_cast hn)))
          (fun _ => cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn)))
    exact (hΓ.norm.const_mul _).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun v => (hnorm n v).le))
  have hsumA : Summable (fun n => ∫ v, ‖A n v‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact (hsum.mul_right _).mul_right _
  have hpoint (v : ℝ) :
      (∑' n, A n v) = (y : ℂ) ^ (-z v) * (χ.LFunction (s + z v) ^ 2 * Gamma (z v)) := by
    have hsv : 1 < (s + z v).re := by simp only [add_re, hzre]; linarith
    dsimp only [A]
    rw [tsum_mul_right]
    change LSeries f (s + z v) * _ = _
    rw [show LSeries f (s + z v) = χ.LFunction (s + z v) ^ 2 from
      (leaf_square_dirichlet_series χ hsv).LSeries_eq]
    ring
  have hterm (n : ℕ) (v : ℝ) :
      A n v = LSeries.term f s n * (((n : ℝ) * y : ℝ) : ℂ) ^ (-z v) * Gamma (z v) := by
    by_cases hn : n = 0
    · simp [hn, A]
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    dsimp only [A]
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, cpow_add _ _ hnC,
      ofReal_mul, mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le, ofReal_natCast, cpow_neg (n : ℂ)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have htermInv (n : ℕ) :
      (1 / (2 * Real.pi) : ℝ) • (∫ v, A n v) =
        LSeries.term f s n * (Real.exp (-((n : ℝ) * y)) : ℂ) := by
    by_cases hn : n = 0
    · simp [hn, A]
    have hx : 0 < (n : ℝ) * y := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hy
    have he (v : ℝ) : A n v = LSeries.term f s n *
        ((((n : ℝ) * y : ℝ) : ℂ) ^ (-z v) * Gamma (z v)) := by rw [hterm, mul_assoc]
    simp only [he, integral_const_mul, ← mul_smul_comm]
    congr 1
    exact leaf_exponential_mellin hx
  calc
    mellinInv 2 (fun w => χ.LFunction (s + w) ^ 2 * Gamma w) y =
        (1 / (2 * Real.pi) : ℝ) • ∫ v, ∑' n, A n v := by
      simp only [mellinInv, hpoint, smul_eq_mul, z, Complex.ofReal_ofNat]
    _ = ∑' n, (1 / (2 * Real.pi) : ℝ) • (∫ v, A n v) := by
      rw [← integral_tsum_of_summable_integral_norm hA hsumA, tsum_const_smul'']
    _ = _ := tsum_congr htermInv


/-- LEAF. Ramachandra 1974 page 84, Lemma 3, short reflected series.
On each line it is a Dirichlet polynomial with the inverse character and
the negated shifted height. Class EASY. -/
theorem leaf_reflected_head_polynomial {q : ℕ} (χ : DirichletCharacter ℂ q)
    {X : ℝ} (hX : 0 ≤ X) (t σ v : ℝ) :
    LSeries (fun n : ℕ => if (n : ℝ) ≤ X then χ⁻¹ n * (n.divisors.card : ℂ) else 0)
      (1 - (Thm4.half t + ((σ : ℂ) + v * I))) =
    characterPolynomial χ⁻¹
      (fun n => (n.divisors.card : ℂ) * (n : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ)) ⌊X⌋₊ (-(t + v)) := by
  unfold LSeries
  rw [tsum_eq_sum (s := Icc 1 ⌊X⌋₊)]
  · unfold characterPolynomial
    apply sum_congr rfl
    intro n hn
    have hn₀ : n ≠ 0 := by have h := (mem_Icc.mp hn).1; omega
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn₀
    have hnX : (n : ℝ) ≤ X := (Nat.le_floor_iff hX).mp (mem_Icc.mp hn).2
    rw [LSeries.term_of_ne_zero hn₀, ite_eq_left hnX, div_eq_mul_inv, ← Complex.cpow_neg]
    have hz : -(1 - (Thm4.half t + ((σ : ℂ) + v * I))) =
        ((σ - 1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I := by
      unfold Thm4.half
      push_cast
      ring
    rw [hz, Complex.cpow_add _ _ hnC]
    have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [Complex.cpow_def_of_ne_zero hnC (((t + v : ℝ) : ℂ) * I), hlog]
    have he : ((Real.log n : ℝ) : ℂ) * (((t + v : ℝ) : ℂ) * I) =
        -((Real.log n * -(t + v) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [he]
    ring
  · intro n hn
    by_cases h₀ : n = 0
    · simp [h₀]
    have hnX : ¬ (n : ℝ) ≤ X := by
      intro h
      exact hn (mem_Icc.mpr ⟨Nat.pos_of_ne_zero h₀, (Nat.le_floor_iff hX).mpr h⟩)
    simp [LSeries.term_of_ne_zero h₀, hnX]


/-- LEAF. Ramachandra 1974 page 85, Gamma decay on the reflected lines.
The reciprocal distance to the pole is explicit. Class MEDIUM. -/
theorem leaf_gamma_reflected_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ σ v : ℝ, -(3 / 4 : ℝ) ≤ σ → σ < 0 →
      ‖Gamma ((σ : ℂ) + v * I)‖ ≤ C / |σ| * (1 + v ^ 2)⁻¹ ^ 3 := by
  obtain ⟨K, hK, hstrip⟩ := Decomp560a.Gamma_bounded_on_positive_strip
    (a := 5) (b := 6) (by norm_num) (by norm_num)
  refine ⟨4 ^ 5 * K, by positivity, ?_⟩
  intro σ v hσ₀ hσ₁
  let z : ℂ := (σ : ℂ) + v * I
  let w := Real.sqrt (1 + v ^ 2)
  have hzre : z.re = σ := by simp [z]
  have hzim : z.im = v := by simp [z]
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  have hw₂ : w ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hn (k : ℕ) : z + k ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [add_re, hzre, natCast_re, zero_re] at hr
    by_cases hk : k = 0
    · simp only [hk, Nat.cast_zero, add_zero] at hr
      linarith
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
      linarith
  have hsquare (k : ℕ) : ‖z + k‖ ^ 2 = (σ + k) ^ 2 + v ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, hzre, natCast_re, add_im, hzim, natCast_im, add_zero]
    ring
  have h0 : |σ| * w ≤ ‖z‖ := by
    have hσ : |σ| ≤ 1 := by rw [abs_of_neg hσ₁]; linarith
    have hσ₂ : |σ| ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg σ) hσ 2
    have hmul := mul_le_mul_of_nonneg_right hσ₂ (sq_nonneg v)
    have hzn : ‖z‖ ^ 2 = σ ^ 2 + v ^ 2 := by simpa using hsquare 0
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, hw₂, hzn]
    rw [sq_abs] at hmul ⊢
    nlinarith
  have hrest (k : ℕ) : (1 / 4 : ℝ) * w ≤ ‖z + (k + 1 : ℕ)‖ := by
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hl : (1 / 4 : ℝ) ≤ σ + ((k + 1 : ℕ) : ℝ) := by linarith
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hl 2
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, hw₂, hsquare]
    nlinarith [sq_nonneg v]
  have hprod (k : ℕ) : ‖Gamma (z + k)‖ = ‖Gamma z‖ * ∏ j ∈ range k, ‖z + j‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ (hn k), norm_mul, ih, prod_range_succ]
      ring
  have hden : |σ| * (1 + v ^ 2) ^ 3 / 4 ^ 5 ≤ ∏ j ∈ range 6, ‖z + j‖ := by
    rw [show (6 : ℕ) = 5 + 1 by norm_num, prod_range_succ']
    have hfive : ((1 / 4 : ℝ) * w) ^ 5 ≤ ∏ j ∈ range 5, ‖z + (j + 1 : ℕ)‖ := by
      rw [← Finset.card_range 5, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hrest j)
    calc
      _ = |σ| * w * (((1 / 4 : ℝ) * w) ^ 5) := by
        rw [← hw₂]
        ring
      _ ≤ ‖z‖ * ∏ j ∈ range 5, ‖z + (j + 1 : ℕ)‖ := mul_le_mul h0 hfive (by positivity) (norm_nonneg _)
      _ = _ := by simp [Nat.cast_add, mul_comm]
  have hbound : ‖Gamma (z + 6)‖ ≤ K := by
    apply hstrip <;> norm_num [hzre] <;> linarith
  rw [show (z + (6 : ℂ)) = z + ((6 : ℕ) : ℂ) by norm_num, hprod] at hbound
  have hmult := (mul_le_mul_of_nonneg_left hden (norm_nonneg (Gamma z))).trans hbound
  have hσpos : 0 < |σ| := abs_pos.mpr hσ₁.ne
  have hvpos : 0 < 1 + v ^ 2 := by positivity
  change ‖Gamma z‖ ≤ _
  rw [inv_pow, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  field_simp [hσpos.ne']
  have hr : ‖Gamma z‖ * (|σ| * (1 + v ^ 2) ^ 3 / 4 ^ 5) * 4 ^ 5 ≤ K * 4 ^ 5 :=
    mul_le_mul_of_nonneg_right hmult (by positivity)
  nlinarith


/-- LEAF. Ramachandra 1974 page 85, shifting the reflected sample heights.
Inversion permutes the characters and reflection preserves unit spacing.
Class EASY. -/
theorem leaf_reflected_shift_mean_value (q N : ℕ) [NeZero q] (a : ℕ → ℂ)
    (S : DirichletCharacter ℂ q → Finset ℝ) {T : ℝ} (hT : 0 ≤ T) (v : ℝ)
    (hspace : ∀ χ, (↑(S χ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|))
    (hheight : ∀ χ t, t ∈ S χ → |t| ≤ T) :
    (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ,
      ‖characterPolynomial χ⁻¹ a N (-(t + v))‖ ^ 2) ≤
      (4 * Real.pi ^ 3) * ∑ n ∈ Icc 1 N,
        ((q : ℝ) * (T + |v| + 1) + n) * (1 + Real.log n ^ 2) * ‖a n‖ ^ 2 := by
  let b (t : ℝ) := -(t + v)
  let A (ψ : DirichletCharacter ℂ q) := (S ψ⁻¹).image b
  have hb : Function.Injective b := by intro t u h; dsimp [b] at h; linarith
  have hspace' (ψ : DirichletCharacter ℂ q) :
      (↑(A ψ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|) := by
    intro t ht u hu hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    rw [show b x - b y = -(x - y) by dsimp [b]; ring, abs_neg]
    exact hspace ψ⁻¹ hx hy (fun h => hne (congrArg b h))
  have hheight' (ψ : DirichletCharacter ℂ q) (u : ℝ) (hu : u ∈ A ψ) : |u| ≤ T + |v| := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    dsimp [b]
    rw [abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (hheight ψ⁻¹ t ht) le_rfl)
  have h := leaf_sampled_hybrid_mean_value q N a A (by linarith [abs_nonneg v]) hspace' hheight'
  have hreindex :
      (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, ‖characterPolynomial χ⁻¹ a N (b t)‖ ^ 2) =
      ∑ ψ : DirichletCharacter ℂ q, ∑ u ∈ A ψ, ‖characterPolynomial ψ a N u‖ ^ 2 := by
    apply Fintype.sum_equiv (Equiv.inv _)
    intro χ
    change _ = ∑ u ∈ A χ⁻¹, ‖characterPolynomial χ⁻¹ a N u‖ ^ 2
    simp only [A, inv_inv, sum_image hb.injOn]
  exact hreindex.trans_le h


/-- LEAF. Ramachandra 1974 pages 85 and 86, the polynomial energy in
Lemma 6 before integrating the near line. Class MEDIUM. -/
theorem leaf_reflected_head_energy (q : ℕ) [NeZero q] {T σ : ℝ} (hT : 3 ≤ T) (hσ : σ ≤ 0)
    (S : DirichletCharacter ℂ q → Finset ℝ) (v : ℝ)
    (hspace : ∀ χ, (↑(S χ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|))
    (hheight : ∀ χ t, t ∈ S χ → |t| ≤ T) :
    (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ,
      ‖LSeries (fun n : ℕ => if (n : ℝ) ≤ (q : ℝ) * T then χ⁻¹ n * (n.divisors.card : ℂ) else 0)
        (1 - (Thm4.half t + ((σ : ℂ) + v * I)))‖ ^ 2) ≤
      (4 * Real.pi ^ 3) * ((q : ℝ) * T) * (3 + |v|) * (1 + Real.log ((q : ℝ) * T)) ^ 6 := by
  let X : ℝ := (q : ℝ) * T
  let L := 1 + Real.log X
  let N := ⌊X⌋₊
  let a (n : ℕ) : ℂ := (n.divisors.card : ℂ) * (n : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hX : 3 ≤ X := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hX₀ : 0 < X := by linarith
  have hlog := Real.log_nonneg (by linarith : 1 ≤ X)
  have hL₀ : 0 ≤ L := by dsimp [L]; linarith
  have hN : (N : ℝ) ≤ X := Nat.floor_le hX₀.le
  have hN₁ : 1 ≤ N := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    linarith
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsum : (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2 / n) ≤ L ^ 4 := by
    refine (EnergyLogC165.harmonicDivisorMoment_le 2 N).trans ?_
    have hlogN := Real.log_le_log hN₀ hN
    have hlogN₀ := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN₁)
    exact pow_le_pow_left₀ (by linarith) (by dsimp [L]; linarith) 4
  have hterm (n : ℕ) (hn : n ∈ Icc 1 N) :
      ((q : ℝ) * (T + |v| + 1) + n) * (1 + Real.log n ^ 2) * ‖a n‖ ^ 2 ≤
        (X * (3 + |v|) * L ^ 2) * ((n.divisors.card : ℝ) ^ 2 / n) := by
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have hn₀ : 0 < n := (mem_Icc.mp hn).1
    have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast (mem_Icc.mp hn).2) hN
    have hcoef : ‖a n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ 2 / n := by
      dsimp only [a]
      rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hn₀, ofReal_re]
      have hpow := Real.rpow_le_rpow_of_exponent_le hn₁ (show σ - 1 / 2 ≤ -(1 / 2) by linarith)
      have hprod := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n.divisors.card)
      refine (pow_le_pow_left₀ (by positivity) hprod 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul (Nat.cast_nonneg n)]
      rw [show -(1 / 2 : ℝ) * ↑(2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      rw [div_eq_mul_inv]
    have ht' := mul_le_mul_of_nonneg_left (show T + 1 ≤ 2 * T by linarith) (Nat.cast_nonneg q)
    have hqX : (q : ℝ) ≤ X := le_mul_of_one_le_right (Nat.cast_nonneg q) (by linarith)
    have hv := mul_le_mul_of_nonneg_right hqX (abs_nonneg v)
    have hlen : (q : ℝ) * (T + |v| + 1) + n ≤ X * (3 + |v|) := by
      dsimp [X] at ht' hv hnX ⊢
      linarith
    have hlogn := Real.log_le_log (by exact_mod_cast hn₀) hnX
    have hlogn₂ := pow_le_pow_left₀ (Real.log_nonneg hn₁) hlogn 2
    have hlogw : 1 + Real.log n ^ 2 ≤ L ^ 2 := by dsimp [L]; nlinarith
    exact mul_le_mul (mul_le_mul hlen hlogw (by positivity) (by positivity)) hcoef
      (by positivity) (by positivity)
  have hid :
      (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ,
        ‖LSeries (fun n : ℕ => if (n : ℝ) ≤ X then χ⁻¹ n * (n.divisors.card : ℂ) else 0)
          (1 - (Thm4.half t + ((σ : ℂ) + v * I)))‖ ^ 2) =
      ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, ‖characterPolynomial χ⁻¹ a N (-(t + v))‖ ^ 2 := by
    apply sum_congr rfl
    intro χ _
    apply sum_congr rfl
    intro t _
    rw [leaf_reflected_head_polynomial χ hX₀.le t σ v]
  change (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ,
    ‖LSeries (fun n : ℕ => if (n : ℝ) ≤ X then χ⁻¹ n * (n.divisors.card : ℂ) else 0)
      (1 - (Thm4.half t + ((σ : ℂ) + v * I)))‖ ^ 2) ≤ _
  rw [hid]
  apply (leaf_reflected_shift_mean_value q N a S (by linarith) v hspace hheight).trans
  calc
    _ ≤ (4 * Real.pi ^ 3) * ∑ n ∈ Icc 1 N, (X * (3 + |v|) * L ^ 2) * ((n.divisors.card : ℝ) ^ 2 / n) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
    _ ≤ (4 * Real.pi ^ 3) * ((X * (3 + |v|) * L ^ 2) * L ^ 4) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = _ := by change _ = (4 * Real.pi ^ 3) * X * (3 + |v|) * L ^ 6; ring


/-- LEAF. Ramachandra 1974 pages 85 and 86, Hölder for the vertical
integral in Lemma 6. The kernel has an integrable rational majorant.
Class MEDIUM. -/
theorem leaf_weighted_vertical_square (f g : ℝ → ℂ) (hf : Continuous f)
    (hg : AEStronglyMeasurable g volume) {K M : ℝ} (hK : 0 ≤ K)
    (hM : ∀ v, ‖f v‖ ≤ M) (hker : ∀ v, ‖g v‖ ≤ K * ((1 + v ^ 2)⁻¹) ^ 2) :
    Integrable (fun v : ℝ => ((1 + v ^ 2)⁻¹) ^ 3 * ‖f v‖ ^ 2) ∧
      ‖∫ v : ℝ, g v * f v‖ ^ 2 ≤ K ^ 2 *
        (∫ v : ℝ, (1 + v ^ 2)⁻¹) *
        (∫ v : ℝ, ((1 + v ^ 2)⁻¹) ^ 3 * ‖f v‖ ^ 2) := by
  let w (v : ℝ) := (1 + v ^ 2)⁻¹
  let E (v : ℝ) := w v ^ 3 * ‖f v‖ ^ 2
  have hM₀ := (norm_nonneg (f 0)).trans (hM 0)
  have hw : Continuous w := by
    dsimp only [w]
    exact (continuous_const.add (continuous_id.pow 2)).inv₀
      (fun v => show (1 : ℝ) + v ^ 2 ≠ 0 by positivity)
  have hw₀ (v : ℝ) : 0 ≤ w v := by dsimp [w]; positivity
  have hw₁ (v : ℝ) : w v ≤ 1 := inv_le_one_of_one_le₀ (by simp; positivity)
  have hwint : Integrable w := integrable_inv_one_add_sq
  have hp2 (v : ℝ) : w v ^ 2 ≤ w v := by
    rw [pow_two]
    exact mul_le_of_le_one_right (hw₀ v) (hw₁ v)
  have hp3 (v : ℝ) : w v ^ 3 ≤ w v := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (hw₁ v)).trans (hp2 v)
  have hEc : Continuous E := (hw.pow 3).mul (hf.norm.pow 2)
  have hE₀ (v : ℝ) : 0 ≤ E v := by dsimp [E]; positivity
  have hEi : Integrable E := by
    apply (hwint.const_mul (M ^ 2)).mono' hEc.aestronglyMeasurable
    filter_upwards [] with v
    rw [Real.norm_of_nonneg (hE₀ v), mul_comm (M ^ 2)]
    exact mul_le_mul (hp3 v) (pow_le_pow_left₀ (norm_nonneg _) (hM v) 2) (by positivity) (hw₀ v)
  refine ⟨hEi, ?_⟩
  let P (v : ℝ) := w v ^ 2 * ‖f v‖
  have hP₀ (v : ℝ) : 0 ≤ P v := by dsimp [P]; positivity
  have hPc : Continuous P := (hw.pow 2).mul hf.norm
  have hPi : Integrable P := by
    apply (hwint.const_mul M).mono' hPc.aestronglyMeasurable
    filter_upwards [] with v
    rw [Real.norm_of_nonneg (hP₀ v), mul_comm M]
    exact mul_le_mul (hp2 v) (hM v) (norm_nonneg _) (hw₀ v)
  have hgf (v : ℝ) : ‖g v * f v‖ ≤ K * P v := by
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hker v) (norm_nonneg _)
  have hgi : Integrable (fun v => g v * f v) :=
    (hPi.const_mul K).mono' (hg.mul hf.aestronglyMeasurable) (Filter.Eventually.of_forall hgf)
  have hnorm : ‖∫ v, g v * f v‖ ≤ K * ∫ v, P v := by
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hgi.norm (hPi.const_mul K) hgf)
  let a (v : ℝ) := Real.sqrt (w v)
  let b (v : ℝ) := Real.sqrt (w v) * (w v * ‖f v‖)
  have ha₀ (v : ℝ) : 0 ≤ a v := Real.sqrt_nonneg _
  have hb₀ (v : ℝ) : 0 ≤ b v := by dsimp [b]; positivity
  have hac : Continuous a := Real.continuous_sqrt.comp hw
  have hbc : Continuous b := hac.mul (hw.mul hf.norm)
  have ha₂ (v : ℝ) : a v ^ 2 = w v := Real.sq_sqrt (hw₀ v)
  have hb₂ (v : ℝ) : b v ^ 2 = E v := by
    dsimp only [b, E]
    rw [mul_pow, Real.sq_sqrt (hw₀ v), mul_pow]
    ring
  have hab (v : ℝ) : a v * b v = P v := by
    dsimp only [a, b, P]
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw₀ v)]
    ring
  have haLp : MemLp a (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    apply (memLp_two_iff_integrable_sq hac.aestronglyMeasurable).mpr
    simpa only [ha₂] using hwint
  have hbLp : MemLp b (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    apply (memLp_two_iff_integrable_sq hbc.aestronglyMeasurable).mpr
    simpa only [hb₂] using hEi
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall ha₀) (Filter.Eventually.of_forall hb₀) haLp hbLp
  simp only [hab, Real.rpow_two, ha₂, hb₂, ← Real.sqrt_eq_rpow] at hCS
  calc
    _ ≤ (K * ∫ v, P v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (K * (Real.sqrt (∫ v, w v) * Real.sqrt (∫ v, E v))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hK (integral_nonneg hP₀))
        (mul_le_mul_of_nonneg_left hCS hK) 2
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (integral_nonneg hw₀), Real.sq_sqrt (integral_nonneg hE₀)]
      change K ^ 2 * ((∫ v, w v) * (∫ v, E v)) = K ^ 2 * (∫ v, w v) * (∫ v, E v)
      ring


/-- Ramachandra 1974 page 84, multiplier of the finite near-line polynomial. -/
noncomputable def nearWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X t v : ℝ) : ℂ :=
  let w : ℂ := ((-(1 + Real.log X)⁻¹ : ℝ) : ℂ) + v * I
  ((1 / X : ℝ) : ℂ) ^ (-w) * reflectionFactor χ (Thm4.half t + w) ^ 2 * Gamma w

/-- LEAF. Ramachandra 1974 page 85, the Gamma factor and the short
reflection multiplier give an integrable weight on the near line.
Class MEDIUM. -/
theorem leaf_near_weight_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T t v : ℝ, 3 ≤ T → |t| ≤ T →
        ‖nearWeight χ ((q : ℝ) * T) t v‖ ≤
          C * (1 + Real.log ((q : ℝ) * T)) * ((1 + v ^ 2)⁻¹) ^ 2 := by
  obtain ⟨G, hG, hgamma⟩ := leaf_gamma_reflected_decay
  refine ⟨4 * Real.exp 2 * G, by positivity, ?_⟩
  intro q _ χ hχ T t v hT ht
  let X : ℝ := (q : ℝ) * T
  let L : ℝ := 1 + Real.log X
  let σ : ℝ := -L⁻¹
  let w : ℂ := (σ : ℂ) + v * I
  let z : ℂ := Thm4.half t + w
  let R : ℝ := 1 + v ^ 2
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hX : 3 ≤ X := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hX₀ : 0 < X := by linarith
  have hlog : 1 < Real.log X := (Real.lt_log_iff_exp_lt hX₀).mpr
    ((Real.exp_one_lt_d9.trans (by norm_num)).trans_le hX)
  have hL : 2 < L := by dsimp [L]; linarith
  have hL₀ : 0 < L := by linarith
  have hLinv : L⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div, div_le_iff₀ hL₀]; linarith
  have hσ₀ : -(1 / 2 : ℝ) ≤ σ := by dsimp [σ]; linarith
  have hσ₁ : σ < 0 := neg_neg_of_pos (inv_pos.mpr hL₀)
  have hzre : z.re = 1 / 2 + σ := by simp [z, w, Thm4.half]
  have hzim : z.im = t + v := by simp [z, w, Thm4.half]
  have hpow : ‖((1 / X : ℝ) : ℂ) ^ (-w)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    have hw : w.re = σ := by simp [w]
    rw [hw]
    exact Real.rpow_le_one (by positivity) (by rw [div_le_one hX₀]; linarith) (by linarith)
  let A : ℝ := (q : ℝ) * (|z.im| + 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA' : A ≤ (2 * X) * (1 + |v|) := by
    have ht' := (abs_add_le t v).trans (add_le_add ht le_rfl)
    have hheight : |t + v| + 2 ≤ 2 * T * (1 + |v|) := by
      nlinarith [mul_nonneg (show 0 ≤ T - 1 by linarith) (abs_nonneg v)]
    dsimp [A, X]
    rw [hzim]
    exact (mul_le_mul_of_nonneg_left hheight (Nat.cast_nonneg q)).trans_eq (by ring)
  have he₀ : 0 ≤ 2 / L := by positivity
  have he₁ : 2 / L ≤ 1 := (div_le_one hL₀).mpr hL.le
  have hphi : ‖reflectionFactor χ z‖ ^ 2 ≤ 2 * Real.exp 2 * (1 + |v|) := by
    have hphi := leaf_reflection_factor_norm χ hχ (by rw [hzre]; linarith) (by rw [hzre]; linarith)
    have hre : 1 / 2 - z.re = L⁻¹ := by rw [hzre]; dsimp [σ]; ring
    have hphi' := pow_le_pow_left₀ (norm_nonneg _) (show ‖reflectionFactor χ z‖ ≤ A ^ L⁻¹ by
      simpa only [A, hre] using hphi) 2
    apply hphi'.trans
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA, show L⁻¹ * ↑(2 : ℕ) = 2 / L by rw [div_eq_mul_inv]; norm_num; ring]
    refine (Real.rpow_le_rpow hA hA' he₀).trans ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 * X) (by positivity : 0 ≤ 1 + |v|),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hX₀.le]
    have htwo : (2 : ℝ) ^ (2 / L) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he₁
    have hXexp : X ^ (2 / L) ≤ Real.exp 2 := by
      rw [Real.rpow_def_of_pos hX₀, Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ hL₀]
      dsimp [L]
      linarith
    have hv : (1 + |v|) ^ (2 / L) ≤ 1 + |v| := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v] : 1 ≤ 1 + |v|) he₁
    exact mul_le_mul (mul_le_mul htwo hXexp (by positivity) (by positivity)) hv (by positivity) (by positivity)
  have hgamma' : ‖Gamma w‖ ≤ G * L * R⁻¹ ^ 3 := by
    have hg := hgamma σ v (by linarith) hσ₁
    have hσabs : |σ| = L⁻¹ := by rw [abs_of_neg hσ₁]; dsimp [σ]; ring
    simpa only [w, R, hσabs, div_inv_eq_mul] using hg
  have hRv : 1 + |v| ≤ 2 * R := by
    dsimp [R]
    nlinarith [sq_nonneg (|v| - 1), sq_abs v]
  have hR₀ : 0 < R := by dsimp [R]; positivity
  change ‖((1 / X : ℝ) : ℂ) ^ (-w) * reflectionFactor χ z ^ 2 * Gamma w‖ ≤
    (4 * Real.exp 2 * G) * L * R⁻¹ ^ 2
  rw [norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ (1 * (2 * Real.exp 2 * (1 + |v|))) * (G * L * R⁻¹ ^ 3) := by
      exact mul_le_mul (mul_le_mul hpow hphi (by positivity) (by norm_num)) hgamma'
        (norm_nonneg _) (by positivity)
    _ ≤ (1 * (2 * Real.exp 2 * (2 * R))) * (G * L * R⁻¹ ^ 3) := by gcongr
    _ = _ := by field_simp; ring


/-- Ramachandra 1974 pages 84 and 85, the near-line multiplier is continuous
in its vertical variable. The line avoids the Gamma poles. -/
theorem nearWeight_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℝ} (hX : 3 ≤ X) (t : ℝ) : Continuous (nearWeight χ X t) := by
  let L := 1 + Real.log X
  let σ : ℝ := -L⁻¹
  let w (v : ℝ) : ℂ := (σ : ℂ) + v * I
  let z (v : ℝ) := Thm4.half t + w v
  have hX₀ : 0 < X := by linarith
  have hlog : 1 < Real.log X := (Real.lt_log_iff_exp_lt hX₀).mpr
    ((Real.exp_one_lt_d9.trans (by norm_num)).trans_le hX)
  have hL : 2 < L := by dsimp [L]; linarith
  have hL₀ : 0 < L := by linarith
  have hσ₀ : -(1 / 2 : ℝ) < σ := by
    have h := (div_lt_iff₀ hL₀).mpr (show (1 : ℝ) < 1 / 2 * L by linarith)
    dsimp [σ]
    rw [← one_div]
    linarith
  have hσ₁ : σ < 0 := neg_neg_of_pos (inv_pos.mpr hL₀)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hz : Continuous z := continuous_const.add hw
  have hwre (v : ℝ) : (w v).re = σ := by simp [w]
  have hzre (v : ℝ) : (z v).re = 1 / 2 + σ := by simp [z, w, Thm4.half]
  have hG (u : ℝ → ℂ) (hu : Continuous u) (hu₀ : ∀ v, 0 < (u v).re) :
      Continuous (fun v => Gammaℝ (u v)) := by
    simp only [Gammaℝ_def]
    apply Continuous.mul
    · exact Continuous.const_cpow (hu.neg.div_const 2)
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    · have h : Continuous (fun v => u v / 2) := hu.div_const 2
      apply continuous_iff_continuousAt.mpr
      intro v
      exact (hasDerivAt_Gamma_of_re_pos (by rw [div_ofNat_re]; linarith [hu₀ v])).continuousAt.comp
        h.continuousAt
  have hGC (ψ : DirichletCharacter ℂ q) (u : ℝ → ℂ) (hu : Continuous u)
      (hu₀ : ∀ v, 0 < (u v).re) : Continuous (fun v => ψ.gammaFactor (u v)) := by
    by_cases hψ : ψ.Even
    · simpa only [DirichletCharacter.gammaFactor, ite_eq_left hψ] using hG u hu hu₀
    · simp only [DirichletCharacter.gammaFactor, ite_eq_right hψ]
      exact hG _ (hu.add continuous_const) (fun v => by rw [add_re, one_re]; linarith [hu₀ v])
  have hz₀ (v : ℝ) : 0 < (z v).re := by rw [hzre]; linarith
  have hz₁ (v : ℝ) : 0 < (1 - z v).re := by rw [sub_re, one_re, hzre]; linarith
  have hχne (v : ℝ) : χ.gammaFactor (z v) ≠ 0 := by
    unfold DirichletCharacter.gammaFactor
    split_ifs
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (hz₀ v)
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith [hz₀ v])
  have hphi : Continuous (fun v => reflectionFactor χ (z v)) := by
    unfold reflectionFactor
    exact ((Continuous.const_cpow (continuous_const.sub hz) (Or.inl (by exact_mod_cast NeZero.ne q))).mul
      continuous_const).mul ((hGC χ⁻¹ _ (continuous_const.sub hz) hz₁).div (hGC χ z hz hz₀) hχne)
  have hGleft : Continuous (fun v => Gamma (w v)) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    apply (differentiableAt_Gamma _ ?_).continuousAt.comp hw.continuousAt
    intro n he
    have hr := congrArg Complex.re he
    simp only [hwre, neg_re, natCast_re] at hr
    by_cases hn : n = 0
    · simp only [hn, Nat.cast_zero, neg_zero] at hr
      linarith
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
  change Continuous (fun v => ((1 / X : ℝ) : ℂ) ^ (-w v) * reflectionFactor χ (z v) ^ 2 * Gamma (w v))
  exact ((Continuous.const_cpow hw.neg (Or.inl (Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero hX₀.ne')))).mul
    (hphi.pow 2)).mul hGleft


/-- Ramachandra 1974 page 84, Lemma 3, the far line and its tail. -/
noncomputable def reflectedTail {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X t : ℝ) : ℂ :=
  reflectedSquareIntegral χ X t (-(3 / 4)) {n | X < (n : ℝ)}

/-- Ramachandra 1974 page 84, Lemma 3, the near line and its finite head. -/
noncomputable def reflectedHead {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X t : ℝ) : ℂ :=
  reflectedSquareIntegral χ X t (-(1 + Real.log X)⁻¹) {n | (n : ℝ) ≤ X}

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, passage from finite rectangles
 to full vertical lines. An eventual constant boundary integral survives the
 limit when the horizontal integrals vanish. Class EASY. -/
theorem leaf_vertical_difference_of_rectangles {f : ℂ → ℂ} {a b : ℝ} {R : ℂ}
    (ha : Integrable (fun v : ℝ => f ((a : ℂ) + v * I)))
    (hb : Integrable (fun v : ℝ => f ((b : ℂ) + v * I)))
    (hlower : Filter.Tendsto (fun H : ℝ => HIntegral f a b (-H)) Filter.atTop (𝓝 0))
    (hupper : Filter.Tendsto (fun H : ℝ => HIntegral f a b H) Filter.atTop (𝓝 0))
    (hrect : ∀ᶠ H : ℝ in Filter.atTop,
      RectangleIntegral f ((a : ℂ) - I * H) ((b : ℂ) + I * H) = R) :
    VerticalIntegral f b - VerticalIntegral f a = R := by
  have ha' : Filter.Tendsto (fun H : ℝ => VIntegral f a (-H) H) Filter.atTop
      (𝓝 (VerticalIntegral f a)) := by
    exact (intervalIntegral_tendsto_integral ha Filter.tendsto_neg_atTop_atBot
      Filter.tendsto_id).const_smul I
  have hb' : Filter.Tendsto (fun H : ℝ => VIntegral f b (-H) H) Filter.atTop
      (𝓝 (VerticalIntegral f b)) := by
    exact (intervalIntegral_tendsto_integral hb Filter.tendsto_neg_atTop_atBot
      Filter.tendsto_id).const_smul I
  have he (H : ℝ) : RectangleIntegral f ((a : ℂ) - I * H) ((b : ℂ) + I * H) =
      HIntegral f a b (-H) - HIntegral f a b H +
        VIntegral f b (-H) H - VIntegral f a (-H) H := by simp [RectangleIntegral]
  have hlim : Filter.Tendsto (fun H : ℝ => RectangleIntegral f ((a : ℂ) - I * H)
      ((b : ℂ) + I * H)) Filter.atTop (𝓝 (VerticalIntegral f b - VerticalIntegral f a)) := by
    simp only [he]
    simpa only [sub_self, zero_add] using ((hlower.sub hupper).add hb').sub ha'
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hrect))

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, horizontal boundary decay.
 A reciprocal quadratic bound across a fixed strip gives vanishing horizontal
 integrals on both ends. Class EASY. -/
theorem leaf_horizontal_decay {f : ℂ → ℂ} {a b B ε : ℝ} (hab : a ≤ b)
    (h : ∀ᶠ H : ℝ in Filter.atTop, ∀ x ∈ Set.Icc a b,
      ‖f ((x : ℂ) + (ε * H : ℝ) * I)‖ ≤ B * (1 + H ^ 2)⁻¹) :
    Filter.Tendsto (fun H : ℝ => HIntegral f a b (ε * H)) Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ H : ℝ in Filter.atTop,
      ‖HIntegral f a b (ε * H)‖ ≤ (B * |b - a|) * (1 + H ^ 2)⁻¹ := by
    filter_upwards [h] with H hH
    unfold HIntegral
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * (1 + H ^ 2)⁻¹)
      (fun x hx => ?_)).trans_eq (by ring)
    rw [Set.uIoc_of_le hab] at hx
    exact hH x ⟨hx.1.le, hx.2⟩
  have ht : Filter.Tendsto (fun H : ℝ => (B * |b - a|) * (1 + H ^ 2)⁻¹)
      Filter.atTop (𝓝 0) := by
    have hinf : Filter.Tendsto (fun H : ℝ => 1 + H ^ 2) Filter.atTop Filter.atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
    simpa only [mul_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hinf).const_mul (B * |b - a|)
  exact squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hbound ht

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, contour movement without a pole.
Uniform quadratic decay on the closed strip permits an exact shift.
Class EASY. -/
theorem leaf_vertical_shift_holomorphic {f : ℂ → ℂ} {a b B : ℝ} (hab : a ≤ b)
    (holo : ∀ z : ℂ, z.re ∈ Set.Icc a b → DifferentiableAt ℂ f z)
    (bound : ∀ H x : ℝ, x ∈ Set.Icc a b →
      ‖f ((x : ℂ) + H * I)‖ ≤ B * (1 + H ^ 2)⁻¹) :
    (∫ v : ℝ, f ((b : ℂ) + v * I)) = ∫ v : ℝ, f ((a : ℂ) + v * I) := by
  have hint (x : ℝ) (hx : x ∈ Set.Icc a b) : Integrable (fun v : ℝ => f ((x : ℂ) + v * I)) := by
    have hc : Continuous (fun v : ℝ => f ((x : ℂ) + v * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro v
      exact (holo _ (by simpa using hx)).continuousAt.comp (by fun_prop)
    exact (integrable_inv_one_add_sq.const_mul B).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun v => bound v x hx))
  have hrect (H : ℝ) : RectangleIntegral f ((a : ℂ) - I * H) ((b : ℂ) + I * H) = 0 := by
    apply HolomorphicOn.vanishesOnRectangle (U := {z | z.re ∈ Set.Icc a b})
    · exact fun z hz => (holo z hz).differentiableWithinAt
    · intro z hz
      change z.re ∈ Set.Icc a b
      have hz' := (Complex.mem_reProdIm.mp hz).1
      simpa only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul,
        mul_zero, sub_zero, add_zero, Set.uIcc_of_le hab] using hz'
  have hl := leaf_horizontal_decay (ε := -1) hab
    (Filter.Eventually.of_forall (fun H x hx => by
      simpa only [neg_one_mul, neg_sq] using bound (-H) x hx))
  have hu := leaf_horizontal_decay (ε := 1) hab
    (Filter.Eventually.of_forall (fun H x hx => by simpa only [one_mul] using bound H x hx))
  have h := leaf_vertical_difference_of_rectangles
    (hint a ⟨le_rfl, hab⟩) (hint b ⟨hab, le_rfl⟩)
    (by simpa only [neg_one_mul] using hl) (by simpa only [one_mul] using hu)
    (Filter.Eventually.of_forall hrect)
  simp only [VerticalIntegral, smul_eq_mul, sub_eq_zero] at h
  exact mul_left_cancel₀ Complex.I_ne_zero h

/-- Ramachandra 1974 page 84, the reflector is holomorphic to the left of
one. The inverse Gamma factors provide the continuation at their zeros. -/
theorem reflectionFactor_differentiableAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re < 1) : DifferentiableAt ℂ (reflectionFactor χ) z := by
  have hg (w : ℂ) (hw : 0 < w.re) : DifferentiableAt ℂ Gammaℝ w := by
    unfold Gammaℝ
    apply DifferentiableAt.mul
    · exact DifferentiableAt.const_cpow (differentiableAt_id.neg.div_const _)
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    · exact (hasDerivAt_Gamma_of_re_pos (by rw [div_ofNat_re]; linarith)).differentiableAt.comp w
        (differentiableAt_id.div_const _)
  have hnum : DifferentiableAt ℂ (fun w => χ⁻¹.gammaFactor (1 - w)) z := by
    have hsub : DifferentiableAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
    have hsub' : DifferentiableAt ℂ (fun w : ℂ => (1 - w) + 1) z := by fun_prop
    by_cases hχ : χ⁻¹.Even
    · simp only [DirichletCharacter.gammaFactor, ite_eq_left hχ]
      exact (hg _ (by simp; linarith)).comp z hsub
    · simp only [DirichletCharacter.gammaFactor, ite_eq_right hχ]
      exact (hg _ (by simp; linarith)).comp z hsub'
  have hinv : DifferentiableAt ℂ (fun w => (χ.gammaFactor w)⁻¹) z := by
    by_cases hχ : χ.Even
    · simpa only [DirichletCharacter.gammaFactor, ite_eq_left hχ] using
        Complex.differentiable_Gammaℝ_inv.differentiableAt (x := z)
    · simp only [DirichletCharacter.gammaFactor, ite_eq_right hχ]
      have h : DifferentiableAt ℂ ((fun w : ℂ => (Gammaℝ w)⁻¹) ∘ fun w : ℂ => w + 1) z :=
        (Complex.differentiable_Gammaℝ_inv (z + 1)).comp z (by fun_prop)
      exact h
  have hpow : DifferentiableAt ℂ (fun w : ℂ => 1 / 2 - w) z := by fun_prop
  unfold reflectionFactor
  simp only [div_eq_mul_inv]
  exact ((DifferentiableAt.const_cpow hpow
    (Or.inl (by exact_mod_cast NeZero.ne q))).mul (differentiableAt_const _)).mul (hnum.mul hinv)

set_option maxHeartbeats 1000000 in
/-- LEAF. Ramachandra 1974 page 84, Lemma 3, move the finite reflected
head within the pole-free strip. Class MEDIUM. -/
theorem leaf_reflected_head_contour_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {X : ℝ} (hX : 1 ≤ X) (t : ℝ) {a b : ℝ}
    (ha : -(3 / 4 : ℝ) ≤ a) (hab : a ≤ b) (hb : b < 0) :
    reflectedSquareIntegral χ X t b {n | (n : ℝ) ≤ X} =
      reflectedSquareIntegral χ X t a {n | (n : ℝ) ≤ X} := by
  let s := Thm4.half t
  let y := 1 / X
  let P (z : ℂ) := ∑ n ∈ Icc 1 ⌊X⌋₊,
    χ⁻¹ n * (n.divisors.card : ℂ) * (n : ℂ) ^ (s + z - 1)
  let f (z : ℂ) := (y : ℂ) ^ (-z) * (reflectionFactor χ (s + z) ^ 2 * P z * Gamma z)
  have hX₀ : 0 < X := by linarith
  have hy : 0 < y := by dsimp [y]; positivity
  have hs : s.re = 1 / 2 := by simp [s, Thm4.half]
  have hst : s.im = t := by simp [s, Thm4.half]
  have hP (z : ℂ) : P z =
      LSeries (fun n : ℕ => if n ∈ {n : ℕ | (n : ℝ) ≤ X} then
        χ⁻¹ n * (n.divisors.card : ℂ) else 0) (1 - (s + z)) := by
    unfold LSeries
    rw [tsum_eq_sum (s := Icc 1 ⌊X⌋₊)]
    · apply sum_congr rfl
      intro n hn
      have hn₀ : 0 < n := (mem_Icc.mp hn).1
      have hnX := (Nat.le_floor_iff hX₀.le).mp (mem_Icc.mp hn).2
      rw [LSeries.term_of_ne_zero hn₀.ne']
      simp only [Set.mem_ofPred_eq, ite_eq_left hnX, div_eq_mul_inv, ← cpow_neg]
      rw [show -(1 - (s + z)) = s + z - 1 by ring]
    · intro n hn
      by_cases hn₀ : n = 0
      · simp [hn₀]
      · have hnot : ¬ (n : ℝ) ≤ X := by
          intro h
          exact hn (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn₀, (Nat.le_floor_iff hX₀.le).mpr h⟩)
        simp [LSeries.term_of_ne_zero hn₀, hnot]
  have holo (z : ℂ) (hz : z.re ∈ Set.Icc a b) : DifferentiableAt ℂ f z := by
    have hz₁ : (s + z).re < 1 := by rw [add_re, hs]; linarith [hz.2]
    have hP' : DifferentiableAt ℂ P z := by
      dsimp only [P]
      apply DifferentiableAt.fun_sum
      intro n hn
      have hn₀ : 0 < n := (mem_Icc.mp hn).1
      exact (differentiableAt_const _).mul (DifferentiableAt.const_cpow
        (show DifferentiableAt ℂ (fun z : ℂ => s + z - 1) z by fun_prop)
        (Or.inl (by exact_mod_cast hn₀.ne')))
    have hΓ : DifferentiableAt ℂ Gamma z := by
      apply differentiableAt_Gamma
      intro n he
      have hr := congrArg Complex.re he
      simp only [neg_re, natCast_re] at hr
      by_cases hn : n = 0
      · simp [hn] at hr
        linarith [hz.2]
      · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        linarith [hz.1]
    have hΦ := (reflectionFactor_differentiableAt χ hz₁).comp z
      (show DifferentiableAt ℂ (fun u : ℂ => s + u) z by fun_prop)
    exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
      (((hΦ.pow 2).mul hP').mul hΓ)
  obtain ⟨G, hG, hgamma⟩ := leaf_gamma_reflected_decay
  let A : ℝ := (q : ℝ) * (|t| + 2)
  let D : ℝ := ∑ n ∈ Icc 1 ⌊X⌋₊, (n.divisors.card : ℝ)
  let B := 2 * A ^ 2 * D * (G / |b|)
  have hD : 0 ≤ D := sum_nonneg (fun n _ => Nat.cast_nonneg n.divisors.card)
  have hGB : 0 ≤ G / |b| := div_nonneg hG.le (abs_nonneg b)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg A)) hD) hGB
  have hbound (v x : ℝ) (hx : x ∈ Set.Icc a b) :
      ‖f ((x : ℂ) + v * I)‖ ≤ B * (1 + v ^ 2)⁻¹ := by
    let z : ℂ := (x : ℂ) + v * I
    let R : ℝ := 1 + v ^ 2
    have hR : 1 ≤ R := by dsimp [R]; nlinarith [sq_nonneg v]
    have hR₀ : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hz : z.re = x := by simp [z]
    have him : (s + z).im = t + v := by rw [add_im, hst]; simp [z]
    have hRe : (s + z).re = 1 / 2 + x := by rw [add_re, hs, hz]
    have hP' : ‖P z‖ ≤ D := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro n hn
      have hn₀ : 0 < n := (mem_Icc.mp hn).1
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
      have hpow := Real.rpow_le_one_of_one_le_of_nonpos hn1
        (show (s + z - 1).re ≤ 0 by rw [sub_re, one_re, hRe]; linarith [hx.2])
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hn₀]
      calc
        _ ≤ ‖χ⁻¹ n‖ * (n.divisors.card : ℝ) * 1 := by gcongr
        _ ≤ _ := by rw [mul_one]; exact mul_le_of_le_one_left (by positivity) (χ⁻¹.norm_le_one _)
    have hy' : ‖(y : ℂ) ^ (-z)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, neg_re, hz]
      exact Real.rpow_le_one (by linarith) (by dsimp [y]; exact div_le_one_of_le₀ hX hX₀.le)
        (by linarith [hx.2])
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hbase : 1 ≤ (q : ℝ) * (|(s + z).im| + 2) := by nlinarith [abs_nonneg (s + z).im]
    have hbase₂ : (q : ℝ) * (|(s + z).im| + 2) ≤ A * (1 + |v|) := by
      rw [him]
      have hh : |t + v| + 2 ≤ (|t| + 2) * (1 + |v|) := by
        nlinarith [abs_add_le t v, abs_nonneg v, mul_nonneg (abs_nonneg t) (abs_nonneg v)]
      exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q)).trans_eq (by dsimp [A]; ring)
    have hΦ : ‖reflectionFactor χ (s + z)‖ ≤ A * (1 + |v|) := by
      refine (leaf_reflection_factor_norm χ hχ (by rw [hRe]; linarith [hx.1])
        (by rw [hRe]; linarith [hx.2])).trans ?_
      exact (Real.rpow_le_self_of_one_le hbase (by rw [hRe]; linarith [hx.1])).trans hbase₂
    have hΦ₂ : ‖reflectionFactor χ (s + z)‖ ^ 2 ≤ 2 * A ^ 2 * R := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hΦ 2).trans ?_
      rw [mul_pow]
      have hh : (1 + |v|) ^ 2 ≤ 2 * R := by
        dsimp [R]
        nlinarith [sq_nonneg (|v| - 1), sq_abs v]
      exact (mul_le_mul_of_nonneg_left hh (sq_nonneg A)).trans_eq (by ring)
    have hΓ : ‖Gamma z‖ ≤ (G / |b|) * R⁻¹ ^ 3 := by
      have hx₀ : x < 0 := hx.2.trans_lt hb
      have hr : |b| ≤ |x| := by rw [abs_of_neg hb, abs_of_neg hx₀]; linarith [hx.2]
      exact (hgamma x v (ha.trans hx.1) hx₀).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hG.le (abs_pos.mpr hb.ne) hr) (by positivity))
    have hΦR : 0 ≤ 2 * A ^ 2 * R := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg A)) hR₀.le
    have hΓR : 0 ≤ (G / |b|) * R⁻¹ ^ 3 := mul_nonneg hGB (pow_nonneg (inv_nonneg.mpr hR₀.le) _)
    change ‖f z‖ ≤ B * R⁻¹
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ 1 * (2 * A ^ 2 * R * D * ((G / |b|) * R⁻¹ ^ 3)) :=
        mul_le_mul hy' (mul_le_mul (mul_le_mul hΦ₂ hP' (norm_nonneg _) hΦR)
          hΓ (norm_nonneg _) (mul_nonneg hΦR hD))
          (mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (norm_nonneg _)) (by norm_num)
      _ = B * R⁻¹ ^ 2 := by
        have he : R * R⁻¹ ^ 3 = R⁻¹ ^ 2 := by field_simp [hR₀.ne']
        dsimp only [B]
        linear_combination (2 * A ^ 2 * D * (G / |b|)) * he
      _ ≤ _ := by
        have hr : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
        have hi := mul_le_of_le_one_right (inv_nonneg.mpr hR₀.le) hr
        rw [← pow_two] at hi
        exact mul_le_mul_of_nonneg_left hi hB
  have he {σ : ℝ} : reflectedSquareIntegral χ X t σ {n | (n : ℝ) ≤ X} =
      (1 / (2 * Real.pi) : ℝ) • ∫ v : ℝ, f ((σ : ℂ) + v * I) := by
    unfold reflectedSquareIntegral mellinInv
    simp only [f, hP, s, y, smul_eq_mul]
  rw [he, he, leaf_vertical_shift_holomorphic hab holo hbound]

/-- LEAF. Ramachandra 1974 pages 84 and 85, Lemma 3, exponential truncation.
The right-line Mellin series above its finite cutoff has error at most
an absolute constant times X to the minus two. Class MEDIUM. -/
theorem leaf_main_mellin_truncation :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (X t : ℝ), 3 ≤ X →
      ‖mellinInv 2 (fun w => χ.LFunction (Thm4.half t + w) ^ 2 * Gamma w) (1 / X) -
        smoothedSquare χ X t‖ ≤ C / X ^ 2 := by
  have hseries : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  let B := ∑' n : ℕ, 1 / (n : ℝ) ^ (2 : ℕ)
  have hB : 0 ≤ B := tsum_nonneg (fun _ => by positivity)
  refine ⟨48 * Real.exp 8 * (B + 1), by positivity, ?_⟩
  intro q _ χ X t hX
  let s := Thm4.half t
  let L := 1 + Real.log X
  let N := ⌊X * L ^ 2⌋₊
  let a (n : ℕ) : ℂ := LSeries.term (fun n : ℕ => χ n * (n.divisors.card : ℂ)) s n *
    (Real.exp (-((n : ℝ) * (1 / X))) : ℂ)
  let b (n : ℕ) : ℂ := if n ∈ Icc 1 N then 0 else a n
  have hX₀ : 0 < X := by linarith
  have hs : s.re = 1 / 2 := by simp [s, Thm4.half]
  have hbnd (n : ℕ) : ‖b n‖ ≤ (48 * Real.exp 8 / X ^ 2) * (1 / (n : ℝ) ^ (2 : ℕ)) := by
    by_cases hmem : n ∈ Icc 1 N
    · simp only [b, ite_eq_left hmem, norm_zero]
      positivity
    by_cases hn : n = 0
    · subst n
      simp [b, a]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn₀ : (0 : ℝ) < n := by linarith
    have hcut : X * L ^ 2 < (n : ℝ) := by
      by_contra! he
      exact hmem (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, Nat.le_floor he⟩)
    let u := (n : ℝ) / (2 * X)
    have hu₀ : 0 ≤ u := by dsimp [u]; positivity
    have hu : L ^ 2 / 2 ≤ u := by
      dsimp [u]
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    have hexp : u ^ 3 * Real.exp (-u) ≤ 6 := by
      have he := Real.pow_div_factorial_le_exp u hu₀ 3
      have hp := mul_le_mul_of_nonneg_right he (Real.exp_pos (-u)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hp
      norm_num [Nat.factorial] at hp
      linarith
    have hpoly : (n : ℝ) ^ 3 * Real.exp (-u) ≤ 48 * X ^ 3 := by
      have hp := mul_le_mul_of_nonneg_left hexp (show 0 ≤ (2 * X) ^ 3 by positivity)
      have he : (2 * X) ^ 3 * (u ^ 3 * Real.exp (-u)) = (n : ℝ) ^ 3 * Real.exp (-u) := by
        dsimp [u]
        field_simp
      rw [he] at hp
      linarith
    have ht : X ^ 3 * Real.exp (-u) ≤ Real.exp 8 / X ^ 2 := by
      have he : X ^ 5 * Real.exp (-u) ≤ Real.exp 8 := by
        have hpow : X ^ 5 = Real.exp (5 * Real.log X) := by
          simpa only [Nat.cast_ofNat, Real.exp_log hX₀] using
            (Real.exp_nat_mul (Real.log X) 5).symm
        rw [hpow, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [L] at hu
        nlinarith [sq_nonneg (Real.log X - 4)]
      apply (le_div_iff₀ (by positivity)).mpr
      linear_combination he
    have hden : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hcoef : ‖LSeries.term (fun n : ℕ => χ n * (n.divisors.card : ℂ)) s n‖ ≤ n := by
      rw [LSeries.term_of_ne_zero hn, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos
        (Nat.pos_of_ne_zero hn), hs, Complex.norm_natCast]
      apply (div_le_iff₀ (by positivity)).mpr
      have hd : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
      have hc : ‖χ n‖ * (n.divisors.card : ℝ) ≤ n :=
        (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans hd
      exact hc.trans (le_mul_of_one_le_right (by positivity) hden)
    have he : -((n : ℝ) * (1 / X)) = -u + -u := by dsimp [u]; ring
    simp only [b, ite_eq_right hmem, a, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      he, Real.exp_add]
    calc
      _ ≤ (n : ℝ) * (Real.exp (-u) * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = ((n : ℝ) ^ 3 * Real.exp (-u)) * Real.exp (-u) / (n : ℝ) ^ 2 := by field_simp
      _ ≤ (48 * X ^ 3) * Real.exp (-u) / (n : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by
        rw [show 48 * X ^ 3 * Real.exp (-u) = 48 * (X ^ 3 * Real.exp (-u)) by ring]
        convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 48))
          (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2) using 1
        ring
  have hbs : Summable (fun n => ‖b n‖) :=
    (hseries.mul_left _).of_nonneg_of_le (fun n => norm_nonneg _) hbnd
  have hterm (n : ℕ) (hn : n ∈ Icc 1 N) :
      a n = (((n.divisors.card : ℝ) / Real.sqrt n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * χ n *
        exp (-((Real.log n * t : ℝ) : ℂ) * I) := by
    have hn₀ : 0 < n := (mem_Icc.mp hn).1
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn₀.ne'
    have hs' : s = 1 / 2 + (t : ℂ) * I := by simp [s, Thm4.half]
    have hroot : (n : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt n : ℂ) := by
      rw [Real.sqrt_eq_rpow]
      simpa only [Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
        (Complex.ofReal_cpow hnR (1 / 2)).symm
    have harg : -((n : ℝ) * (1 / X)) = -(n : ℝ) / X := by ring
    have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log hnR]
    have hphase : (n : ℂ) ^ (-(t : ℂ) * I) = exp (-((Real.log n * t : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_def_of_ne_zero hnC, hlog]
      congr 1
      push_cast
      ring
    dsimp [a]
    rw [LSeries.term_of_ne_zero hn₀.ne', hs', cpow_add _ _ hnC, hroot, div_eq_mul_inv,
      mul_inv_rev, ← cpow_neg, ← neg_mul, hphase, harg]
    push_cast
    ring
  have hb : Summable b := hbs.of_norm
  let c (n : ℕ) := if n ∈ Icc 1 N then a n else 0
  have hsumc : (∑ n ∈ Icc 1 N, c n) = ∑ n ∈ Icc 1 N, a n :=
    sum_congr rfl (fun n hn => ite_eq_left hn)
  have hfin : HasSum c (∑ n ∈ Icc 1 N, a n) := by
    rw [← hsumc]
    exact hasSum_sum_of_ne_finset_zero (fun n hn => ite_eq_right hn)
  have hac : HasSum a ((∑ n ∈ Icc 1 N, a n) + ∑' n, b n) := by
    have he : (fun n => c n + b n) = a := by
      funext n
      by_cases hh : n ∈ Icc 1 N
      · simp only [c, b, ite_eq_left hh, add_zero]
      · simp only [c, b, ite_eq_right hh, zero_add]
    exact Eq.mp (congrArg (fun f : ℕ → ℂ => HasSum f
      ((∑ n ∈ Icc 1 N, a n) + ∑' n, b n)) he) (hfin.add hb.hasSum)
  have hsm : smoothedSquare χ X t = ∑ n ∈ Icc 1 N, a n := by
    unfold smoothedSquare characterPolynomial
    exact sum_congr rfl (fun n hn => (hterm n hn).symm)
  have hs' : (-1 : ℝ) < s.re := by rw [hs]; norm_num
  rw [leaf_mellin_dirichlet_square χ hs' (by positivity : 0 < 1 / X),
    show (∑' n : ℕ, _) = _ from hac.tsum_eq, hsm, add_sub_cancel_left]
  calc
    _ ≤ ∑' n, ‖b n‖ := norm_tsum_le_tsum_norm hbs
    _ ≤ (48 * Real.exp 8 / X ^ 2) * B := by
      rw [← tsum_mul_left]
      exact hbs.tsum_le_tsum hbnd (hseries.mul_left _)
    _ ≤ _ := by
      rw [show 48 * Real.exp 8 * (B + 1) / X ^ 2 = (48 * Real.exp 8 / X ^ 2) * (B + 1) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- LEAF. Ramachandra 1974 page 84, growth of the regular part across the
first Mellin rectangle. The fixed-conductor bound is linear in height.
Class MEDIUM. -/
theorem leaf_regular_part_mellin_strip (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -(1 / 4 : ℝ) ≤ z.re → z.re ≤ 5 / 4 →
      ‖Decomp530a.regularPart χ z‖ ≤ C * (|z.im| + 1) := by
  let δ : ℝ := 1 / 4
  have hδ : 0 < δ := by norm_num [δ]
  have hδ' : δ < 1 / 2 := by norm_num [δ]
  obtain ⟨G, hG, hgamma⟩ := Decomp530a.gamma_quotient_uniform hδ hδ'
  obtain ⟨K, hK, hint⟩ := Decomp530a.weighted_strip_interpolation_finite_order hδ hδ'
  let B : ℝ := 4 * G * (1 + 1 / δ)
  let A : ℝ := B + 2 + 2 / δ
  have hA : 0 < A := by dsimp [A, B]; positivity
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hleft (u : ℝ) : ‖Decomp530a.regularPart χ (((-δ : ℝ) : ℂ) + u * I)‖ ≤
      A * ((q : ℝ) * (|u| + 2)) ^ (1 / 2 + δ) := by
    let z : ℂ := ((-δ : ℝ) : ℂ) + u * I
    have hz : z.re = -δ := by simp [z]
    have hne : z ≠ 1 := by
      intro h
      have hr := congrArg Complex.re h
      rw [hz, one_re] at hr
      linarith
    have hd : 1 ≤ ‖z - 1‖ := by
      have hd := Complex.abs_re_le_norm (z - 1)
      rw [sub_re, one_re, hz, abs_of_nonpos (by linarith)] at hd
      linarith
    have hp : 1 / ‖z - 1‖ ≤ 1 := by
      rwa [div_le_iff₀ (by linarith : 0 < ‖z - 1‖), one_mul]
    have hbase : 1 ≤ (q : ℝ) * (|u| + 2) := by nlinarith [abs_nonneg u]
    have hpow := Real.one_le_rpow hbase (show 0 ≤ 1 / 2 + δ by positivity)
    have hL := Decomp530a.all_character_left_bound hδ hG.le hgamma χ u
    change ‖χ.LFunction z‖ ≤ B * ((q : ℝ) * (|u| + 2)) ^ (1 / 2 + δ) at hL
    have hR := (Decomp530a.pole_norm_bounds χ hne).1
    change ‖Decomp530a.regularPart χ z‖ ≤ _
    refine (hR.trans (add_le_add hL hp)).trans ?_
    have hBA : B + 1 ≤ A := by dsimp [A]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ.le]
    nlinarith [mul_le_mul_of_nonneg_right hBA (zero_le_one.trans hpow)]
  have hright (u : ℝ) : ‖Decomp530a.regularPart χ (((1 + δ : ℝ) : ℂ) + u * I)‖ ≤ A := by
    refine (Decomp530a.regularPart_right_bound hδ χ u).trans ?_
    dsimp [A, B]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hG.le)
      (by positivity : 0 ≤ 1 + 1 / δ)]
  refine ⟨K * A * q, by positivity, ?_⟩
  intro z hz₁ hz₂
  have H := hint (q : ℝ) A hq hA (Decomp530a.regularPart χ) (Decomp530a.regularPart_entire χ)
    (Decomp530a.leaf_regularPart_finite_order_growth hδ hδ' χ)
    hleft hright z.re z.im hz₁ (by dsimp [δ]; linarith)
  rw [Complex.re_add_im] at H
  have hbase : 1 ≤ (q : ℝ) * (|z.im| + 1) := by nlinarith [abs_nonneg z.im]
  have hexp : (1 + δ - z.re) / 2 ≤ 1 := by dsimp [δ]; linarith
  calc
    _ ≤ (K * A) * ((q : ℝ) * (|z.im| + 1)) := H.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hbase hexp) (by positivity))
    _ = _ := by ring

/-- LEAF. Ramachandra 1974 page 84, horizontal Gamma decay. Six
recurrences give a reciprocal cubic bound in one plus the square of
the ordinate, uniformly across the first rectangle. Class MEDIUM. -/
theorem leaf_gamma_mellin_horizontal :
    ∃ C : ℝ, 0 < C ∧ ∀ σ v : ℝ, -(3 / 4 : ℝ) ≤ σ → σ ≤ 2 → 1 ≤ |v| →
      ‖Gamma ((σ : ℂ) + v * I)‖ ≤ C * (1 + v ^ 2)⁻¹ ^ 3 := by
  obtain ⟨G, hG, hstrip⟩ := Decomp560a.Gamma_bounded_on_positive_strip
    (a := 5) (b := 8) (by norm_num) (by norm_num)
  refine ⟨8 * G, by positivity, ?_⟩
  intro σ v hσ₁ hσ₂ hv
  let z : ℂ := (σ : ℂ) + v * I
  have hre : z.re = σ := by simp [z]
  have him (k : ℕ) : (z + k).im = v := by simp [z]
  have hnorm (k : ℕ) : |v| ≤ ‖z + k‖ := by
    rw [← him k]
    exact Complex.abs_im_le_norm _
  have hne (k : ℕ) : z + k ≠ 0 := by
    intro he
    have hh := hnorm k
    rw [he, norm_zero] at hh
    linarith
  have hprod (k : ℕ) : ‖Gamma (z + k)‖ = ‖Gamma z‖ * ∏ j ∈ range k, ‖z + j‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ (hne k), norm_mul, ih, prod_range_succ]
      ring
  have hmajor : |v| ^ 6 ≤ ∏ j ∈ range 6, ‖z + j‖ := by
    rw [← Finset.card_range 6, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hnorm j)
  have hΓ : ‖Gamma (z + 6)‖ ≤ G := by
    apply hstrip <;> norm_num [hre] <;> linarith
  rw [show (z + (6 : ℂ)) = z + ((6 : ℕ) : ℂ) by norm_num, hprod] at hΓ
  have hvs : 1 ≤ v ^ 2 := by nlinarith [sq_abs v, sq_nonneg (|v| - 1)]
  have hvpow : (1 + v ^ 2) ^ 3 ≤ 8 * |v| ^ 6 := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + v ^ 2)
      (by linarith : 1 + v ^ 2 ≤ 2 * v ^ 2) 3
    have he : |v| ^ 6 = (v ^ 2) ^ 3 := by rw [← sq_abs v]; ring
    rw [he]
    nlinarith
  change ‖Gamma z‖ ≤ _
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left hvpow (norm_nonneg (Gamma z))
  have hh := (mul_le_mul_of_nonneg_left hmajor (norm_nonneg (Gamma z))).trans hΓ
  linarith

/-- LEAF. Ramachandra 1974 page 86, divisor energy for the far line.
A shifted harmonic sum of the squared divisor count is bounded by the
fourth power of the real p-series majorant. Class MEDIUM. -/
theorem leaf_shifted_divisor_square_budget {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-s)) ∧
    (∑' n : ℕ, (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-s)) ≤ (1 + 1 / (s - 1)) ^ 4 := by
  let f (n : ℕ) : ℂ := n.divisors.card
  let g := LSeries.convolution f f
  let ζ := (1 : DirichletCharacter ℂ 1).LFunction (s : ℂ)
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have hχ (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  have hF : LSeriesHasSum f (s : ℂ) (ζ ^ 2) := by
    simpa only [f, ζ, hχ, one_mul] using
      leaf_square_dirichlet_series (1 : DirichletCharacter ℂ 1) hs'
  have hG : LSeriesHasSum g (s : ℂ) (ζ ^ 2 * ζ ^ 2) := hF.convolution hF
  have hsum : HasSum (fun n => (LSeries.term g (s : ℂ) n).re) (ζ ^ 2 * ζ ^ 2).re :=
    hG.map Complex.reCLM Complex.reCLM.continuous
  have hcoef (n : ℕ) : (n.divisors.card : ℝ) ^ 2 ≤ (g n).re := by
    have heq : (g n).re = ∑ p ∈ n.divisorsAntidiagonal,
        (p.1.divisors.card : ℝ) * (p.2.divisors.card : ℝ) := by
      simp [g, f, LSeries.convolution_def, Complex.mul_re]
    rw [heq]
    calc
      _ = ∑ _p ∈ n.divisorsAntidiagonal, (n.divisors.card : ℝ) := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (n.divisors.card : ℝ)), sum_const,
          nsmul_eq_mul, pow_two]
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        have h := EnergyLogC165.card_divisors_mul_le p.1 p.2
        rw [(Nat.mem_divisorsAntidiagonal.mp hp).1] at h
        exact_mod_cast h
  have hmajor (n : ℕ) :
      (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-s) ≤ (LSeries.term g (s : ℂ) n).re := by
    by_cases hn : n = 0
    · simp [hn]
    have heq : (LSeries.term g (s : ℂ) n).re = (g n).re * (n : ℝ) ^ (-s) := by
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp [Complex.mul_re]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hcoef n) (by positivity)
  have hS := hsum.summable.of_nonneg_of_le (fun n => by positivity) hmajor
  refine ⟨hS, (hS.tsum_le_tsum hmajor hsum.summable).trans ?_⟩
  rw [hsum.tsum_eq]
  refine (Complex.re_le_norm _).trans ?_
  have hz : ‖ζ‖ ≤ 1 + 1 / (s - 1) := Repair499Euler.LFunction_norm_le _ hs'
  rw [norm_mul, norm_pow, ← pow_add]
  exact pow_le_pow_left₀ (norm_nonneg ζ) hz 4

/-- LEAF. Ramachandra 1974 pages 85 and 86, extension of the reflected
hybrid estimate from finite cutoffs to an absolutely convergent series.
Class MEDIUM. -/
theorem leaf_summable_reflected_mean_value (q : ℕ) [NeZero q] (a : ℕ → ℂ)
    (ha₀ : a 0 = 0) (ha : Summable (fun n => ‖a n‖))
    (S : DirichletCharacter ℂ q → Finset ℝ) {T : ℝ} (hT : 0 ≤ T) (v : ℝ)
    (hspace : ∀ χ, (↑(S χ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|))
    (hheight : ∀ χ t, t ∈ S χ → |t| ≤ T)
    (henergy : Summable (fun n : ℕ =>
      ((q : ℝ) * (T + |v| + 1) + n) * (1 + Real.log n ^ 2) * ‖a n‖ ^ 2)) :
    (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ,
      ‖∑' n : ℕ, a n * χ⁻¹ n * exp (((Real.log n * (t + v) : ℝ) : ℂ) * I)‖ ^ 2) ≤
      (4 * Real.pi ^ 3) * ∑' n : ℕ,
        ((q : ℝ) * (T + |v| + 1) + n) * (1 + Real.log n ^ 2) * ‖a n‖ ^ 2 := by
  let f (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :=
    a n * χ⁻¹ n * exp (((Real.log n * (t + v) : ℝ) : ℂ) * I)
  let E (n : ℕ) := ((q : ℝ) * (T + |v| + 1) + n) * (1 + Real.log n ^ 2) * ‖a n‖ ^ 2
  have hE₀ (n : ℕ) : 0 ≤ E n := by dsimp [E]; positivity
  have hlim (χ : DirichletCharacter ℂ q) (t : ℝ) :
      Filter.Tendsto (fun N => characterPolynomial χ⁻¹ a N (-(t + v))) Filter.atTop
        (nhds (∑' n, f χ t n)) := by
    have hnorm (n : ℕ) : ‖f χ t n‖ ≤ ‖a n‖ := by
      dsimp only [f]
      rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (χ⁻¹.norm_le_one _)
    have hsum : Summable (f χ t) := ha.of_norm_bounded hnorm
    have hcut (N : ℕ) : characterPolynomial χ⁻¹ a N (-(t + v)) = ∑ n ∈ range (N + 1), f χ t n := by
      unfold characterPolynomial
      have hsub : Icc 1 N ⊆ range (N + 1) := by
        intro n hn
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
      have hf₀ (n : ℕ) (hn : n ∈ range (N + 1)) (hn' : n ∉ Icc 1 N) : f χ t n = 0 := by
        have hnN := mem_range.mp hn
        have h : n = 0 := by
          by_contra h'
          exact hn' (mem_Icc.mpr ⟨Nat.pos_of_ne_zero h', Nat.le_of_lt_succ hnN⟩)
        simp [f, h, ha₀]
      rw [← sum_subset hsub hf₀]
      apply sum_congr rfl
      intro n _
      dsimp only [f]
      congr 2
      push_cast
      ring
    simp_rw [hcut]
    exact hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have H :
      Filter.Tendsto
        (fun N => ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ,
          ‖characterPolynomial χ⁻¹ a N (-(t + v))‖ ^ 2) Filter.atTop
        (nhds (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, ‖∑' n, f χ t n‖ ^ 2)) :=
    tendsto_finsetSum _ (fun χ _ => tendsto_finsetSum _ (fun t _ => (hlim χ t).norm.pow 2))
  change (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, ‖∑' n, f χ t n‖ ^ 2) ≤ _
  apply le_of_tendsto' H
  intro N
  exact (leaf_reflected_shift_mean_value q N a S hT v hspace hheight).trans
    (mul_le_mul_of_nonneg_left (henergy.sum_le_tsum (Icc 1 N) (fun n _ => hE₀ n)) (by positivity))

/-- LEAF. Ramachandra 1974 pages 85 and 86, divisor energy in Lemma 5.
A small shift of the exponent controls the full tail by the same
logarithmic scale as the dyadic summation. Class MEDIUM. -/
theorem leaf_reflected_tail_budget (q : ℕ) [NeZero q] {T : ℝ} (hT : 3 ≤ T) (v : ℝ) :
    let X := (q : ℝ) * T
    let L := 1 + Real.log X
    let E (n : ℕ) := if X < (n : ℝ) then
      ((q : ℝ) * (T + |v| + 1) + n) * (1 + Real.log n ^ 2) *
        ((n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-(5 / 2 : ℝ))) else 0
    Summable E ∧ (∑' n, E n) ≤ 729 * Real.exp 1 * X ^ (-(1 / 2 : ℝ)) * (3 + |v|) * L ^ 6 := by
  let X : ℝ := (q : ℝ) * T
  let L := 1 + Real.log X
  let δ := L⁻¹
  let E (n : ℕ) := if X < (n : ℝ) then
    ((q : ℝ) * (T + |v| + 1) + n) * (1 + Real.log n ^ 2) *
      ((n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-(5 / 2 : ℝ))) else 0
  let a (n : ℕ) := (n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-(1 + δ / 2))
  let B : ℝ := 9 * Real.exp 1 * X ^ (-(1 / 2 : ℝ)) * (3 + |v|) * L ^ 2
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hX : 3 ≤ X := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hX₀ : 0 < X := by linarith
  have hlog : 1 < Real.log X := (Real.lt_log_iff_exp_lt hX₀).mpr
    ((Real.exp_one_lt_d9.trans (by norm_num)).trans_le hX)
  have hL : 2 < L := by dsimp [L]; linarith
  have hL₀ : 0 < L := by linarith
  have hL₂ : 1 ≤ L ^ 2 := one_le_pow₀ (by linarith)
  have hδ₀ : 0 < δ := inv_pos.mpr hL₀
  have hδ₁ : δ ≤ 1 / 2 := by dsimp [δ]; rw [inv_eq_one_div, div_le_iff₀ hL₀]; linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoint (n : ℕ) : E n ≤ B * a n := by
    by_cases hn : X < (n : ℝ)
    · have hn₀ : (0 : ℝ) < n := hX₀.trans hn
      have hn₁ : (1 : ℝ) ≤ n := by linarith
      have hqX : (q : ℝ) ≤ X := le_mul_of_one_le_right (Nat.cast_nonneg q) (by linarith)
      have hqT := mul_le_mul_of_nonneg_left (show T + 1 ≤ 2 * T by linarith) (Nat.cast_nonneg q)
      have hqv := mul_le_mul_of_nonneg_right hqX (abs_nonneg v)
      have hlen : (q : ℝ) * (T + |v| + 1) + n ≤ n * (3 + |v|) := by
        have h := mul_le_mul_of_nonneg_right hn.le (by positivity : 0 ≤ 2 + |v|)
        dsimp [X] at hqT hqv h
        linarith
      have hlogn := Real.log_nonneg hn₁
      have hlogn₂ : Real.log n ^ 2 ≤ (8 * L ^ 2) * (n : ℝ) ^ (δ / 2) := by
        have hh := Real.pow_div_factorial_le_exp (Real.log n / (2 * L))
          (by positivity) 2
        norm_num [Nat.factorial] at hh
        have he : Real.exp (Real.log n / (2 * L)) = (n : ℝ) ^ (δ / 2) := by
          rw [Real.rpow_def_of_pos hn₀]
          congr 1
          dsimp [δ]
          field_simp
        calc
          _ = (8 * L ^ 2) * ((Real.log n / (2 * L)) ^ 2 / 2) := by field_simp; ring
          _ ≤ _ := by rw [← he]; exact mul_le_mul_of_nonneg_left hh (by positivity)
      have hlogw : 1 + Real.log n ^ 2 ≤ (9 * L ^ 2) * (n : ℝ) ^ (δ / 2) := by
        have he := Real.one_le_rpow hn₁ (by positivity : 0 ≤ δ / 2)
        have hh := mul_le_mul hL₂ he (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ L ^ 2)
        nlinarith
      have hscale : (n : ℝ) ^ (-(1 / 2 : ℝ) + δ) ≤ Real.exp 1 * X ^ (-(1 / 2 : ℝ)) := by
        refine (Real.rpow_le_rpow_of_nonpos hX₀ hn.le (by linarith)).trans ?_
        rw [Real.rpow_add hX₀]
        have hXδ : X ^ δ ≤ Real.exp 1 := by
          rw [Real.rpow_def_of_pos hX₀, Real.exp_le_exp]
          dsimp [δ]
          rw [← div_eq_mul_inv, div_le_iff₀ hL₀, one_mul]
          dsimp [L]
          linarith
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hXδ
          (Real.rpow_nonneg hX₀.le (-(1 / 2 : ℝ)))
      have hcombine :
          (n : ℝ) * (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-(5 / 2 : ℝ)) =
            (n : ℝ) ^ (-(1 / 2 : ℝ) + δ) * (n : ℝ) ^ (-(1 + δ / 2)) := by
        conv_lhs => enter [1, 1]; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
        congr 1
        ring
      dsimp only [E]
      rw [ite_eq_left hn]
      calc
        _ ≤ (n * (3 + |v|)) * ((9 * L ^ 2) * (n : ℝ) ^ (δ / 2)) *
            ((n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hlen hlogw (by positivity) (by positivity)) (by positivity)
        _ = (9 * (3 + |v|) * L ^ 2) * ((n : ℝ) ^ (-(1 / 2 : ℝ) + δ) * a n) := by
          dsimp [a]
          linear_combination (9 * (3 + |v|) * L ^ 2 * (n.divisors.card : ℝ) ^ 2) * hcombine
        _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale (by dsimp [a]; positivity))
          (by positivity)).trans_eq (by dsimp [B]; ring)
    · simp only [E, ite_eq_right hn]
      exact mul_nonneg hB (by dsimp [a]; positivity)
  have hE₀ (n : ℕ) : 0 ≤ E n := by dsimp [E]; split_ifs <;> positivity
  obtain ⟨ha, haBound⟩ := leaf_shifted_divisor_square_budget (s := 1 + δ / 2) (by linarith)
  have hEsum : Summable E :=
    (ha.mul_left B).of_nonneg_of_le hE₀ hpoint
  refine ⟨hEsum, (hEsum.tsum_le_tsum hpoint (ha.mul_left B)).trans ?_⟩
  rw [tsum_mul_left]
  have hZ : (1 + 1 / ((1 + δ / 2) - 1)) ^ 4 ≤ (3 * L) ^ 4 := by
    rw [add_sub_cancel_left, show 1 / (δ / 2) = 2 * L by dsimp [δ]; field_simp]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  refine (mul_le_mul_of_nonneg_left (haBound.trans hZ) hB).trans_eq ?_
  change _ = 729 * Real.exp 1 * X ^ (-(1 / 2 : ℝ)) * (3 + |v|) * L ^ 6
  dsimp only [B]
  ring

/-- Ramachandra 1974 page 84, Lemma 3, coefficients on the far line. -/
noncomputable def farCoefficient (X : ℝ) (n : ℕ) : ℂ :=
  if X < (n : ℝ) then (n.divisors.card : ℂ) * (n : ℂ) ^ ((-(5 / 4) : ℝ) : ℂ) else 0

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, the far reflected series.
It is the absolutely convergent Fourier series of the fixed coefficients
with the inverse character. Class EASY. -/
theorem leaf_reflected_tail_series {q : ℕ} (χ : DirichletCharacter ℂ q)
    {X : ℝ} (hX : 0 ≤ X) (t v : ℝ) :
    LSeries (fun n : ℕ => if X < (n : ℝ) then χ⁻¹ n * (n.divisors.card : ℂ) else 0)
      (1 - (Thm4.half t + (((-(3 / 4) : ℝ) : ℂ) + v * I))) =
    ∑' n : ℕ, farCoefficient X n * χ⁻¹ n * exp (((Real.log n * (t + v) : ℝ) : ℂ) * I) := by
  unfold LSeries
  apply tsum_congr
  intro n
  by_cases hn : X < (n : ℝ)
  · have hn₀ : n ≠ 0 := by
      intro h
      simp only [h, Nat.cast_zero] at hn
      linarith
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn₀
    rw [farCoefficient, ite_eq_left hn, LSeries.term_of_ne_zero hn₀, ite_eq_left hn,
      div_eq_mul_inv, ← Complex.cpow_neg]
    have hz : -(1 - (Thm4.half t + (((-(3 / 4) : ℝ) : ℂ) + v * I))) =
        ((-(5 / 4) : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I := by
      unfold Thm4.half
      push_cast
      ring
    rw [hz, Complex.cpow_add _ _ hnC, Complex.cpow_def_of_ne_zero hnC (((t + v : ℝ) : ℂ) * I)]
    have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [hlog]
    have he : ((Real.log n : ℝ) : ℂ) * (((t + v : ℝ) : ℂ) * I) =
        (((Real.log n * (t + v) : ℝ) : ℂ) * I) := by
      push_cast
      ring
    rw [he]
    ring
  · by_cases hn₀ : n = 0
    · simp [hn₀, farCoefficient]
    · simp [LSeries.term_of_ne_zero hn₀, farCoefficient, hn]

/-- LEAF. Ramachandra 1974 page 85, absolute convergence for the far
reflected coefficients. Class EASY. -/
theorem leaf_far_coefficient_summable {X : ℝ} (hX : 0 ≤ X) :
    Summable (fun n => ‖farCoefficient X n‖) := by
  obtain ⟨h, _⟩ := leaf_shifted_divisor_square_budget (s := 5 / 4) (by norm_num)
  apply h.of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  by_cases hn : X < (n : ℝ)
  · have hn₀ : 0 < n := by exact_mod_cast hX.trans_lt hn
    have hτ : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn₀.ne'⟩
    rw [farCoefficient, ite_eq_left hn, norm_mul, Complex.norm_natCast,
      Complex.norm_natCast_cpow_of_pos hn₀, ofReal_re]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((n.divisors.card : ℝ) - 1)]) (by positivity)
  · simp only [farCoefficient, ite_eq_right hn, norm_zero]
    positivity

/-- LEAF. Ramachandra 1974 pages 85 and 86, the full reflected series
at a fixed vertical shift has the sampled energy of the far tail.
Class MEDIUM. -/
theorem leaf_reflected_tail_energy (q : ℕ) [NeZero q] {T : ℝ} (hT : 3 ≤ T)
    (S : DirichletCharacter ℂ q → Finset ℝ) (v : ℝ)
    (hspace : ∀ χ, (↑(S χ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|))
    (hheight : ∀ χ t, t ∈ S χ → |t| ≤ T) :
    let X := (q : ℝ) * T
    let L := 1 + Real.log X
    (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ,
      ‖LSeries (fun n : ℕ => if X < (n : ℝ) then χ⁻¹ n * (n.divisors.card : ℂ) else 0)
        (1 - (Thm4.half t + (((-(3 / 4) : ℝ) : ℂ) + v * I)))‖ ^ 2) ≤
      (4 * Real.pi ^ 3) * (729 * Real.exp 1 * X ^ (-(1 / 2 : ℝ)) * (3 + |v|) * L ^ 6) := by
  let X := (q : ℝ) * T
  let L := 1 + Real.log X
  change _ ≤ (4 * Real.pi ^ 3) * (729 * Real.exp 1 * X ^ (-(1 / 2 : ℝ)) * (3 + |v|) * L ^ 6)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have h0 : farCoefficient X 0 = 0 := by simp [farCoefficient, not_lt.mpr hX]
  have heq (n : ℕ) :
      ((q : ℝ) * (T + |v| + 1) + n) * (1 + Real.log n ^ 2) * ‖farCoefficient X n‖ ^ 2 =
        if X < (n : ℝ) then ((q : ℝ) * (T + |v| + 1) + n) * (1 + Real.log n ^ 2) *
          ((n.divisors.card : ℝ) ^ 2 * (n : ℝ) ^ (-(5 / 2 : ℝ))) else 0 := by
    by_cases hn : X < (n : ℝ)
    · have hn₀ : 0 < n := by exact_mod_cast hX.trans_lt hn
      rw [farCoefficient, ite_eq_left hn, ite_eq_left hn, norm_mul, Complex.norm_natCast,
        Complex.norm_natCast_cpow_of_pos hn₀, ofReal_re, mul_pow,
        ← Real.rpow_natCast ((n : ℝ) ^ (-(5 / 4 : ℝ))) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    · simp [farCoefficient, hn]
  obtain ⟨hE, hB⟩ := leaf_reflected_tail_budget q hT v
  apply (le_of_eq ?_).trans
    ((leaf_summable_reflected_mean_value q (farCoefficient X) h0 (leaf_far_coefficient_summable hX)
      S (by linarith) v hspace hheight (by simpa only [heq] using hE)).trans ?_)
  · apply sum_congr rfl
    intro χ _
    apply sum_congr rfl
    intro t _
    rw [leaf_reflected_tail_series χ hX t v]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [heq] using hB

/-- Ramachandra 1974 page 84, multiplier of the far-line series. -/
noncomputable def farWeight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X t v : ℝ) : ℂ :=
  let w : ℂ := ((-(3 / 4) : ℝ) : ℂ) + v * I
  ((1 / X : ℝ) : ℂ) ^ (-w) * reflectionFactor χ (Thm4.half t + w) ^ 2 * Gamma w

/-- LEAF. Ramachandra 1974 page 85, Gamma decay and the reflector
give the far-line multiplier bound. Class MEDIUM. -/
theorem leaf_far_weight_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T t v : ℝ, 3 ≤ T → |t| ≤ T →
        ‖farWeight χ ((q : ℝ) * T) t v‖ ≤
          C * ((q : ℝ) * T) ^ (3 / 4 : ℝ) * ((1 + v ^ 2)⁻¹) ^ 2 := by
  obtain ⟨G, hG, hgamma⟩ := leaf_gamma_reflected_decay
  refine ⟨16 * G, by positivity, ?_⟩
  intro q _ χ hχ T t v hT ht
  let X : ℝ := (q : ℝ) * T
  let w : ℂ := ((-(3 / 4) : ℝ) : ℂ) + v * I
  let z : ℂ := Thm4.half t + w
  let R := 1 + v ^ 2
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hX : 3 ≤ X := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hX₀ : 0 < X := by linarith
  have hzre : z.re = -(1 / 4 : ℝ) := by norm_num [z, w, Thm4.half]
  have hzim : z.im = t + v := by simp [z, w, Thm4.half]
  have hre : 1 / 2 - z.re = (3 / 4 : ℝ) := by rw [hzre]; norm_num
  have hpow : ‖((1 / X : ℝ) : ℂ) ^ (-w)‖ = X ^ (-(3 / 4 : ℝ)) := by
    have hw : (-w).re = (3 / 4 : ℝ) := by norm_num [w]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hw, one_div,
      Real.inv_rpow hX₀.le, Real.rpow_neg hX₀.le]
  let A : ℝ := (q : ℝ) * (|z.im| + 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA' : A ≤ (2 * X) * (1 + |v|) := by
    have ht' := (abs_add_le t v).trans (add_le_add ht le_rfl)
    have hheight : |t + v| + 2 ≤ 2 * T * (1 + |v|) := by
      nlinarith [mul_nonneg (show 0 ≤ T - 1 by linarith) (abs_nonneg v)]
    dsimp [A, X]
    rw [hzim]
    exact (mul_le_mul_of_nonneg_left hheight (Nat.cast_nonneg q)).trans_eq (by ring)
  have hphi : ‖reflectionFactor χ z‖ ^ 2 ≤ 4 * X ^ (3 / 2 : ℝ) * (1 + |v|) ^ 2 := by
    have hphi := leaf_reflection_factor_norm χ hχ (by rw [hzre]; norm_num) (by rw [hzre]; norm_num)
    have hphi' := pow_le_pow_left₀ (norm_nonneg _) (show ‖reflectionFactor χ z‖ ≤ A ^ (3 / 4 : ℝ) by
      simpa only [A, hre] using hphi) 2
    apply hphi'.trans
    rw [← Real.rpow_natCast (A ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hA,
      show (3 / 4 : ℝ) * ↑(2 : ℕ) = 3 / 2 by norm_num]
    refine (Real.rpow_le_rpow hA hA' (by norm_num)).trans ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 * X) (by positivity : 0 ≤ 1 + |v|),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hX₀.le]
    have htwo : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
      calc
        _ ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by rw [Real.rpow_two]; norm_num
    have hv : (1 + |v|) ^ (3 / 2 : ℝ) ≤ (1 + |v|) ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v]) (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_right htwo (by positivity)) hv (by positivity) (by positivity)
  have hgamma' : ‖Gamma w‖ ≤ 2 * G * R⁻¹ ^ 3 := by
    have h := hgamma (-(3 / 4)) v (by norm_num) (by norm_num)
    have hg' : G / |(-(3 / 4) : ℝ)| ≤ 2 * G := by norm_num; linarith
    simpa only [w, R] using
      h.trans (mul_le_mul_of_nonneg_right hg' (by positivity))
  have hRv : (1 + |v|) ^ 2 ≤ 2 * R := by
    dsimp [R]
    nlinarith [sq_nonneg (|v| - 1), sq_abs v]
  have hR₀ : 0 < R := by dsimp [R]; positivity
  change ‖((1 / X : ℝ) : ℂ) ^ (-w) * reflectionFactor χ z ^ 2 * Gamma w‖ ≤
    (16 * G) * X ^ (3 / 4 : ℝ) * R⁻¹ ^ 2
  rw [norm_mul, norm_mul, norm_pow, hpow]
  calc
    _ ≤ (X ^ (-(3 / 4 : ℝ)) * (4 * X ^ (3 / 2 : ℝ) * (1 + |v|) ^ 2)) *
        (2 * G * R⁻¹ ^ 3) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hphi (by positivity)) hgamma'
        (norm_nonneg _) (by positivity)
    _ ≤ (X ^ (-(3 / 4 : ℝ)) * (4 * X ^ (3 / 2 : ℝ) * (2 * R))) * (2 * G * R⁻¹ ^ 3) := by gcongr
    _ = _ := by
      have hpowX : X ^ (-(3 / 4 : ℝ)) * X ^ (3 / 2 : ℝ) = X ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hX₀]
        congr 1
        norm_num
      rw [show X ^ (-(3 / 4 : ℝ)) * (4 * X ^ (3 / 2 : ℝ) * (2 * R)) =
        (X ^ (-(3 / 4 : ℝ)) * X ^ (3 / 2 : ℝ)) * (4 * (2 * R)) by ring, hpowX]
      field_simp
      ring

/-- Ramachandra 1974 pages 84 and 85, continuity of the reflector on
vertical lines left of one. The reciprocal archimedean factors are entire. -/
theorem reflectionFactor_continuous_of_line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (z : ℝ → ℂ) (hz : Continuous z) (hRe : ∀ v, (z v).re < 1) :
    Continuous (fun v => reflectionFactor χ (z v)) := by
  have hG (u : ℝ → ℂ) (hu : Continuous u) (hu₀ : ∀ v, 0 < (u v).re) :
      Continuous (fun v => Gammaℝ (u v)) := by
    simp only [Gammaℝ_def]
    apply Continuous.mul
    · exact Continuous.const_cpow (hu.neg.div_const 2)
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    · have h : Continuous (fun v => u v / 2) := hu.div_const 2
      apply continuous_iff_continuousAt.mpr
      intro v
      exact (hasDerivAt_Gamma_of_re_pos (by rw [div_ofNat_re]; linarith [hu₀ v])).continuousAt.comp
        h.continuousAt
  have hGC (ψ : DirichletCharacter ℂ q) (u : ℝ → ℂ) (hu : Continuous u)
      (hu₀ : ∀ v, 0 < (u v).re) : Continuous (fun v => ψ.gammaFactor (u v)) := by
    by_cases hψ : ψ.Even
    · simpa only [DirichletCharacter.gammaFactor, ite_eq_left hψ] using hG u hu hu₀
    · simp only [DirichletCharacter.gammaFactor, ite_eq_right hψ]
      exact hG _ (hu.add continuous_const) (fun v => by rw [add_re, one_re]; linarith [hu₀ v])
  have hinv : Continuous (fun v => (χ.gammaFactor (z v))⁻¹) := by
    by_cases hχ : χ.Even
    · simpa only [DirichletCharacter.gammaFactor, ite_eq_left hχ, Function.comp_def] using
        (Complex.differentiable_Gammaℝ_inv.continuous.comp hz :
          Continuous ((fun s : ℂ => (Gammaℝ s)⁻¹) ∘ z))
    · simpa only [DirichletCharacter.gammaFactor, ite_eq_right hχ, Function.comp_def, Pi.add_apply] using
        (Complex.differentiable_Gammaℝ_inv.continuous.comp
          (hz.add continuous_const : Continuous (fun v => z v + (1 : ℂ))))
  have hline : Continuous (fun v => 1 - z v) := continuous_const.sub hz
  have hnum := hGC χ⁻¹ _ hline (fun v => by rw [sub_re, one_re]; linarith [hRe v])
  unfold reflectionFactor
  simp only [div_eq_mul_inv]
  exact ((Continuous.const_cpow (continuous_const.sub hz)
    (Or.inl (by exact_mod_cast NeZero.ne q))).mul continuous_const).mul (hnum.mul hinv)

/-- Ramachandra 1974 pages 84 and 85, continuity on the far vertical line. -/
theorem farWeight_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℝ} (hX : 0 < X) (t : ℝ) : Continuous (farWeight χ X t) := by
  let w (v : ℝ) : ℂ := ((-(3 / 4) : ℝ) : ℂ) + v * I
  let z (v : ℝ) := Thm4.half t + w v
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hz : Continuous z := continuous_const.add hw
  have hphi := reflectionFactor_continuous_of_line χ z hz (fun v => by norm_num [z, w, Thm4.half])
  have hG : Continuous (fun v => Gamma (w v)) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    apply (differentiableAt_Gamma _ ?_).continuousAt.comp hw.continuousAt
    intro n he
    have hr := congrArg Complex.re he
    norm_num [w] at hr
    by_cases hn : n = 0
    · simp only [hn, Nat.cast_zero] at hr
      linarith
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
  change Continuous (fun v => ((1 / X : ℝ) : ℂ) ^ (-w v) * reflectionFactor χ (z v) ^ 2 * Gamma (w v))
  exact ((Continuous.const_cpow hw.neg (Or.inl (Complex.ofReal_ne_zero.mpr
    (div_ne_zero one_ne_zero hX.ne')))).mul (hphi.pow 2)).mul hG

/-- LEAF. Ramachandra 1974 pages 85 and 86, summing the weighted vertical
inequality over the sampled characters and heights. Class MEDIUM. -/
theorem leaf_sum_weighted_vertical_square {ι : Type*} [Fintype ι] (S : ι → Finset ℝ)
    (f g : ι → ℝ → ℝ → ℂ) {K M A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hf : ∀ i t, Continuous (f i t))
    (hg : ∀ i t, t ∈ S i → AEStronglyMeasurable (g i t) volume)
    (hM : ∀ i t v, ‖f i t v‖ ≤ M)
    (hker : ∀ i t, t ∈ S i → ∀ v, ‖g i t v‖ ≤ K * ((1 + v ^ 2)⁻¹) ^ 2)
    (henergy : ∀ v, (∑ i, ∑ t ∈ S i, ‖f i t v‖ ^ 2) ≤ A * (3 + |v|)) :
    ∑ i, ∑ t ∈ S i, ‖∫ v : ℝ, g i t v * f i t v‖ ^ 2 ≤
      K ^ 2 * (4 * A) * (∫ v : ℝ, (1 + v ^ 2)⁻¹) ^ 2 := by
  let w (v : ℝ) := (1 + v ^ 2)⁻¹
  let W := ∫ v, w v
  let E (i : ι) (t v : ℝ) := w v ^ 3 * ‖f i t v‖ ^ 2
  have hW : 0 ≤ W := integral_nonneg (fun v => by dsimp [w]; positivity)
  have hKpos : 0 ≤ K ^ 2 * W := by positivity
  have hEi (i : ι) (t : ℝ) (ht : t ∈ S i) : Integrable (E i t) :=
    (leaf_weighted_vertical_square (f i t) (g i t) (hf i t) (hg i t ht) hK (hM i t) (hker i t ht)).1
  have hpoint (i : ι) (t : ℝ) (ht : t ∈ S i) :
      ‖∫ v, g i t v * f i t v‖ ^ 2 ≤ (K ^ 2 * W) * ∫ v, E i t v :=
    (leaf_weighted_vertical_square (f i t) (g i t) (hf i t) (hg i t ht) hK (hM i t) (hker i t ht)).2
  have hbound (v : ℝ) : (∑ i, ∑ t ∈ S i, E i t v) ≤ (4 * A) * w v := by
    have hw₀ : 0 ≤ w v := by dsimp [w]; positivity
    have hw₁ : w v ≤ 1 := inv_le_one_of_one_le₀ (by simp; positivity)
    have hker' : (3 + |v|) ≤ 4 * (1 + v ^ 2) := by
      nlinarith [sq_nonneg (|v| - 1 / 2), sq_abs v]
    have hweight : (3 + |v|) * w v ^ 3 ≤ 4 * w v := by
      calc
        _ ≤ (4 * (1 + v ^ 2)) * w v ^ 3 := mul_le_mul_of_nonneg_right hker' (by positivity)
        _ = 4 * w v ^ 2 := by dsimp [w]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by rw [pow_two]; exact mul_le_of_le_one_right hw₀ hw₁) (by norm_num)
    dsimp only [E]
    simp_rw [← mul_sum]
    calc
      _ ≤ w v ^ 3 * (A * (3 + |v|)) := mul_le_mul_of_nonneg_left (henergy v) (by positivity)
      _ = A * ((3 + |v|) * w v ^ 3) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hweight hA).trans_eq (by ring)
  have hiw : Integrable w := integrable_inv_one_add_sq
  have hisum : (∑ i, ∑ t ∈ S i, ∫ v, E i t v) ≤ (4 * A) * W := by
    simp_rw [← integral_finsetSum _ (fun t ht => hEi _ t ht)]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun t ht => hEi i t ht)),
      ← integral_const_mul]
    exact integral_mono (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun t ht => hEi i t ht)))
      (hiw.const_mul _) hbound
  calc
    _ ≤ ∑ i, ∑ t ∈ S i, (K ^ 2 * W) * ∫ v, E i t v :=
      sum_le_sum (fun i _ => sum_le_sum (fun t ht => hpoint i t ht))
    _ ≤ (K ^ 2 * W) * ((4 * A) * W) := by
      simp_rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hisum hKpos
    _ = _ := by change _ = K ^ 2 * (4 * A) * W ^ 2; ring

/-- LEAF. Ramachandra 1974 pages 85 and 86, Lemma 5 with X equal to qT.
The convergent reflected tail is controlled by the weighted hybrid energy.
Class MEDIUM. -/
theorem leaf_reflected_tail_mean_value :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 3 ≤ T →
      ∀ S : DirichletCharacter ℂ q → Finset ℝ,
      (∀ χ, (↑(S χ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|)) →
      (∀ χ t, t ∈ S χ → |t| ≤ T) →
      (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ,
        if χ.IsPrimitive then ‖reflectedTail χ ((q : ℝ) * T) t‖ ^ 2 else 0) ≤
        C * ((q : ℝ) * T) * (1 + Real.log ((q : ℝ) * T)) ^ 50 := by
  obtain ⟨G, hG, hweight⟩ := leaf_far_weight_bound
  let W := ∫ v : ℝ, (1 + v ^ 2)⁻¹
  let r : ℝ := 1 / (2 * Real.pi)
  let A₀ : ℝ := (4 * Real.pi ^ 3) * (729 * Real.exp 1)
  let C := r ^ 2 * G ^ 2 * (4 * A₀) * W ^ 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hC : 0 ≤ C := by dsimp [C, A₀]; positivity
  refine ⟨C + 1, by linarith, ?_⟩
  intro q _ T hT S hspace hheight
  let X : ℝ := (q : ℝ) * T
  let L : ℝ := 1 + Real.log X
  let K := G * X ^ (3 / 4 : ℝ)
  let A := A₀ * X ^ (-(1 / 2 : ℝ)) * L ^ 6
  let P (χ : DirichletCharacter ℂ q) (t v : ℝ) :=
    LSeries (fun n : ℕ => if X < (n : ℝ) then χ⁻¹ n * (n.divisors.card : ℂ) else 0)
      (1 - (Thm4.half t + (((-(3 / 4) : ℝ) : ℂ) + v * I)))
  let g (χ : DirichletCharacter ℂ q) (t v : ℝ) :=
    if χ.IsPrimitive then farWeight χ X t v else 0
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hX : 3 ≤ X := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hX₀ : 0 < X := by linarith
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (by linarith : 1 ≤ X)]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 0 ≤ A := by dsimp [A, A₀]; positivity
  have hcoef := leaf_far_coefficient_summable hX₀.le
  have hterm (χ : DirichletCharacter ℂ q) (t v : ℝ) (n : ℕ) :
      ‖farCoefficient X n * χ⁻¹ n * exp (((Real.log n * (t + v) : ℝ) : ℂ) * I)‖ ≤
        ‖farCoefficient X n‖ := by
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ⁻¹.norm_le_one _)
  have hP (χ : DirichletCharacter ℂ q) (t v : ℝ) :
      P χ t v = ∑' n : ℕ, farCoefficient X n * χ⁻¹ n *
        exp (((Real.log n * (t + v) : ℝ) : ℂ) * I) := leaf_reflected_tail_series χ hX₀.le t v
  have hPc (χ : DirichletCharacter ℂ q) (t : ℝ) : Continuous (P χ t) := by
    rw [funext (hP χ t)]
    exact continuous_tsum (fun _ => by fun_prop) hcoef (fun n v => hterm χ t v n)
  have hPbound (χ : DirichletCharacter ℂ q) (t v : ℝ) :
      ‖P χ t v‖ ≤ ∑' n, ‖farCoefficient X n‖ := by
    rw [hP]
    have hs := hcoef.of_nonneg_of_le (fun n => norm_nonneg _) (hterm χ t v)
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (hterm χ t v) hcoef)
  have hgc (χ : DirichletCharacter ℂ q) (t : ℝ) : Continuous (g χ t) := by
    by_cases hp : χ.IsPrimitive
    · simpa only [g, ite_eq_left hp] using farWeight_continuous χ hX₀ t
    · simpa only [g, ite_eq_right hp] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  have hg (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : t ∈ S χ) (v : ℝ) :
      ‖g χ t v‖ ≤ K * ((1 + v ^ 2)⁻¹) ^ 2 := by
    by_cases hp : χ.IsPrimitive
    · simpa only [g, ite_eq_left hp] using hweight q χ hp T t v hT (hheight χ t ht)
    · simp only [g, ite_eq_right hp, norm_zero]
      positivity
  have henergy (v : ℝ) :
      (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, ‖P χ t v‖ ^ 2) ≤ A * (3 + |v|) := by
    exact (leaf_reflected_tail_energy q hT S v hspace hheight).trans_eq (by dsimp [A, A₀, L, X]; ring)
  have hsum := leaf_sum_weighted_vertical_square S P g hK hA hPc
    (fun χ t _ => (hgc χ t).aestronglyMeasurable) hPbound hg henergy
  have hid (χ : DirichletCharacter ℂ q) (t : ℝ) :
      (if χ.IsPrimitive then ‖reflectedTail χ X t‖ ^ 2 else 0) =
        r ^ 2 * ‖∫ v, g χ t v * P χ t v‖ ^ 2 := by
    by_cases hp : χ.IsPrimitive
    · have he : reflectedTail χ X t = r • ∫ v, farWeight χ X t v * P χ t v := by
        unfold reflectedTail reflectedSquareIntegral mellinInv
        apply congrArg (fun z : ℂ => r • z)
        apply integral_congr_ae
        filter_upwards [] with v
        dsimp only [farWeight, P, smul_eq_mul]
        push_cast
        ring
      rw [ite_eq_left hp, he, norm_smul, Real.norm_of_nonneg hr, mul_pow]
      simp only [g, ite_eq_left hp]
    · simp [g, hp]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, r ^ 2 * ‖∫ v, g χ t v * P χ t v‖ ^ 2 := by
      exact sum_congr rfl (fun χ _ => sum_congr rfl (fun t _ => hid χ t))
    _ ≤ r ^ 2 * (K ^ 2 * (4 * A) * W ^ 2) := by
      simp_rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = C * X * L ^ 6 := by
      dsimp only [K, A, C]
      rw [mul_pow, ← Real.rpow_natCast (X ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hX₀.le,
        show (3 / 4 : ℝ) * ↑(2 : ℕ) = 3 / 2 by norm_num]
      have hx : X ^ (3 / 2 : ℝ) * X ^ (-(1 / 2 : ℝ)) = X := by
        rw [← Real.rpow_add hX₀, show (3 / 2 : ℝ) + -(1 / 2) = 1 by norm_num, Real.rpow_one]
      rw [show 4 * (A₀ * X ^ (-(1 / 2 : ℝ)) * L ^ 6) =
        (4 * A₀ * L ^ 6) * X ^ (-(1 / 2 : ℝ)) by ring]
      linear_combination (r ^ 2 * G ^ 2 * (4 * A₀ * L ^ 6) * W ^ 2) * hx
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hX₀.le)
      (pow_le_pow_right₀ hL (by norm_num)) (by positivity) (by positivity)

/-- LEAF. Ramachandra 1974 pages 85 and 86, Lemma 6 at X equal to qT.
The finite near-line polynomial and the Gamma weight give the mean value.
Class MEDIUM. -/
theorem leaf_reflected_head_mean_value :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 3 ≤ T →
      ∀ S : DirichletCharacter ℂ q → Finset ℝ,
      (∀ χ, (↑(S χ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|)) →
      (∀ χ t, t ∈ S χ → |t| ≤ T) →
      (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ,
        if χ.IsPrimitive then ‖reflectedHead χ ((q : ℝ) * T) t‖ ^ 2 else 0) ≤
        C * ((q : ℝ) * T) * (1 + Real.log ((q : ℝ) * T)) ^ 12 := by
  obtain ⟨G, hG, hdecay⟩ := leaf_near_weight_bound
  let w (v : ℝ) := (1 + v ^ 2)⁻¹
  let W := ∫ v, w v
  let r : ℝ := 1 / (2 * Real.pi)
  let C := r ^ 2 * G ^ 2 * W ^ 2 * (16 * Real.pi ^ 3)
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hw₀ (v : ℝ) : 0 ≤ w v := by dsimp [w]; positivity
  have hW₀ : 0 ≤ W := integral_nonneg hw₀
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C + 1, by linarith, ?_⟩
  intro q _ T hT S hspace hheight
  let X : ℝ := (q : ℝ) * T
  let L : ℝ := 1 + Real.log X
  let σ : ℝ := -L⁻¹
  let N : ℕ := ⌊X⌋₊
  let a (n : ℕ) : ℂ := (n.divisors.card : ℂ) * (n : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ)
  let P (χ : DirichletCharacter ℂ q) (t v : ℝ) :=
    LSeries (fun n : ℕ => if (n : ℝ) ≤ X then χ⁻¹ n * (n.divisors.card : ℂ) else 0)
      (1 - (Thm4.half t + ((σ : ℂ) + v * I)))
  let E (χ : DirichletCharacter ℂ q) (t v : ℝ) := w v ^ 3 * ‖P χ t v‖ ^ 2
  let B := r ^ 2 * (G * L) ^ 2 * W
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hX : 3 ≤ X := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hX₀ : 0 < X := by linarith
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (by linarith : 1 ≤ X)]
  have hσ : σ ≤ 0 := by dsimp [σ]; exact neg_nonpos.mpr (inv_nonneg.mpr (by linarith))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoly (χ : DirichletCharacter ℂ q) (t v : ℝ) :
      P χ t v = characterPolynomial χ⁻¹ a N (-(t + v)) :=
    leaf_reflected_head_polynomial χ hX₀.le t σ v
  have hPc (χ : DirichletCharacter ℂ q) (t : ℝ) : Continuous (P χ t) := by
    rw [show P χ t = fun v => characterPolynomial χ⁻¹ a N (-(t + v)) from funext (hpoly χ t)]
    unfold characterPolynomial
    fun_prop
  have hPbound (χ : DirichletCharacter ℂ q) (t v : ℝ) :
      ‖P χ t v‖ ≤ ∑ n ∈ Icc 1 N, ‖a n‖ := by
    rw [hpoly]
    unfold characterPolynomial
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n _
    simp only [norm_mul, norm_exp, mul_re, neg_re, ofReal_re, I_re, mul_zero,
      neg_im, ofReal_im, neg_zero, zero_mul, sub_zero, Real.exp_zero, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ⁻¹.norm_le_one _)
  have hEi (χ : DirichletCharacter ℂ q) (t : ℝ) : Integrable (E χ t) :=
    (leaf_weighted_vertical_square (P χ t) (fun _ => 0) (hPc χ t)
      continuous_const.aestronglyMeasurable (K := 0) (by norm_num) (hPbound χ t) (by simp)).1
  have hval (χ : DirichletCharacter ℂ q) (t : ℝ) :
      reflectedHead χ X t = r • ∫ v, nearWeight χ X t v * P χ t v := by
    unfold reflectedHead reflectedSquareIntegral mellinInv
    apply congrArg (fun z : ℂ => r • z)
    apply integral_congr_ae
    filter_upwards [] with v
    dsimp only [nearWeight, P, σ, L, smul_eq_mul]
    ring
  have hpoint (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : t ∈ S χ) :
      (if χ.IsPrimitive then ‖reflectedHead χ X t‖ ^ 2 else 0) ≤ B * ∫ v, E χ t v := by
    by_cases hp : χ.IsPrimitive
    · rw [ite_eq_left hp, hval, norm_smul, Real.norm_of_nonneg hr₀, mul_pow]
      have hmono := (leaf_weighted_vertical_square (P χ t) (nearWeight χ X t) (hPc χ t)
        (nearWeight_continuous χ hX t).aestronglyMeasurable
        (by positivity : 0 ≤ G * L) (hPbound χ t)
        (fun v => hdecay q χ hp T t v hT (hheight χ t ht))).2
      exact (mul_le_mul_of_nonneg_left hmono (sq_nonneg r)).trans_eq (by dsimp [B, W, E, w]; ring)
    · rw [ite_eq_right hp]
      exact mul_nonneg hB (integral_nonneg (fun v => by dsimp [E]; positivity))
  have hwi : Integrable w := integrable_inv_one_add_sq
  have hEbound (v : ℝ) :
      (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, E χ t v) ≤
        (16 * Real.pi ^ 3) * X * L ^ 6 * w v := by
    have hweight : (3 + |v|) * w v ^ 3 ≤ 4 * w v := by
      have hker : (3 + |v|) ≤ 4 * (1 + v ^ 2) := by
        nlinarith [sq_nonneg (|v| - 1 / 2), sq_abs v]
      have hw₁ : w v ≤ 1 := inv_le_one_of_one_le₀ (by simp; positivity)
      calc
        _ ≤ (4 * (1 + v ^ 2)) * w v ^ 3 := mul_le_mul_of_nonneg_right hker (by positivity)
        _ = 4 * w v ^ 2 := by dsimp [w]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by rw [pow_two]; exact mul_le_of_le_one_right (hw₀ v) hw₁) (by norm_num)
    dsimp only [E]
    simp_rw [← mul_sum]
    calc
      _ ≤ w v ^ 3 * ((4 * Real.pi ^ 3) * X * (3 + |v|) * L ^ 6) :=
        mul_le_mul_of_nonneg_left (leaf_reflected_head_energy q hT hσ S v hspace hheight) (by positivity)
      _ = (4 * Real.pi ^ 3) * X * L ^ 6 * ((3 + |v|) * w v ^ 3) := by ring
      _ ≤ (4 * Real.pi ^ 3) * X * L ^ 6 * (4 * w v) :=
        mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = _ := by ring
  have hsum : (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, ∫ v, E χ t v) ≤
      (16 * Real.pi ^ 3) * X * L ^ 6 * W := by
    simp_rw [← integral_finsetSum _ (fun t _ => hEi _ t)]
    rw [← integral_finsetSum _ (fun χ _ => integrable_finsetSum _ (fun t _ => hEi χ t)),
      ← integral_const_mul]
    exact integral_mono (integrable_finsetSum _ (fun χ _ => integrable_finsetSum _ (fun t _ => hEi χ t)))
      (hwi.const_mul _) hEbound
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, B * ∫ v, E χ t v :=
      sum_le_sum (fun χ _ => sum_le_sum (fun t ht => hpoint χ t ht))
    _ ≤ B * ((16 * Real.pi ^ 3) * X * L ^ 6 * W) := by
      simp_rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum hB
    _ = C * X * L ^ 8 := by dsimp [B, C]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hX₀.le)
      (pow_le_pow_right₀ hL (by norm_num)) (by positivity) (by positivity)

/-- Ramachandra 1974 page 84, Lemma 3, the integrand of the right Mellin
integral including its power of the smoothing variable. -/
noncomputable def squareMellinKernel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (X t : ℝ) (w : ℂ) : ℂ :=
  ((1 / X : ℝ) : ℂ) ^ (-w) * (χ.LFunction (Thm4.half t + w) ^ 2 * Gamma w)

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, the horizontal integrand
has quadratic decay away from the poles. Class MEDIUM. -/
theorem leaf_square_mellin_decay {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (X t : ℝ) (hX : 1 ≤ X) :
    ∃ B : ℝ, 0 < B ∧ ∀ x v : ℝ, -(3 / 4 : ℝ) ≤ x → x ≤ 2 → 1 ≤ |v| →
      1 / 4 ≤ ‖Thm4.half t + ((x : ℂ) + v * I) - 1‖ →
      ‖squareMellinKernel χ X t ((x : ℂ) + v * I)‖ ≤ B * (1 + v ^ 2)⁻¹ := by
  obtain ⟨G, hG, hΓ⟩ := leaf_gamma_mellin_horizontal
  obtain ⟨C, hC, hreg⟩ := leaf_regular_part_mellin_strip q χ
  let B := (C + 5) * (|t| + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hX₀ : 0 < X := by linarith
  refine ⟨2 * X ^ 2 * B ^ 2 * G, by positivity, ?_⟩
  intro x v hx₁ hx₂ hv hdist
  let w : ℂ := (x : ℂ) + v * I
  let z := Thm4.half t + w
  let R := 1 + v ^ 2
  have hR : 1 ≤ R := by dsimp [R]; linarith [sq_nonneg v]
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hzre : z.re = 1 / 2 + x := by simp [z, w, Thm4.half]
  have hzim : z.im = t + v := by simp [z, w, Thm4.half]
  have hne : z ≠ 1 := by
    intro he
    change 1 / 4 ≤ ‖z - 1‖ at hdist
    rw [he, sub_self, norm_zero] at hdist
    norm_num at hdist
  have hl : ‖χ.LFunction z‖ ≤ (C + 5) * (|z.im| + 1) := by
    by_cases hz : z.re ≤ 5 / 4
    · have hp : 1 / ‖z - 1‖ ≤ 4 := by
        change 1 / 4 ≤ ‖z - 1‖ at hdist
        apply (div_le_iff₀ (by linarith : 0 < ‖z - 1‖)).mpr
        linarith
      have hr := hreg z (by rw [hzre]; linarith) hz
      refine ((Decomp530a.pole_norm_bounds χ hne).2.trans (add_le_add hr hp)).trans ?_
      nlinarith [abs_nonneg z.im]
    · have hz' : 1 < z.re := by push Not at hz; linarith
      have h5 : 1 + 1 / (z.re - 1) ≤ 5 := by
        have hh : 1 / (z.re - 1) ≤ 4 := by
          apply (div_le_iff₀ (by linarith)).mpr
          linarith [lt_of_not_ge hz]
        linarith
      refine ((Repair499Euler.LFunction_norm_le χ hz').trans h5).trans ?_
      have hh := mul_nonneg hC.le (abs_nonneg z.im)
      nlinarith [abs_nonneg z.im]
  have hb : |z.im| + 1 ≤ (|t| + 1) * (|v| + 1) := by
    rw [hzim]
    nlinarith [abs_add_le t v, mul_nonneg (abs_nonneg t) (abs_nonneg v)]
  have hL₂ : ‖χ.LFunction z‖ ^ 2 ≤ B ^ 2 * (2 * R) := by
    have hL : ‖χ.LFunction z‖ ≤ B * (|v| + 1) := by
      exact hl.trans ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C + 5)).trans_eq
        (by dsimp only [B]; ring))
    refine (pow_le_pow_left₀ (norm_nonneg _) hL 2).trans ?_
    rw [mul_pow]
    have hh : (|v| + 1) ^ 2 ≤ 2 * R := by dsimp [R]; nlinarith [sq_abs v, sq_nonneg (|v| - 1)]
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg B)
  have hpow : ‖((1 / X : ℝ) : ℂ) ^ (-w)‖ ≤ X ^ 2 := by
    have hw : (-w).re = -x := by simp [w]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hw, one_div, Real.inv_rpow hX₀.le,
      ← Real.rpow_neg hX₀.le, neg_neg, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hX hx₂
  have hΓ' : ‖Gamma w‖ ≤ G * R⁻¹ ^ 3 := hΓ x v hx₁ hx₂ hv
  change ‖squareMellinKernel χ X t w‖ ≤ (2 * X ^ 2 * B ^ 2 * G) * R⁻¹
  rw [squareMellinKernel, norm_mul, norm_mul, norm_pow]
  change ‖((1 / X : ℝ) : ℂ) ^ (-w)‖ * (‖χ.LFunction z‖ ^ 2 * ‖Gamma w‖) ≤ _
  calc
    _ ≤ X ^ 2 * (B ^ 2 * (2 * R) * (G * R⁻¹ ^ 3)) :=
      mul_le_mul hpow (mul_le_mul hL₂ hΓ' (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = (2 * X ^ 2 * B ^ 2 * G) * R⁻¹ ^ 2 := by
      have he : R * R⁻¹ ^ 3 = R⁻¹ ^ 2 := by field_simp [hR₀.ne']
      linear_combination (2 * X ^ 2 * B ^ 2 * G) * he
    _ ≤ _ := by
      have hi := mul_le_of_le_one_right (inv_nonneg.mpr hR₀.le) (inv_le_one_of_one_le₀ hR)
      rw [← pow_two] at hi
      exact mul_le_mul_of_nonneg_left hi (by positivity)

/-- Ramachandra 1974 page 84, Lemma 3, the numerator after clearing the
Gamma pole and the possible pole of the squared L-function. -/
noncomputable def squareMellinNumerator {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (X t : ℝ) (w : ℂ) : ℂ :=
  ((1 / X : ℝ) : ℂ) ^ (-w) * Gamma (w + 1) *
    ((w - (1 - Thm4.half t)) * Decomp530a.regularPart χ (Thm4.half t + w) +
      Decomp530a.poleResidue χ) ^ 2

/-- Ramachandra 1974 page 84, Lemma 3, the possible principal-character
residue. The derivative uses the analytic numerator at the double pole. -/
noncomputable def squareMellinResidue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (X t : ℝ) : ℂ :=
  deriv (fun w => squareMellinNumerator χ X t w / w) (1 - Thm4.half t)

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, meromorphic factorization of
 the Mellin kernel and the value of the residue at zero. Class MEDIUM. -/
theorem leaf_square_mellin_pole_values {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (X t : ℝ) :
    let p := 1 - Thm4.half t
    (∀ w : ℂ, w ≠ 0 → w ≠ p → squareMellinKernel χ X t w =
      squareMellinNumerator χ X t w / (w * (w - p) ^ 2)) ∧
      squareMellinNumerator χ X t 0 / p ^ 2 = χ.LFunction (Thm4.half t) ^ 2 := by
  let s := Thm4.half t
  let p := 1 - s
  have hp : p.re = 1 / 2 := by norm_num [p, s, Thm4.half]
  have hp₀ : p ≠ 0 := Complex.ne_zero_of_re_pos (by rw [hp]; norm_num)
  have hL (w : ℂ) (hw : w ≠ p) :
      (w - p) * χ.LFunction (s + w) =
        (w - p) * Decomp530a.regularPart χ (s + w) + Decomp530a.poleResidue χ := by
    have hdiff : s + w - 1 = w - p := by dsimp [p]; ring
    have hne : s + w ≠ 1 := sub_ne_zero.mp (hdiff ▸ sub_ne_zero.mpr hw)
    rw [Decomp530a.LFunction_eq_regularPart_add_pole χ hne, hdiff, mul_add]
    field_simp [sub_ne_zero.mpr hw]
  constructor
  · intro w hw₀ hwp
    change w ≠ p at hwp
    simp only [squareMellinKernel, squareMellinNumerator]
    change _ * (χ.LFunction (s + w) ^ 2 * Gamma w) =
      _ * Gamma (w + 1) * ((w - p) * Decomp530a.regularPart χ (s + w) +
        Decomp530a.poleResidue χ) ^ 2 / (w * (w - p) ^ 2)
    rw [← hL w hwp, Gamma_add_one _ hw₀]
    field_simp [sub_ne_zero.mpr hwp, hw₀]
  · simp only [squareMellinNumerator, neg_zero, cpow_zero, zero_add, Complex.Gamma_one, one_mul]
    change ((0 - p) * Decomp530a.regularPart χ (s + 0) + Decomp530a.poleResidue χ) ^ 2 /
      p ^ 2 = χ.LFunction s ^ 2
    rw [← hL 0 hp₀.symm, add_zero]
    field_simp [hp₀]
    ring

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, the cleared Mellin numerator
is holomorphic on the half-plane to the right of minus one. Class EASY. -/
theorem leaf_square_mellin_numerator_holomorphic {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 0 < X) (t : ℝ) :
    DifferentiableOn ℂ (squareMellinNumerator χ X t) {z | -1 < z.re} := by
  intro w hw
  have hΓ : DifferentiableAt ℂ (fun w : ℂ => Gamma (w + 1)) w := by
    have hpos : 0 < (w + 1).re := by
      change -1 < w.re at hw
      rw [add_re, one_re]
      linarith
    exact (hasDerivAt_Gamma_of_re_pos hpos).differentiableAt.comp w (by fun_prop)
  have hR : DifferentiableAt ℂ (fun w => Decomp530a.regularPart χ (Thm4.half t + w)) w :=
    ((Decomp530a.regularPart_entire χ) _).comp w (by fun_prop)
  have hy : ((1 / X : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : 0 < 1 / X).ne'
  have hY : DifferentiableAt ℂ (fun w : ℂ => ((1 / X : ℝ) : ℂ) ^ (-w)) w :=
    DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hy)
  have hdiff : DifferentiableAt ℂ (fun w : ℂ => w - (1 - Thm4.half t)) w := by fun_prop
  exact ((hY.mul hΓ).mul (((hdiff.mul hR).add_const _).pow 2)).differentiableWithinAt

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, the finite Mellin rectangle.
For an analytic remainder and principal parts of orders at most two,
only the simple-pole coefficients enter the normalized integral.
Class MEDIUM. -/
theorem leaf_mellin_rectangle_two_poles {f g : ℂ → ℂ} {z w p c d e : ℂ}
    (hr : z.re ≤ w.re) (hi : z.im ≤ w.im)
    (h0 : Rectangle z w ∈ 𝓝 (0 : ℂ)) (hp : Rectangle z w ∈ 𝓝 p)
    (hg : HolomorphicOn g (Rectangle z w))
    (hf : ∀ u ∈ RectangleBorder z w, f u = g u + c / u + d / (u - p) + e / (u - p) ^ 2) :
    RectangleIntegral' f z w = c + d := by
  let r₀ (u : ℂ) := c / u
  let r₁ (u : ℂ) := d / (u - p)
  let r₂ (u : ℂ) := e / (u - p) ^ 2
  have h0' : ∀ u ∈ RectangleBorder z w, u ≠ 0 := by
    intro u hu he
    exact (not_mem_rectangleBorder_of_rectangle_mem_nhds h0) (he ▸ hu)
  have hp' : ∀ u ∈ RectangleBorder z w, u ≠ p := by
    intro u hu he
    exact (not_mem_rectangleBorder_of_rectangle_mem_nhds hp) (he ▸ hu)
  have hc := hg.continuousOn.mono (rectangleBorder_subset_rectangle z w)
  have hc₀ : ContinuousOn r₀ (RectangleBorder z w) := continuousOn_const.div continuousOn_id h0'
  have hc₁ : ContinuousOn r₁ (RectangleBorder z w) := continuousOn_const.div
    (continuousOn_id.sub continuousOn_const) (fun u hu => sub_ne_zero.mpr (hp' u hu))
  have hc₂ : ContinuousOn r₂ (RectangleBorder z w) := continuousOn_const.div
    ((continuousOn_id.sub continuousOn_const).pow 2) (fun u hu => pow_ne_zero _ (sub_ne_zero.mpr (hp' u hu)))
  have hr₀ : RectangleIntegral' r₀ z w = c := by
    simpa only [sub_zero, r₀] using (ResidueTheoremInRectangle (c := c) hr hi h0)
  have hr₁ : RectangleIntegral' r₁ z w = d := ResidueTheoremInRectangle hr hi hp
  have hr₂ : RectangleIntegral r₂ z w = 0 := by
    have ht : Rectangle (z - p) (w - p) ∈ 𝓝 (0 : ℂ) := by
      rw [rectangle_mem_nhds_iff] at hp ⊢
      rcases Complex.mem_reProdIm.mp hp with ⟨hp₁, hp₂⟩
      rw [Set.uIoo_of_le hr] at hp₁
      rw [Set.uIoo_of_le hi] at hp₂
      apply Complex.mem_reProdIm.mpr
      simp only [sub_re, sub_im, zero_re, zero_im]
      rw [Set.uIoo_of_le (sub_le_sub_right hr _), Set.uIoo_of_le (sub_le_sub_right hi _)]
      exact ⟨⟨sub_neg.mpr hp₁.1, sub_pos.mpr hp₁.2⟩, ⟨sub_neg.mpr hp₂.1, sub_pos.mpr hp₂.2⟩⟩
    simp only [r₂, div_eq_mul_inv]
    rw [RectangleIntegral.translate (fun u : ℂ => e * (u ^ 2)⁻¹) z w p]
    exact LeanLab.PNTPort.ExplicitPsi1.CharRect1122.rectIntegral_const_mul_inv_sq e
      (fun u hu he => not_mem_rectangleBorder_of_rectangle_mem_nhds ht (he ▸ hu))
  have hdecomp : RectangleIntegral f z w = RectangleIntegral (((g + r₀) + r₁) + r₂) z w :=
    RectangleIntegral_congr (fun u hu => hf u hu)
  have hadd₀ := RectangleBorderIntegrable.add hc.rectangleBorder_integrable hc₀.rectangleBorder_integrable
  have hadd₁ := RectangleBorderIntegrable.add (hc.add hc₀).rectangleBorder_integrable hc₁.rectangleBorder_integrable
  have hadd₂ := RectangleBorderIntegrable.add ((hc.add hc₀).add hc₁).rectangleBorder_integrable
    hc₂.rectangleBorder_integrable
  simp only [RectangleIntegral'] at hr₀ hr₁ ⊢
  rw [hdecomp, hadd₂, hadd₁, hadd₀, hg.vanishesOnRectangle Set.Subset.rfl, hr₂,
    zero_add, add_zero, smul_add, hr₀, hr₁]

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, remove the two Mellin poles.
Divided differences extend the remainder holomorphically. The residue of
 the double pole is the derivative of the numerator divided by the factor
 for the pole at zero. Class MEDIUM. -/
theorem leaf_mellin_pole_decomposition {U : Set ℂ} (hU : IsOpen U)
    {p : ℂ} (hp₀ : p ≠ 0) (h0 : 0 ∈ U) (hp : p ∈ U) {N : ℂ → ℂ}
    (hN : DifferentiableOn ℂ N U) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z : ℂ, z ≠ 0 → z ≠ p →
      N z / (z * (z - p) ^ 2) = g z + (N 0 / p ^ 2) / z +
        deriv (fun w => N w / w) p / (z - p) + (N p / p) / (z - p) ^ 2 := by
  let C := N 0 / p ^ 2
  let Q (z : ℂ) := N z - C * (z - p) ^ 2
  let P := dslope Q 0
  let D := dslope P p
  let g := dslope D p
  have hQ : DifferentiableOn ℂ Q U := hN.sub (by fun_prop)
  have hP : DifferentiableOn ℂ P U := (Complex.differentiableOn_dslope (hU.mem_nhds h0)).mpr hQ
  have hD : DifferentiableOn ℂ D U := (Complex.differentiableOn_dslope (hU.mem_nhds hp)).mpr hP
  have hg : DifferentiableOn ℂ g U := (Complex.differentiableOn_dslope (hU.mem_nhds hp)).mpr hD
  have hQ₀ : Q 0 = 0 := by
    dsimp only [Q, C]
    field_simp [hp₀]
    ring
  have hP_eq {z : ℂ} (hz : z ≠ 0) : P z = (N z - C * (z - p) ^ 2) / z := by
    rw [show P z = dslope Q 0 z from rfl, dslope_of_ne _ hz]
    simp [slope, hQ₀, Q, div_eq_mul_inv, mul_comm]
  have hP_p : P p = N p / p := by rw [hP_eq hp₀, sub_self, zero_pow (by norm_num), mul_zero, sub_zero]
  have hD_p : D p = deriv (fun z => N z / z) p := by
    rw [show D p = dslope P p p from rfl, dslope_same]
    have hderiv : HasDerivAt (fun z : ℂ => C * (z - p) ^ 2 / z) 0 p := by
      have hpow := ((hasDerivAt_id p).sub_const p).pow 2
      have h := (hpow.const_mul C).div (hasDerivAt_id p) hp₀
      change HasDerivAt ((fun z : ℂ => C * (z - p) ^ 2) / id) 0 p
      convert h using 1
      simp only [Pi.pow_apply, id_eq]
      norm_num
    have hnear : P =ᶠ[𝓝 p] fun z => N z / z - C * (z - p) ^ 2 / z := by
      filter_upwards [isOpen_ne.mem_nhds hp₀] with z hz
      rw [hP_eq hz, sub_div]
    rw [hnear.deriv_eq]
    change deriv ((fun z => N z / z) - (fun z => C * (z - p) ^ 2 / z)) p = _
    rw [deriv_sub, hderiv.deriv, sub_zero]
    · exact (hN.differentiableAt (hU.mem_nhds hp)).div differentiableAt_id hp₀
    · exact hderiv.differentiableAt
  refine ⟨g, hg, ?_⟩
  intro z hz₀ hzp
  have hDz : D z = (P z - P p) / (z - p) := by
    rw [show D z = dslope P p z from rfl, dslope_of_ne _ hzp]
    simp [slope, div_eq_mul_inv, mul_comm]
  have hgz : g z = (D z - D p) / (z - p) := by
    rw [show g z = dslope D p z from rfl, dslope_of_ne _ hzp]
    simp [slope, div_eq_mul_inv, mul_comm]
  rw [← hD_p, ← hP_p, hgz, hDz, hP_eq hz₀]
  have hz : z - p ≠ 0 := sub_ne_zero.mpr hzp
  change N z / (z * (z - p) ^ 2) =
    ((((N z - C * (z - p) ^ 2) / z - P p) / (z - p) - D p) / (z - p)) + C / z +
      D p / (z - p) + P p / (z - p) ^ 2
  field_simp [hz₀, hz]
  ring

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, absolute convergence at the
vertical edges. Quadratic decay off a compact interval suffices. Class EASY. -/
theorem leaf_vertical_integrable_of_decay {f : ℝ → ℂ} (hf : Continuous f)
    {B H : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H)
    (h : ∀ v : ℝ, H ≤ |v| → ‖f v‖ ≤ B * (1 + v ^ 2)⁻¹) : Integrable f := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -H) (b := H)).exists_bound_of_continuousOn hf.continuousOn
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, hH⟩)
  let A := B + M * (1 + H ^ 2)
  apply (integrable_inv_one_add_sq.const_mul A).mono' hf.aestronglyMeasurable
  filter_upwards [] with v
  by_cases hv : H ≤ |v|
  · have hA : B ≤ A := le_add_of_nonneg_right (mul_nonneg hM₀ (by positivity))
    exact (h v hv).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  · have hv' : |v| ≤ H := le_of_lt (lt_of_not_ge hv)
    have hm : ‖f v‖ ≤ M := hM v (abs_le.mp hv')
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hsq := pow_le_pow_left₀ (abs_nonneg v) hv' 2
    rw [sq_abs] at hsq
    dsimp [A]
    exact ((mul_le_mul hm (by linarith : 1 + v ^ 2 ≤ 1 + H ^ 2) (by positivity) hM₀)).trans
      (le_add_of_nonneg_left hB)

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, first exact contour shift.
The two vertical integrals differ by the L-square and the possible
principal-character residue. Class MEDIUM. -/
theorem leaf_square_mellin_first_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (X t : ℝ) (hX : 1 ≤ X) :
    mellinInv 2 (fun w => χ.LFunction (Thm4.half t + w) ^ 2 * Gamma w) (1 / X) -
      mellinInv (-(3 / 4)) (fun w => χ.LFunction (Thm4.half t + w) ^ 2 * Gamma w) (1 / X) =
      χ.LFunction (Thm4.half t) ^ 2 + squareMellinResidue χ X t := by
  let a : ℝ := -(3 / 4)
  let b : ℝ := 2
  let s := Thm4.half t
  let p := 1 - s
  let f := squareMellinKernel χ X t
  let N := squareMellinNumerator χ X t
  let Q := χ.LFunction s ^ 2 + squareMellinResidue χ X t
  let U : Set ℂ := {w | -1 < w.re}
  have hX₀ : 0 < X := by linarith
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsre : s.re = 1 / 2 := by simp [s, Thm4.half]
  have hsim : s.im = t := by simp [s, Thm4.half]
  have hpre : p.re = 1 / 2 := by dsimp only [p]; rw [sub_re, one_re, hsre]; norm_num
  have hp₀ : p ≠ 0 := ne_zero_of_re_pos (by rw [hpre]; norm_num)
  have hab : a ≤ b := by norm_num [a, b]
  have hNU : DifferentiableOn ℂ N U := leaf_square_mellin_numerator_holomorphic χ hX₀ t
  obtain ⟨g, hg, hsplit⟩ := leaf_mellin_pole_decomposition hU hp₀ (by norm_num [U])
    (by change -1 < p.re; rw [hpre]; norm_num) hNU
  obtain ⟨hker, hval⟩ := leaf_square_mellin_pole_values χ X t
  obtain ⟨B, hB, hdecay⟩ := leaf_square_mellin_decay χ X t hX
  have hvert (x : ℝ) (hx : x = a ∨ x = b) : Integrable (fun v : ℝ => f ((x : ℂ) + v * I)) := by
    have hx₁ : a ≤ x := by rcases hx with rfl | rfl <;> first | exact le_rfl | exact hab
    have hx₂ : x ≤ b := by rcases hx with rfl | rfl <;> first | exact le_rfl | exact hab
    have hd (v : ℝ) : 1 / 4 ≤ ‖s + ((x : ℂ) + v * I) - 1‖ := by
      have h := Complex.abs_re_le_norm (s + ((x : ℂ) + v * I) - 1)
      have hre : (s + ((x : ℂ) + v * I) - 1).re = 1 / 2 + x - 1 := by simp [hsre]
      rw [hre] at h
      rcases hx with rfl | rfl <;> norm_num [a, b] at h ⊢ <;> linarith
    have hc : Continuous (fun v : ℝ => f ((x : ℂ) + v * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro v
      let w : ℂ := (x : ℂ) + v * I
      have hwre : w.re = x := by simp [w]
      have hn : s + w ≠ 1 := by
        intro he
        have h := hd v
        change 1 / 4 ≤ ‖s + w - 1‖ at h
        rw [he, sub_self, norm_zero] at h
        norm_num at h
      have hΓ : DifferentiableAt ℂ Gamma w := by
        apply differentiableAt_Gamma
        intro n he
        have hh := congrArg Complex.re he
        rw [hwre, neg_re, natCast_re] at hh
        rcases hx with rfl | rfl
        · by_cases hn₀ : n = 0
          · norm_num [a, hn₀] at hh
          · have hnr : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn₀
            dsimp [a] at hh
            linarith
        · dsimp [b] at hh
          linarith [Nat.cast_nonneg (α := ℝ) n]
      have hL : DifferentiableAt ℂ (fun w => χ.LFunction (s + w)) w :=
        (χ.differentiableAt_LFunction _ (Or.inl hn)).comp w (by fun_prop)
      have hY : DifferentiableAt ℂ (fun z : ℂ => ((1 / X : ℝ) : ℂ) ^ (-z)) w :=
        DifferentiableAt.const_cpow differentiableAt_id.neg
          (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity : 0 < 1 / X).ne'))
      have hf : DifferentiableAt ℂ f w := hY.mul ((hL.pow 2).mul hΓ)
      have hwc : Continuous (fun u : ℝ => (x : ℂ) + u * I) := by fun_prop
      exact ContinuousAt.comp' (f := fun u : ℝ => (x : ℂ) + u * I) (g := f)
        hf.continuousAt (hwc.continuousAt (x := v))
    exact leaf_vertical_integrable_of_decay hc hB.le zero_le_one
      (fun v hv => hdecay x v hx₁ hx₂ hv (hd v))
  have hheight (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      Filter.Tendsto (fun H : ℝ => HIntegral f a b (ε * H)) Filter.atTop (𝓝 0) := by
    apply leaf_horizontal_decay (B := B) hab
    filter_upwards [Filter.eventually_ge_atTop (|t| + 1)] with H hH
    intro x hx
    have hH₀ : 0 ≤ H := by linarith [abs_nonneg t]
    have hv : |ε * H| = H := by rcases hε with rfl | rfl <;> simp [abs_of_nonneg hH₀]
    have hv₂ : (ε * H) ^ 2 = H ^ 2 := by rcases hε with rfl | rfl <;> ring
    have hdist : 1 / 4 ≤ ‖s + ((x : ℂ) + ((ε * H : ℝ) : ℂ) * I) - 1‖ := by
      have him : (s + ((x : ℂ) + ((ε * H : ℝ) : ℂ) * I) - 1).im = t + ε * H := by simp [hsim]
      have hn := Complex.abs_im_le_norm (s + ((x : ℂ) + ((ε * H : ℝ) : ℂ) * I) - 1)
      rw [him] at hn
      have hh := abs_add_le (t + ε * H) (-t)
      rw [show t + ε * H + -t = ε * H by ring, hv, abs_neg] at hh
      linarith
    have hv₁ : 1 ≤ |ε * H| := by rw [hv]; linarith [abs_nonneg t]
    simpa only [hv₂] using hdecay x (ε * H) hx.1 hx.2 hv₁ hdist
  have hrect : ∀ᶠ H : ℝ in Filter.atTop,
      RectangleIntegral f ((a : ℂ) - I * H) ((b : ℂ) + I * H) =
        (2 * Real.pi * I : ℂ) * Q := by
    filter_upwards [Filter.eventually_ge_atTop (|p.im| + 1)] with H hH
    let z : ℂ := (a : ℂ) - I * H
    let w : ℂ := (b : ℂ) + I * H
    have hH₀ : 0 < H := by linarith [abs_nonneg p.im]
    have hr : z.re ≤ w.re := by simpa [z, w] using hab
    have hi : z.im ≤ w.im := by simp [z, w]; linarith
    have hrect0 : Rectangle z w ∈ 𝓝 (0 : ℂ) := by
      rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, Set.uIoo_of_le hr, Set.uIoo_of_le hi]
      simp [z, w, a, b, hH₀]
    have hrectp : Rectangle z w ∈ 𝓝 p := by
      rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, Set.uIoo_of_le hr, Set.uIoo_of_le hi]
      simp only [z, w, sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, zero_mul,
        mul_zero, add_zero, sub_zero, sub_im, add_im, mul_im, one_mul, zero_add, zero_sub,
        Set.mem_Ioo, hpre]
      have hpn := neg_abs_le p.im
      norm_num [a, b]
      constructor <;> linarith [le_abs_self p.im]
    have hsub : Rectangle z w ⊆ U := by
      intro u hu
      have h := (Complex.mem_reProdIm.mp hu).1
      rw [Set.uIcc_of_le hr] at h
      change -1 < u.re
      have hz : z.re = a := by simp [z]
      rw [hz] at h
      dsimp [a] at h
      linarith [h.1]
    have h := leaf_mellin_rectangle_two_poles hr hi hrect0 hrectp (hg.mono hsub)
      (f := f) (c := N 0 / p ^ 2) (d := squareMellinResidue χ X t) (e := N p / p) ?_
    · change (1 / (2 * Real.pi * I) : ℂ) * RectangleIntegral f z w = _ at h
      rw [show N 0 / p ^ 2 = χ.LFunction s ^ 2 from hval] at h
      have hden : (2 * Real.pi * I : ℂ) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have he : RectangleIntegral f z w / (2 * Real.pi * I : ℂ) = Q := by
        rw [div_eq_inv_mul, ← one_div]
        exact h
      exact (div_eq_iff hden).mp he |>.trans (mul_comm _ _)
    · intro u hu
      have h0 : u ≠ 0 := fun he => not_mem_rectangleBorder_of_rectangle_mem_nhds hrect0 (he ▸ hu)
      have hp' : u ≠ p := fun he => not_mem_rectangleBorder_of_rectangle_mem_nhds hrectp (he ▸ hu)
      exact (hker u h0 hp').trans (hsplit u h0 hp')
  have h := leaf_vertical_difference_of_rectangles (hvert a (Or.inl rfl)) (hvert b (Or.inr rfl))
    (by simpa only [neg_one_mul] using hheight (-1) (Or.inr rfl))
    (by simpa only [one_mul] using hheight 1 (Or.inl rfl)) hrect
  rw [VerticalIntegral, VerticalIntegral, smul_eq_mul, smul_eq_mul, ← mul_sub] at h
  have hv := mul_left_cancel₀ I_ne_zero (h.trans (by ring : (2 * Real.pi * I : ℂ) * Q = I * ((2 * Real.pi) * Q)))
  change (1 / (2 * Real.pi) : ℝ) • (∫ v : ℝ, f ((b : ℂ) + v * I)) -
    (1 / (2 * Real.pi) : ℝ) • (∫ v : ℝ, f ((a : ℂ) + v * I)) = Q
  rw [← smul_sub, hv, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

set_option maxHeartbeats 800000 in
/-- LEAF. Ramachandra 1974 page 84, Lemma 3, split the absolutely
convergent square series into the two complementary ranges. Class EASY. -/
theorem leaf_split_square_dirichlet_series {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (X : ℝ) {z : ℂ} (hz : 1 < z.re) :
    χ.LFunction z ^ 2 =
      LSeries (fun n : ℕ => if (n : ℝ) ≤ X then χ n * (n.divisors.card : ℂ) else 0) z +
      LSeries (fun n : ℕ => if X < (n : ℝ) then χ n * (n.divisors.card : ℂ) else 0) z := by
  let a (n : ℕ) := χ n * (n.divisors.card : ℂ)
  let a₁ (n : ℕ) := if (n : ℝ) ≤ X then a n else 0
  let a₂ (n : ℕ) := if X < (n : ℝ) then a n else 0
  have hs := leaf_square_dirichlet_series χ hz
  have h₁ (n : ℕ) : LSeries.term a₁ z n = if (n : ℝ) ≤ X then LSeries.term a z n else 0 := by
    by_cases hn : n = 0
    · subst n; simp
    · by_cases h : (n : ℝ) ≤ X <;> simp [LSeries.term_of_ne_zero hn, a₁, h]
  have h₂ (n : ℕ) : LSeries.term a₂ z n = if X < (n : ℝ) then LSeries.term a z n else 0 := by
    by_cases hn : n = 0
    · subst n; simp
    · by_cases h : X < (n : ℝ) <;> simp [LSeries.term_of_ne_zero hn, a₂, h]
  have hsum : Summable (fun n : ℕ => ‖LSeries.term a z n‖) := hs.LSeriesSummable.norm
  have hb₁ (n : ℕ) : ‖LSeries.term a₁ z n‖ ≤ ‖LSeries.term a z n‖ := by
    rw [h₁]
    by_cases hn : (n : ℝ) ≤ X
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn, norm_zero]
      exact norm_nonneg _
  have hb₂ (n : ℕ) : ‖LSeries.term a₂ z n‖ ≤ ‖LSeries.term a z n‖ := by
    rw [h₂]
    by_cases hn : X < (n : ℝ)
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn, norm_zero]
      exact norm_nonneg _
  have hsa₁ : Summable (LSeries.term a₁ z) :=
    (hsum.of_nonneg_of_le (fun n => norm_nonneg (LSeries.term a₁ z n)) hb₁).of_norm
  have hsa₂ : Summable (LSeries.term a₂ z) :=
    (hsum.of_nonneg_of_le (fun n => norm_nonneg (LSeries.term a₂ z n)) hb₂).of_norm
  change _ = LSeries a₁ z + LSeries a₂ z
  calc
    _ = (∑' n : ℕ, LSeries.term a z n) := hs.LSeries_eq.symm
    _ = (∑' n : ℕ, (LSeries.term a₁ z n + LSeries.term a₂ z n)) := by
      apply tsum_congr
      intro n
      rw [h₁, h₂]
      by_cases h : (n : ℝ) ≤ X
      · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
      · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), zero_add]
    _ = _ := hsa₁.tsum_add hsa₂

set_option maxHeartbeats 800000 in
/-- LEAF. Ramachandra 1974 page 84, Lemma 3, reflection on the far line.
The primitive functional equation and absolute convergence turn the shifted
line into the sum of the reflected head and tail. Class MEDIUM. -/
theorem leaf_far_mellin_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T t : ℝ} (hT : 3 ≤ T) (ht : |t| ≤ T) :
    let X := (q : ℝ) * T
    mellinInv (-(3 / 4)) (fun w => χ.LFunction (Thm4.half t + w) ^ 2 * Gamma w) (1 / X) =
      reflectedSquareIntegral χ X t (-(3 / 4)) {n | (n : ℝ) ≤ X} + reflectedTail χ X t := by
  let X : ℝ := (q : ℝ) * T
  let w (v : ℝ) : ℂ := ((-(3 / 4) : ℝ) : ℂ) + v * I
  let z (v : ℝ) := Thm4.half t + w v
  let P (v : ℝ) := characterPolynomial χ⁻¹
    (fun n => (n.divisors.card : ℂ) * (n : ℂ) ^ ((-(5 / 4) : ℝ) : ℂ)) ⌊X⌋₊ (-(t + v))
  let E (v : ℝ) := ∑' n : ℕ, farCoefficient X n * χ⁻¹ n * exp (((Real.log n * (t + v) : ℝ) : ℂ) * I)
  let W := farWeight χ X t
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hX : 3 ≤ X := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hX₀ : 0 < X := by linarith
  have hP (v : ℝ) : P v = LSeries
      (fun n : ℕ => if (n : ℝ) ≤ X then χ⁻¹ n * (n.divisors.card : ℂ) else 0) (1 - z v) := by
    have h := leaf_reflected_head_polynomial χ hX₀.le t (-(3 / 4)) v
    have he : (-(3 / 4) : ℝ) - 1 / 2 = -(5 / 4) := by norm_num
    rw [he] at h
    exact h.symm
  have hE (v : ℝ) : E v = LSeries
      (fun n : ℕ => if X < (n : ℝ) then χ⁻¹ n * (n.divisors.card : ℂ) else 0) (1 - z v) :=
    (leaf_reflected_tail_series χ hX₀.le t v).symm
  have hPc : Continuous P := by unfold P characterPolynomial; fun_prop
  have hPbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, ‖P v‖ ≤ M := by
    let A (n : ℕ) := (n.divisors.card : ℂ) * (n : ℂ) ^ ((-(5 / 4) : ℝ) : ℂ)
    refine ⟨∑ n ∈ Icc 1 ⌊X⌋₊, ‖A n‖, sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
    intro v
    unfold P characterPolynomial
    refine (norm_sum_le _ _).trans (sum_le_sum (fun n hn => ?_))
    change ‖A n * χ⁻¹ n * exp (-((Real.log n * -(t + v) : ℝ) : ℂ) * I)‖ ≤ ‖A n‖
    rw [norm_mul, norm_mul, Complex.norm_exp]
    simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, neg_zero,
      sub_self, Real.exp_zero, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg (A n)) (χ⁻¹.norm_le_one _)
  have he (n : ℕ) (v : ℝ) : ‖farCoefficient X n * χ⁻¹ n * exp (((Real.log n * (t + v) : ℝ) : ℂ) * I)‖ ≤
      ‖farCoefficient X n‖ := by
    rw [norm_mul, norm_mul, Complex.norm_exp]
    simp only [mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_self, Real.exp_zero, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ⁻¹.norm_le_one _)
  have hes := leaf_far_coefficient_summable hX₀.le
  have hEc : Continuous E := by
    apply continuous_tsum (fun _ => by fun_prop) hes he
  have hEbound (v : ℝ) : ‖E v‖ ≤ ∑' n : ℕ, ‖farCoefficient X n‖ := by
    have hs := hes.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => he n v)
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => he n v) hes)
  obtain ⟨A, hA, hW⟩ := leaf_far_weight_bound
  have hWc : Continuous W := farWeight_continuous χ hX₀ t
  have hInt (J : ℝ → ℂ) (hJ : Continuous J) (M : ℝ) (hM : 0 ≤ M) (hJM : ∀ v, ‖J v‖ ≤ M) :
      Integrable (fun v => W v * J v) := by
    let K := A * X ^ (3 / 4 : ℝ)
    have hk : 0 ≤ K := by dsimp [K]; positivity
    apply (integrable_inv_one_add_sq.const_mul (K * M)).mono' (hWc.mul hJ).aestronglyMeasurable
    filter_upwards [] with v
    let R : ℝ := (1 + v ^ 2)⁻¹
    have hr : 0 ≤ R := by dsimp [R]; positivity
    have hR : R ≤ 1 := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ 1 + v ^ 2 by linarith [sq_nonneg v])
    have hws : ‖W v‖ ≤ K * R ^ 2 := hW q χ hχ T t v hT ht
    have hR₂ : R ^ 2 ≤ R := by rw [pow_two]; exact mul_le_of_le_one_right hr hR
    change ‖W v * J v‖ ≤ K * M * R
    rw [norm_mul]
    calc
      _ ≤ (K * R ^ 2) * M := mul_le_mul hws (hJM v) (norm_nonneg _) (by positivity)
      _ ≤ (K * R) * M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR₂ hk) hM
      _ = _ := by ring
  obtain ⟨M, hM, hPM⟩ := hPbound
  have hPI := hInt P hPc M hM hPM
  have hEI := hInt E hEc _ (tsum_nonneg (fun _ => norm_nonneg _)) hEbound
  have hK (v : ℝ) : squareMellinKernel χ X t (w v) = W v * P v + W v * E v := by
    have hz : (z v).re = -(1 / 4 : ℝ) := by norm_num [z, w, Thm4.half]
    have hz₀ : z v ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      rw [hz, zero_re] at h'
      norm_num at h'
    have hre : 1 < (1 - z v).re := by rw [sub_re, one_re, hz]; norm_num
    have hfe : χ.LFunction (z v) = reflectionFactor χ (z v) * χ⁻¹.LFunction (1 - z v) :=
      Decomp530a.primitive_functional_equation χ hχ hz₀ hre
    change ((1 / X : ℝ) : ℂ) ^ (-(w v)) * (χ.LFunction (z v) ^ 2 * Gamma (w v)) = _
    rw [hfe, mul_pow, leaf_split_square_dirichlet_series χ⁻¹ X hre, ← hE v, ← hP v]
    dsimp only [W, farWeight]
    change _ = (((1 / X : ℝ) : ℂ) ^ (-(w v)) * reflectionFactor χ (z v) ^ 2 * Gamma (w v)) * P v +
      (((1 / X : ℝ) : ℂ) ^ (-(w v)) * reflectionFactor χ (z v) ^ 2 * Gamma (w v)) * E v
    ring
  let r : ℝ := 1 / (2 * Real.pi)
  have hleft : mellinInv (-(3 / 4)) (fun w => χ.LFunction (Thm4.half t + w) ^ 2 * Gamma w) (1 / X) =
      r • ∫ v, squareMellinKernel χ X t (w v) := by rfl
  have hhead : reflectedSquareIntegral χ X t (-(3 / 4)) {n | (n : ℝ) ≤ X} = r • ∫ v, W v * P v := by
    unfold reflectedSquareIntegral mellinInv
    apply congrArg (fun z : ℂ => r • z)
    apply integral_congr_ae
    filter_upwards [] with v
    rw [hP v]
    simp only [smul_eq_mul, W, farWeight]
    change _ * (reflectionFactor χ (z v) ^ 2 * _ * Gamma (w v)) =
      (_ * reflectionFactor χ (z v) ^ 2 * Gamma (w v)) * _
    ring
  have htail : reflectedTail χ X t = r • ∫ v, W v * E v := by
    unfold reflectedTail reflectedSquareIntegral mellinInv
    apply congrArg (fun z : ℂ => r • z)
    apply integral_congr_ae
    filter_upwards [] with v
    rw [hE v]
    simp only [smul_eq_mul, W, farWeight]
    change _ * (reflectionFactor χ (z v) ^ 2 * _ * Gamma (w v)) =
      (_ * reflectionFactor χ (z v) ^ 2 * Gamma (w v)) * _
    ring
  change _ = reflectedSquareIntegral χ X t (-(3 / 4)) {n | (n : ℝ) ≤ X} + reflectedTail χ X t
  rw [hleft, hhead, htail]
  simp only [hK, integral_add hPI hEI, smul_add]

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, exponential decay at the
principal-character pole. A fixed-radius Cauchy estimate bounds Gamma and
its derivative on real part one half. Class MEDIUM. -/
theorem leaf_gamma_and_deriv_half_decay :
    ∃ G : ℝ, 0 < G ∧ ∀ p : ℂ, p.re = 1 / 2 →
      ‖Gamma p‖ + ‖deriv Gamma p‖ ≤ G * (|p.im| + 3) ^ 2 * Real.exp (-|p.im|) := by
  let K := 4 * Real.sqrt (2 * Real.pi) * Real.exp (1 / 4)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨5 * K, by positivity, ?_⟩
  intro p hp
  let U : Set ℂ := {w | 0 < w.re}
  have hbounds (w : ℂ) (hw : w ∈ Metric.closedBall p (1 / 4)) :
      1 / 4 ≤ w.re ∧ w.re ≤ 3 / 4 ∧ |w.im| ≤ |p.im| + 1 / 4 ∧ |p.im| ≤ |w.im| + 1 / 4 := by
    have hn : ‖w - p‖ ≤ 1 / 4 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
    have hre := (Complex.abs_re_le_norm (w - p)).trans hn
    have him := (Complex.abs_im_le_norm (w - p)).trans hn
    rw [sub_re, hp] at hre
    rw [sub_im] at him
    have hm := abs_le.mp hre
    refine ⟨by linarith [hm.1], by linarith [hm.2], ?_, ?_⟩
    · simpa only [sub_add_cancel] using (abs_add_le (w.im - p.im) p.im).trans ((add_le_add him le_rfl).trans_eq (add_comm _ _))
    · have h' := abs_add_le (-(w.im - p.im)) w.im
      rw [abs_neg, show -(w.im - p.im) + w.im = p.im by ring] at h'
      exact h'.trans ((add_le_add him le_rfl).trans_eq (add_comm _ _))
  have hΓpos : DifferentiableOn ℂ Gamma U := by
    intro w hw
    exact (hasDerivAt_Gamma_of_re_pos (show 0 < w.re from hw)).differentiableAt.differentiableWithinAt
  have hball : Metric.closedBall p (1 / 4) ⊆ U := by
    intro w hw
    change 0 < w.re
    linarith [(hbounds w hw).1]
  have hΓ (w : ℂ) (hw : w ∈ Metric.closedBall p (1 / 4)) :
      ‖Gamma w‖ ≤ K * (|p.im| + 3) ^ 2 * Real.exp (-|p.im|) := by
    obtain ⟨hw₀, hw₁, hw₂, hw₃⟩ := hbounds w hw
    have hne : w ≠ 0 := ne_zero_of_re_pos (by linarith)
    let z := w + 1
    have hzre : z.re = w.re + 1 := by simp [z]
    have hzim : z.im = w.im := by simp [z]
    let A := Real.sqrt (2 * Real.pi)
    have hg : ‖Gamma z‖ ≤ A * ‖z + 1‖ ^ 2 * Real.exp (-(Real.pi * |z.im| / 2)) := by
      by_cases hz : 0 ≤ z.im
      · rw [abs_of_nonneg hz]
        exact LeanLab.PNTPort.ZetaZeros.norm_Gamma_le_PL2
          (by rw [hzre]; linarith) (by rw [hzre]; linarith)
      · have hin := LeanLab.PNTPort.ZetaZeros.norm_Gamma_le_PL2 (s := starRingEnd ℂ z)
          (by simpa only [conj_re, hzre] using (show 1 / 2 ≤ w.re + 1 by linarith))
          (by simpa only [conj_re, hzre] using (show w.re + 1 ≤ 5 / 2 by linarith))
        rw [Gamma_conj, Complex.norm_conj, conj_im] at hin
        have hd : ‖(starRingEnd ℂ z) + 1‖ = ‖z + 1‖ := by
          rw [show (starRingEnd ℂ) z + 1 = (starRingEnd ℂ) (z + 1) by simp, Complex.norm_conj]
        rw [hd] at hin
        simpa only [abs_of_neg (lt_of_not_ge hz), A] using hin
    have hnorm : ‖z + 1‖ ≤ |p.im| + 3 := by
      have hn := Complex.norm_le_abs_re_add_abs_im (z + 1)
      rw [add_re, add_im, one_re, one_im, hzre, hzim, add_zero,
        abs_of_nonneg (by linarith : 0 ≤ w.re + 1 + 1)] at hn
      linarith
    have hexp : Real.exp (-(Real.pi * |z.im| / 2)) ≤ Real.exp (1 / 4) * Real.exp (-|p.im|) := by
      rw [← Real.exp_add, hzim]
      apply Real.exp_le_exp.mpr
      have hpi := mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi - 2) (abs_nonneg w.im)
      linarith
    have hwN : 1 / 4 ≤ ‖w‖ := hw₀.trans ((le_abs_self _).trans (Complex.abs_re_le_norm w))
    have hrec : ‖Gamma w‖ ≤ 4 * ‖Gamma z‖ := by
      dsimp only [z]
      rw [Gamma_add_one _ hne, norm_mul]
      nlinarith [mul_le_mul_of_nonneg_right hwN (norm_nonneg (Gamma w))]
    calc
      _ ≤ 4 * (A * ‖z + 1‖ ^ 2 * Real.exp (-(Real.pi * |z.im| / 2))) := hrec.trans (by gcongr)
      _ ≤ 4 * (A * (|p.im| + 3) ^ 2 * (Real.exp (1 / 4) * Real.exp (-|p.im|))) := by gcongr
      _ = _ := by dsimp [K, A]; ring
  have hcentre : p ∈ Metric.closedBall p (1 / 4) := Metric.mem_closedBall_self (by norm_num)
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
    (hΓpos.diffContOnCl_ball hball) (fun w hw => hΓ w (Metric.sphere_subset_closedBall hw))
  calc
    _ ≤ K * (|p.im| + 3) ^ 2 * Real.exp (-|p.im|) +
        (K * (|p.im| + 3) ^ 2 * Real.exp (-|p.im|)) / (1 / 4) := add_le_add (hΓ p hcentre) hderiv
    _ = _ := by ring

/-- LEAF. Ramachandra 1974 page 84, Lemma 3, the possible principal
residue. Its two terms come from the derivative of the Gamma and Mellin
weight and from the regular part of the L-function. Class MEDIUM. -/
theorem leaf_square_mellin_residue_formula {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℝ} (hX : 0 < X) (t : ℝ) :
    let p := 1 - Thm4.half t
    let y := ((1 / X : ℝ) : ℂ)
    let a := Decomp530a.poleResidue χ
    squareMellinResidue χ X t = y ^ (-p) *
      (a ^ 2 * (deriv Gamma p - Gamma p * log y) +
        2 * a * Decomp530a.regularPart χ 1 * Gamma p) := by
  let s := Thm4.half t
  let p := 1 - s
  let y : ℂ := ((1 / X : ℝ) : ℂ)
  let a := Decomp530a.poleResidue χ
  let F (w : ℂ) := (w - p) * Decomp530a.regularPart χ (s + w) + a
  have hpre : p.re = 1 / 2 := by norm_num [p, s, Thm4.half]
  have hp₀ : p ≠ 0 := Complex.ne_zero_of_re_pos (by rw [hpre]; norm_num)
  have hy : y ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : 0 < 1 / X).ne'
  have hSp : s + p = 1 := by dsimp [p]; ring
  have hFp : F p = a := by simp [F]
  have hF : HasDerivAt F (Decomp530a.regularPart χ 1) p := by
    have hR : DifferentiableAt ℂ (fun w => Decomp530a.regularPart χ (s + w)) p :=
      ((Decomp530a.regularPart_entire χ) _).comp p (by fun_prop)
    have h := (((hasDerivAt_id p).sub_const p).mul hR.hasDerivAt).add_const a
    simpa only [F, Pi.mul_apply, id_eq, sub_self, zero_mul, one_mul, zero_add, add_zero, hSp] using h
  have hY : HasDerivAt (fun w : ℂ => y ^ (-w)) (-(log y) * y ^ (-p)) p := by
    have h : DifferentiableAt ℂ (fun w : ℂ => y ^ (-w)) p :=
      DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hy)
    have hh := h.hasDerivAt
    rw [Complex.deriv_const_cpow (show DifferentiableAt ℂ (fun w : ℂ => -w) p by fun_prop),
      deriv_neg] at hh
    simpa only [mul_neg_one, neg_mul] using hh
  have hΓ : HasDerivAt Gamma (deriv Gamma p) p :=
    (hasDerivAt_Gamma_of_re_pos (by rw [hpre]; norm_num)).differentiableAt.hasDerivAt
  have hEq : (fun w => y ^ (-w) * Gamma w * F w ^ 2) =ᶠ[𝓝 p]
      fun w => squareMellinNumerator χ X t w / w := by
    filter_upwards [isOpen_ne.mem_nhds hp₀] with w hw
    simp only [squareMellinNumerator, Gamma_add_one _ hw]
    change y ^ (-w) * Gamma w * F w ^ 2 = y ^ (-w) * (w * Gamma w) * F w ^ 2 / w
    field_simp [hw]
  have h := ((hY.mul hΓ).mul (hF.pow 2)).congr_of_eventuallyEq hEq.symm
  unfold squareMellinResidue
  rw [show 1 - Thm4.half t = p from rfl, h.deriv]
  simp only [Pi.pow_apply, Pi.mul_apply, hFp, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- LEAF. Ramachandra 1974 pages 84 and 85, Lemma 3, the pole error
on the retained heights. Exponential Gamma decay makes it smaller than
an absolute constant divided by X squared. Class MEDIUM. -/
theorem leaf_square_mellin_residue_small :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ X t : ℝ, 3 ≤ X → (χ ≠ 1 ∨ (1 + Real.log X) ^ 2 ≤ |t|) →
      ‖squareMellinResidue χ X t‖ ≤ C / X ^ 2 := by
  obtain ⟨G, hG, hgamma⟩ := leaf_gamma_and_deriv_half_decay
  let R := ‖Decomp530a.regularPart (1 : DirichletCharacter ℂ 1) 1‖
  have hR : 0 ≤ R := norm_nonneg _
  let A := 2 + 2 * R
  have hA : 0 < A := by dsimp [A]; linarith
  refine ⟨34 * A * G * Real.exp 5, by positivity, ?_⟩
  intro q _ χ hχ X t hX hcut
  have hX₀ : 0 < X := by linarith
  have hX₁ : 1 ≤ X := by linarith
  by_cases hprincipal : χ = 1
  · have ht : (1 + Real.log X) ^ 2 ≤ |t| := hcut.resolve_left (not_not.mpr hprincipal)
    have hq : q = 1 := by
      change χ.conductor = q at hχ
      rwa [hprincipal, DirichletCharacter.conductor_one, eq_comm] at hχ
    subst q
    let p := 1 - Thm4.half t
    let y : ℂ := ((1 / X : ℝ) : ℂ)
    let a := Decomp530a.poleResidue χ
    let U := |t|
    let L := Real.log X
    have hU : 0 ≤ U := abs_nonneg _
    have hL : 0 ≤ L := Real.log_nonneg hX₁
    have hpre : p.re = 1 / 2 := by norm_num [p, Thm4.half]
    have hpim : |p.im| = U := by simp [p, U, Thm4.half]
    have ha : ‖a‖ ≤ 1 := Decomp530a.poleResidue_norm_le χ
    have hxpow : ‖y ^ (-p)‖ ≤ X := by
      dsimp only [y]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, hpre, one_div, Real.inv_rpow hX₀.le,
        ← Real.rpow_neg hX₀.le, neg_neg]
      exact Real.rpow_le_self_of_one_le hX₁ (by norm_num)
    have hlog : ‖log y‖ = L := by
      dsimp only [y, L]
      rw [← Complex.ofReal_log (by positivity : 0 ≤ 1 / X), Complex.norm_real, Real.norm_eq_abs,
        one_div, Real.log_inv, abs_neg, abs_of_nonneg hL]
    have hr : ‖Decomp530a.regularPart χ 1‖ = R := by rw [hprincipal]
    have hG' : ‖Gamma p‖ + ‖deriv Gamma p‖ ≤ G * (U + 3) ^ 2 * Real.exp (-U) := by
      simpa only [hpim] using hgamma p hpre
    have hR₁ : ‖a ^ 2 * (deriv Gamma p - Gamma p * log y)‖ ≤ ‖deriv Gamma p‖ + ‖Gamma p‖ * L := by
      have ha₂ : ‖a‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg a) ha 2
      rw [norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (norm_nonneg _) ha₂).trans ?_
      exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, hlog])
    have hR₂ : ‖2 * a * Decomp530a.regularPart χ 1 * Gamma p‖ ≤ 2 * R * ‖Gamma p‖ := by
      rw [norm_mul, norm_mul, norm_mul, hr, show ‖(2 : ℂ)‖ = 2 by norm_cast]
      have hm : 2 * ‖a‖ ≤ 2 := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hR) (norm_nonneg _)
    have hRsum : ‖deriv Gamma p‖ + ‖Gamma p‖ * L + 2 * R * ‖Gamma p‖ ≤
        A * (1 + L) * (‖Gamma p‖ + ‖deriv Gamma p‖) := by
      have h₁ : L + 2 * R ≤ A * (1 + L) := by dsimp [A]; nlinarith [mul_nonneg hR hL]
      have h₂ : 1 ≤ A * (1 + L) := by dsimp [A]; nlinarith [mul_nonneg hR hL]
      linear_combination (mul_le_mul_of_nonneg_right h₁ (norm_nonneg (Gamma p))) +
        (mul_le_mul_of_nonneg_right h₂ (norm_nonneg (deriv Gamma p)))
    have hpoly : (U + 3) ^ 2 * Real.exp (-(U / 2)) ≤ 34 := by
      have h := Real.pow_div_factorial_le_exp (U / 2) (by positivity) 2
      have he := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(U / 2))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at he
      norm_num [Nat.factorial] at he
      have hb : (U + 3) ^ 2 ≤ 2 * U ^ 2 + 18 := by nlinarith [sq_nonneg (U - 3)]
      have he₁ : Real.exp (-(U / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1 := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-(U / 2))).le
      linear_combination h1 + 16 * he + 18 * he₁
    have hLx : 1 + L ≤ X := by dsimp [L]; linarith [Real.log_le_sub_one_of_pos hX₀]
    have ht' : (1 + L) ^ 2 ≤ U := ht
    have hsmall : X ^ 2 * Real.exp (-(U / 2)) ≤ Real.exp 5 / X ^ 2 := by
      have he : X ^ 4 * Real.exp (-(U / 2)) ≤ Real.exp 5 := by
        have hx : X ^ 4 = Real.exp (4 * L) := by
          simpa only [L, Nat.cast_ofNat, Real.exp_log hX₀] using (Real.exp_nat_mul (Real.log X) 4).symm
        rw [hx, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (L - 3)]
      apply (le_div_iff₀ (by positivity)).mpr
      linear_combination he
    have hsum : ‖a ^ 2 * (deriv Gamma p - Gamma p * log y) +
        2 * a * Decomp530a.regularPart χ 1 * Gamma p‖ ≤
      A * (1 + L) * (G * (U + 3) ^ 2 * Real.exp (-U)) := by
      exact ((norm_add_le _ _).trans (add_le_add hR₁ hR₂)).trans
        (hRsum.trans (mul_le_mul_of_nonneg_left hG' (by positivity)))
    rw [leaf_square_mellin_residue_formula χ hX₀ t, norm_mul]
    change ‖y ^ (-p)‖ * ‖a ^ 2 * (deriv Gamma p - Gamma p * log y) +
      2 * a * Decomp530a.regularPart χ 1 * Gamma p‖ ≤ _
    calc
      _ ≤ X * (A * (1 + L) * (G * (U + 3) ^ 2 * Real.exp (-U))) :=
        mul_le_mul hxpow hsum (norm_nonneg _) hX₀.le
      _ ≤ X * (A * X * (G * (U + 3) ^ 2 * Real.exp (-U))) := by gcongr
      _ = A * G * ((U + 3) ^ 2 * Real.exp (-(U / 2))) * (X ^ 2 * Real.exp (-(U / 2))) := by
        rw [show -U = -(U / 2) + -(U / 2) by ring, Real.exp_add]
        ring
      _ ≤ _ := by
        have hh := mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ A * G))
          hsmall (by positivity) (by positivity)
        exact hh.trans_eq (by ring)
  · rw [leaf_square_mellin_residue_formula χ hX₀ t]
    simp only [Decomp530a.poleResidue, ite_eq_right hprincipal, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      zero_mul, mul_zero, add_zero, norm_zero]
    positivity

/-- LEAF. Ramachandra 1974 pages 84 and 85, Lemma 3, the two contour shifts.
Specialize X to qT. The principal pole contribution is small
on the restricted height range. Class MEDIUM. -/
theorem leaf_approximate_functional_equation :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T t : ℝ, 3 ≤ T → |t| ≤ T →
        (χ ≠ 1 ∨ (1 + Real.log ((q : ℝ) * T)) ^ 2 ≤ |t|) →
        ‖χ.LFunction (Thm4.half t) ^ 2 - smoothedSquare χ ((q : ℝ) * T) t +
          reflectedTail χ ((q : ℝ) * T) t + reflectedHead χ ((q : ℝ) * T) t‖ ≤
          C / ((q : ℝ) * T) ^ 2 := by
  obtain ⟨A, hA, htrunc⟩ := leaf_main_mellin_truncation
  obtain ⟨B, hB, hres⟩ := leaf_square_mellin_residue_small
  refine ⟨A + B, by positivity, ?_⟩
  intro q _ χ hχ T t hT ht hsmall
  let X : ℝ := (q : ℝ) * T
  let δ := (1 + Real.log X)⁻¹
  let M := mellinInv 2 (fun w => χ.LFunction (Thm4.half t + w) ^ 2 * Gamma w) (1 / X)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hX : 3 ≤ X := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hX₀ : 0 < X := by linarith
  have hz : 1 < Real.log X := (Real.lt_log_iff_exp_lt hX₀).mpr
    ((Real.exp_one_lt_d9.trans (by norm_num)).trans_le hX)
  have hδ₀ : 0 < δ := by dsimp [δ]; positivity
  have hδ : δ ≤ 3 / 4 := by
    dsimp only [δ]
    rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 + Real.log X)]
    linarith
  have hhead := leaf_reflected_head_contour_shift χ hχ (X := X) (by linarith) t
    (a := -(3 / 4)) (b := -δ) (by norm_num) (neg_le_neg hδ) (neg_lt_zero.mpr hδ₀)
  change reflectedHead χ X t = _ at hhead
  have hs := leaf_square_mellin_first_shift χ X t (by linarith)
  rw [leaf_far_mellin_split χ hχ hT ht, ← hhead] at hs
  have he : χ.LFunction (Thm4.half t) ^ 2 - smoothedSquare χ X t + reflectedTail χ X t +
      reflectedHead χ X t = (M - smoothedSquare χ X t) - squareMellinResidue χ X t := by
    change M - (reflectedHead χ X t + reflectedTail χ X t) = _ at hs
    linear_combination -hs
  change ‖χ.LFunction (Thm4.half t) ^ 2 - smoothedSquare χ X t + reflectedTail χ X t +
    reflectedHead χ X t‖ ≤ (A + B) / X ^ 2
  rw [he, add_div]
  exact (norm_sub_le _ _).trans (add_le_add (htrunc q χ X t hX) (hres q χ hχ X t hX hsmall))

/-- Ramachandra 1974 pages 81 and 86, Theorem 3 from Lemmas 3 to 6. -/
theorem primitive_fourth_samples :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ (T : ℝ), 3 ≤ T →
      ∀ S : DirichletCharacter ℂ q → Finset ℝ,
      (∀ χ, (↑(S χ) : Set ℝ).Pairwise (fun t u => 1 ≤ |t - u|)) →
      (∀ χ t, t ∈ S χ → |t| ≤ T) →
      (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ,
        if χ.IsPrimitive then ‖χ.LFunction (Thm4.half t)‖ ^ 4 else 0) ≤
        C * (q : ℝ) * T * (1 + Real.log ((q : ℝ) * T)) ^ 50 := by
  obtain ⟨A, hA, hafe⟩ := leaf_approximate_functional_equation
  obtain ⟨B, hB, htail⟩ := leaf_reflected_tail_mean_value
  obtain ⟨D, hD, hhead⟩ := leaf_reflected_head_mean_value
  obtain ⟨E, hE, hlow⟩ := leaf_principal_low_height
  refine ⟨4 * (9720 * Real.pi ^ 3 + B + D) + 12 * Real.pi ^ 3 * (4 * A ^ 2 + E),
    by positivity, ?_⟩
  intro q _ T hT S hspace hheight
  let X : ℝ := (q : ℝ) * T
  let L : ℝ := 1 + Real.log X
  let a (χ : DirichletCharacter ℂ q) (t : ℝ) := ‖smoothedSquare χ X t‖ ^ 2
  let b (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    if χ.IsPrimitive then ‖reflectedTail χ X t‖ ^ 2 else 0
  let c (χ : DirichletCharacter ℂ q) (t : ℝ) :=
    if χ.IsPrimitive then ‖reflectedHead χ X t‖ ^ 2 else 0
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hX : 3 ≤ X := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hX₀ : 0 < X := by linarith
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (by linarith : 1 ≤ X)]
  have hL₀ : 0 < L := by linarith
  have hp8 : L ^ 8 ≤ L ^ 50 := pow_le_pow_right₀ hL (by norm_num)
  have hp12 : L ^ 12 ≤ L ^ 50 := pow_le_pow_right₀ hL (by norm_num)
  have hone : 1 ≤ L ^ 50 := one_le_pow₀ hL
  let R : ℝ := (4 * A ^ 2 + E) * L ^ 50
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpoint (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : t ∈ S χ) :
      (if χ.IsPrimitive then ‖χ.LFunction (Thm4.half t)‖ ^ 4 else 0) ≤
        4 * (a χ t + b χ t + c χ t) + R := by
    by_cases hp : χ.IsPrimitive
    · simp only [ite_eq_left hp, a, b, c]
      by_cases hl : χ = 1 ∧ |t| ≤ L ^ 2
      · have hl₁ := hlow q χ hp hl.1 T t hT hl.2
        have hl₂ : E * L ^ 8 ≤ R := by
          calc
            _ ≤ E * L ^ 50 := mul_le_mul_of_nonneg_left hp8 hE.le
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity : 0 ≤ 4 * A ^ 2)) (by positivity)
        exact (hl₁.trans hl₂).trans (le_add_of_nonneg_left (by positivity))
      · have hs : χ ≠ 1 ∨ L ^ 2 ≤ |t| := by
          by_cases he : χ = 1
          · exact Or.inr (le_of_not_ge (fun ht => hl ⟨he, ht⟩))
          · exact Or.inl he
        let z := χ.LFunction (Thm4.half t) ^ 2
        let a₁ := smoothedSquare χ X t
        let b₁ := reflectedTail χ X t
        let c₁ := reflectedHead χ X t
        let e := z - a₁ + b₁ + c₁
        have hR' : ‖e‖ ≤ A := by
          have hh := hafe q χ hp T t hT (hheight χ t ht) hs
          have hd : A / X ^ 2 ≤ A := (div_le_iff₀ (by positivity)).mpr
            (le_mul_of_one_le_right hA.le (one_le_pow₀ (by linarith)))
          exact hh.trans hd
        have hz : ‖z‖ ≤ ‖a₁‖ + ‖b₁‖ + ‖c₁‖ + A := by
          have heq : z = (a₁ - b₁ - c₁) + e := by dsimp [e]; ring
          rw [heq]
          exact (norm_add_le _ _).trans (add_le_add
            ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) hR')
        have hb₁ := pow_le_pow_left₀ (norm_nonneg z) hz 2
        have hb₂ :
            (‖a₁‖ + ‖b₁‖ + ‖c₁‖ + A) ^ 2 ≤
              4 * (‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 + ‖c₁‖ ^ 2 + A ^ 2) := by
          nlinarith [sq_nonneg (‖a₁‖ - ‖b₁‖), sq_nonneg (‖c₁‖ - A),
            sq_nonneg (‖a₁‖ + ‖b₁‖ - (‖c₁‖ + A))]
        have hRa : 4 * A ^ 2 ≤ R := by
          calc
            _ ≤ 4 * A ^ 2 + E := by linarith
            _ ≤ _ := le_mul_of_one_le_right (by positivity) hone
        have hz' : ‖z‖ ^ 2 = ‖χ.LFunction (Thm4.half t)‖ ^ 4 := by
          dsimp [z]
          rw [norm_pow, ← pow_mul]
        rw [← hz']
        exact (hb₁.trans hb₂).trans (by change _ ≤ 4 * (‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 + ‖c₁‖ ^ 2) + R; linarith)
    · simp only [ite_eq_right hp]
      apply add_nonneg _ hR
      apply mul_nonneg (by norm_num)
      exact add_nonneg (add_nonneg (sq_nonneg _)
        (by simp [b, hp])) (by simp [c, hp])
  have ha' : (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, a χ t) ≤
      (9720 * Real.pi ^ 3) * X * L ^ 50 := by
    refine (leaf_smoothed_square_mean_value q hT S hspace hheight).trans ?_
    exact mul_le_mul_of_nonneg_left hp8 (by positivity)
  have hb' : (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, b χ t) ≤ B * X * L ^ 50 :=
    htail q T hT S hspace hheight
  have hc' : (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, c χ t) ≤ D * X * L ^ 50 := by
    refine (hhead q T hT S hspace hheight).trans ?_
    exact mul_le_mul_of_nonneg_left hp12 (by positivity)
  have hcount : (∑ χ : DirichletCharacter ℂ q, ((S χ).card : ℝ)) ≤ 12 * Real.pi ^ 3 * X := by
    refine (leaf_hybrid_sample_count q (by linarith) S hspace hheight).trans ?_
    have hh := mul_le_mul_of_nonneg_left (show T + 1 ≤ 2 * T by linarith) (Nat.cast_nonneg q)
    have hk : (q : ℝ) * (T + 1) + 1 ≤ 3 * X := by dsimp [X] at hX ⊢; linarith
    exact (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 4 * Real.pi ^ 3)).trans_eq (by ring)
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, (4 * (a χ t + b χ t + c χ t) + R) :=
      sum_le_sum (fun χ _ => sum_le_sum (fun t ht => hpoint χ t ht))
    _ = 4 * ((∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, a χ t) +
        (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, b χ t) +
        (∑ χ : DirichletCharacter ℂ q, ∑ t ∈ S χ, c χ t)) +
        (∑ χ : DirichletCharacter ℂ q, ((S χ).card : ℝ)) * R := by
      simp_rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← sum_mul]
      simp_rw [sum_add_distrib]
    _ ≤ 4 * ((9720 * Real.pi ^ 3) * X * L ^ 50 + B * X * L ^ 50 + D * X * L ^ 50) +
        (12 * Real.pi ^ 3 * X) * R :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha' hb') hc') (by norm_num))
        (mul_le_mul_of_nonneg_right hcount hR)
    _ = _ := by dsimp [R, L, X]; ring

/-- P0069 page 22, Lemma 7. Integrate the primitive sampled fourth moment
and sum over the inducing conductors. -/
theorem all_character_fourth_moment_of_split : MeanValue132.Lemma7 := by
  obtain ⟨C, hC, hsample⟩ := primitive_fourth_samples
  exact lemma7_of_primitive_samples C hC hsample

end LeanLab.BHP1997.SplitDecomp488a830
