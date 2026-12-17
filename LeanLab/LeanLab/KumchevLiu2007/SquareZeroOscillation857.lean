import LeanLab.KumchevLiu2007.VonMangoldtSquare857
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
Oscillatory integral for the zero-pair contribution in the squared-variable
short-interval mean square. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Set

/-- Differentiate the product of the base variable and the two shifted
complex powers. Each shift produces one rational error term. -/
theorem hasDerivAt_square_zero_pair {x s₁ s₂ : ℝ} (hx₁ : 0 < x + s₁) (hx₂ : 0 < x + s₂)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * (((t + s₁ : ℝ) : ℂ) ^ z₁ * ((t + s₂ : ℝ) : ℂ) ^ z₂))
      ((z₁ + z₂ + 1 -
        (z₁ * (s₁ : ℂ) / ((x + s₁ : ℝ) : ℂ) + z₂ * (s₂ : ℂ) / ((x + s₂ : ℝ) : ℂ))) *
        (((x + s₁ : ℝ) : ℂ) ^ z₁ * ((x + s₂ : ℝ) : ℂ) ^ z₂)) x := by
  have hpow (s : ℝ) (z : ℂ) (hx : 0 < x + s) (hz : z ≠ 0) :
      HasDerivAt (fun t : ℝ => ((t + s : ℝ) : ℂ) ^ z)
        (z * ((x + s : ℝ) : ℂ) ^ z / ((x + s : ℝ) : ℂ)) x := by
    have hadd : HasDerivAt (fun t : ℝ => t + s) 1 x := (hasDerivAt_id x).add_const s
    have h := (hasDerivAt_ofReal_cpow_const hx.ne' hz).scomp x hadd
    have hxC : ((x + s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    simpa only [Function.comp_def, mul_one, one_smul, Complex.cpow_sub _ _ hxC, Complex.cpow_one,
      mul_div_assoc] using h
  have h := (Complex.ofRealCLM.hasDerivAt).mul ((hpow s₁ z₁ hx₁ hz₁).mul (hpow s₂ z₂ hx₂ hz₂))
  have hx₁C : ((x + s₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx₁.ne'
  have hx₂C : ((x + s₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx₂.ne'
  convert h using 1 <;> first
    | rfl
    | simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, Pi.mul_apply]
      field_simp [hx₁C, hx₂C]
      push_cast
      ring

/-- The pair integral loses one inverse power of the difference of the zero
ordinates. One exponent represents the conjugate of the second zero. -/
theorem square_zero_pair_integral_le {Y u s₁ s₂ : ℝ} (hY : 0 < Y)
    (hs₁ : s₁ ∈ Icc 0 u) (hs₂ : s₂ ∈ Icc 0 u)
    (z₁ z₂ : ℂ) (hz₁ : z₁.re ∈ Icc (-1) (-1 / 2)) (hz₂ : z₂.re ∈ Icc (-1) (-1 / 2)) :
    ‖∫ t in Y / 4..Y, ((t + s₁ : ℝ) : ℂ) ^ z₁ * ((t + s₂ : ℝ) : ℂ) ^ z₂‖ ≤
      128 * (1 + u / Y * (‖z₁‖ + ‖z₂‖)) * Y ^ (z₁.re + z₂.re + 1) /
        (1 + |(z₁ + z₂).im|) := by
  let G (t : ℝ) := ((t + s₁ : ℝ) : ℂ) ^ z₁ * ((t + s₂ : ℝ) : ℂ) ^ z₂
  let F (t : ℝ) := (t : ℂ) * G t
  let E (t : ℝ) := (z₁ * (s₁ : ℂ) / ((t + s₁ : ℝ) : ℂ) +
    z₂ * (s₂ : ℂ) / ((t + s₂ : ℝ) : ℂ)) * G t
  let σ := z₁.re + z₂.re + 1
  let R := Y ^ σ
  let V := u / Y * (‖z₁‖ + ‖z₂‖)
  let κ := z₁ + z₂ + 1
  let d := |(z₁ + z₂).im|
  have hR : 0 < R := Real.rpow_pos_of_pos hY _
  have hu : 0 ≤ u := hs₁.1.trans hs₁.2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hd : 0 ≤ d := abs_nonneg _
  have hab : Y / 4 ≤ Y := by linarith
  have hσ₀ : -1 ≤ σ := by dsimp [σ]; linarith [hz₁.1, hz₂.1]
  have hσ₁ : σ ≤ 0 := by dsimp [σ]; linarith [hz₁.2, hz₂.2]
  have htpos {t : ℝ} (ht : t ∈ Icc (Y / 4) Y) : 0 < t := by linarith [ht.1]
  have hshift {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc (Y / 4) Y) : 0 < t + s := by
    linarith [htpos ht]
  have hbase : (Y / 4) ^ σ ≤ 4 * R := by
    rw [show Y / 4 = (1 / 4 : ℝ) * Y by ring, Real.mul_rpow (by norm_num) hY.le]
    apply mul_le_mul_of_nonneg_right _ hR.le
    calc
      _ ≤ (1 / 4 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hσ₀
      _ = 4 := by rw [Real.rpow_neg_one]; norm_num
  have hG {t : ℝ} (ht : t ∈ Icc (Y / 4) Y) : ‖G t‖ ≤ (4 * R) / t := by
    change ‖((t + s₁ : ℝ) : ℂ) ^ z₁ * ((t + s₂ : ℝ) : ℂ) ^ z₂‖ ≤ (4 * R) / t
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hshift hs₁.1 ht),
      Complex.norm_cpow_eq_rpow_re_of_pos (hshift hs₂.1 ht)]
    calc
      _ ≤ t ^ z₁.re * t ^ z₂.re :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos (htpos ht) (le_add_of_nonneg_right hs₁.1)
            (by linarith [hz₁.2]))
          (Real.rpow_le_rpow_of_nonpos (htpos ht) (le_add_of_nonneg_right hs₂.1)
            (by linarith [hz₂.2]))
          (Real.rpow_nonneg (hshift hs₂.1 ht).le _) (Real.rpow_nonneg (htpos ht).le _)
      _ = t ^ (σ - 1) := by
        rw [← Real.rpow_add (htpos ht)]
        congr 1
        dsimp [σ]
        ring
      _ = t ^ σ / t := by rw [Real.rpow_sub (htpos ht), Real.rpow_one]
      _ ≤ _ := div_le_div_of_nonneg_right
        ((Real.rpow_le_rpow_of_nonpos (by positivity : 0 < Y / 4) ht.1 hσ₁).trans hbase)
        (htpos ht).le
  have hG' {t : ℝ} (ht : t ∈ Icc (Y / 4) Y) : ‖G t‖ ≤ 16 * R / Y :=
    (hG ht).trans (by
      calc _ ≤ 4 * R / (Y / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) ht.1
        _ = _ := by field_simp; norm_num)
  have hF {t : ℝ} (ht : t ∈ Icc (Y / 4) Y) : ‖F t‖ ≤ 4 * R := by
    rw [show F t = (t : ℂ) * G t from rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (htpos ht).le]
    exact (mul_le_mul_of_nonneg_left (hG ht) (htpos ht).le).trans_eq
      (by field_simp [(htpos ht).ne'])
  have hRat {s : ℝ} (hs : s ∈ Icc 0 u) (z : ℂ) {t : ℝ} (ht : t ∈ Icc (Y / 4) Y) :
      ‖z * (s : ℂ) / ((t + s : ℝ) : ℂ)‖ ≤ (4 * u / Y) * ‖z‖ := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hs.1, Real.norm_of_nonneg (hshift hs.1 ht).le]
    calc
      _ ≤ ‖z‖ * u / (Y / 4) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _))
          (by positivity) (by linarith [ht.1, hs.1])
      _ = _ := by ring
  have hE {t : ℝ} (ht : t ∈ Icc (Y / 4) Y) : ‖E t‖ ≤ (4 * V) * (16 * R / Y) := by
    dsimp only [E]
    rw [norm_mul]
    apply mul_le_mul _ (hG' ht) (norm_nonneg _) (by positivity)
    calc
      _ ≤ (4 * u / Y) * ‖z₁‖ + (4 * u / Y) * ‖z₂‖ :=
        (norm_add_le _ _).trans (add_le_add (hRat hs₁ z₁ ht) (hRat hs₂ z₂ ht))
      _ = _ := by dsimp [V]; ring
  have intBound (f : ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K)
      (hf : ∀ t ∈ Icc (Y / 4) Y, ‖f t‖ ≤ K) : ‖∫ t in Y / 4..Y, f t‖ ≤ K * Y := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K) (fun t ht => ?_)).trans ?_
    · rw [uIoc_of_le hab] at ht
      exact hf t ⟨ht.1.le, ht.2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact mul_le_mul_of_nonneg_left (by linarith) hK
  have hIG : ‖∫ t in Y / 4..Y, G t‖ ≤ 16 * R :=
    (intBound G (by positivity) (fun _ => hG')).trans_eq (by field_simp)
  have hIE : ‖∫ t in Y / 4..Y, E t‖ ≤ 64 * V * R :=
    (intBound E (by positivity) (fun _ => hE)).trans_eq (by field_simp; ring)
  have hcontPow {t : ℝ} (ht : t ∈ Icc (Y / 4) Y) {s : ℝ}
      (hs : 0 ≤ s) (z : ℂ) : ContinuousAt (fun v : ℝ => ((v + s : ℝ) : ℂ) ^ z) t := by
    have hadd : ContinuousAt (fun v : ℝ => v + s) t := continuousAt_id.add continuousAt_const
    exact (Complex.continuousAt_ofReal_cpow_const (t + s) z (Or.inr (hshift hs ht).ne')).comp_of_eq hadd rfl
  have hcontG : ContinuousOn G (uIcc (Y / 4) Y) := by
    rw [uIcc_of_le hab]
    intro t ht
    exact ((hcontPow ht hs₁.1 z₁).mul (hcontPow ht hs₂.1 z₂)).continuousWithinAt
  have hcontE : ContinuousOn E (uIcc (Y / 4) Y) := by
    rw [uIcc_of_le hab]
    intro t ht
    have hrat (s : ℝ) (hs : 0 ≤ s) (z : ℂ) :
        ContinuousAt (fun v : ℝ => z * (s : ℂ) / ((v + s : ℝ) : ℂ)) t := by
      exact continuousAt_const.div (by fun_prop) (Complex.ofReal_ne_zero.mpr (hshift hs ht).ne')
    exact (((hrat s₁ hs₁.1 z₁).add (hrat s₂ hs₂.1 z₂)).mul
      ((hcontPow ht hs₁.1 z₁).mul (hcontPow ht hs₂.1 z₂))).continuousWithinAt
  have hderiv : ∀ t ∈ uIcc (Y / 4) Y, HasDerivAt F (κ * G t - E t) t := by
    rw [uIcc_of_le hab]
    intro t ht
    have hne (z : ℂ) (hz : z.re ≤ -1 / 2) : z ≠ 0 := by
      intro h
      norm_num [h] at hz
    have h := hasDerivAt_square_zero_pair (hshift hs₁.1 ht) (hshift hs₂.1 ht)
      (hne z₁ hz₁.2) (hne z₂ hz₂.2)
    simpa only [κ, E, G, F, sub_mul] using h
  have hIntG : IntervalIntegrable G volume (Y / 4) Y := hcontG.intervalIntegrable
  have hIntE : IntervalIntegrable E volume (Y / 4) Y := hcontE.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hIntG.const_mul κ).sub hIntE)
  rw [intervalIntegral.integral_sub (hIntG.const_mul κ) hIntE, intervalIntegral.integral_const_mul] at hFTC
  have hId := sub_eq_iff_eq_add.mp hFTC
  have hprod : ‖κ‖ * ‖∫ t in Y / 4..Y, G t‖ ≤ 64 * (1 + V) * R := by
    rw [← norm_mul, hId]
    refine (norm_add_le _ _).trans ?_
    have hEnds := norm_sub_le (F Y) (F (Y / 4))
    have hFY := hF (right_mem_Icc.mpr hab)
    have hFa := hF (left_mem_Icc.mpr hab)
    linarith [hEnds, hIE, hFY, hFa]
  have hκ : d ≤ ‖κ‖ := by simpa only [d, κ, Complex.add_im, Complex.one_im, add_zero]
    using Complex.abs_im_le_norm κ
  change ‖∫ t in Y / 4..Y, G t‖ ≤ 128 * (1 + V) * R / (1 + d)
  apply (le_div_iff₀ (by positivity : 0 < 1 + d)).mpr
  by_cases hd₁ : d ≤ 1
  · have h := mul_le_mul hIG (show 1 + d ≤ 2 by linarith) (by positivity) (by positivity)
    nlinarith [mul_nonneg hV hR.le]
  · have h := mul_le_mul_of_nonneg_left (show 1 + d ≤ 2 * ‖κ‖ by linarith)
      (norm_nonneg (∫ t in Y / 4..Y, G t))
    nlinarith only [h, hprod]

/-- A bound on the sums of the inverse ordinate gaps controls the symmetric
zero-pair sum by a single weighted square sum. -/
theorem inverse_gap_pair_sum_le {ι : Type*} (S : Finset ι) (a γ : ι → ℝ) (D : ℝ)
    (hRow : ∀ i ∈ S, (∑ j ∈ S, (1 + |γ i - γ j|)⁻¹) ≤ D) :
    (∑ i ∈ S, ∑ j ∈ S, a i * a j * (1 + |γ i - γ j|)⁻¹) ≤
      D * ∑ i ∈ S, a i ^ 2 := by
  let w (i j : ι) := (1 + |γ i - γ j|)⁻¹
  have hw (i j : ι) : 0 ≤ w i j := by dsimp [w]; positivity
  have hwSym (i j : ι) : w j i = w i j := by dsimp [w]; rw [abs_sub_comm (γ j)]
  have hSwap : (∑ i ∈ S, ∑ j ∈ S, a j ^ 2 * w i j) =
      ∑ i ∈ S, ∑ j ∈ S, a i ^ 2 * w i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => by rw [hwSym])
  have hPair : 2 * (∑ i ∈ S, ∑ j ∈ S, a i * a j * w i j) ≤
      2 * (∑ i ∈ S, ∑ j ∈ S, a i ^ 2 * w i j) := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, 2 * (a i * a j * w i j) := by simp only [Finset.mul_sum]
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, (a i ^ 2 + a j ^ 2) * w i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          have h := mul_le_mul_of_nonneg_right
            (show 2 * (a i * a j) ≤ a i ^ 2 + a j ^ 2 by nlinarith [sq_nonneg (a i - a j)])
            (hw i j)
          simpa only [mul_assoc] using h
      _ = _ := by simp only [add_mul, Finset.sum_add_distrib, hSwap, two_mul]
  change (∑ i ∈ S, ∑ j ∈ S, a i * a j * w i j) ≤ _
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, a i ^ 2 * w i j := by linarith only [hPair]
    _ = ∑ i ∈ S, a i ^ 2 * ∑ j ∈ S, w i j := by simp only [Finset.mul_sum]
    _ ≤ ∑ i ∈ S, a i ^ 2 * D :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hRow i hi) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

example := hasDerivAt_square_zero_pair (x := 1) (s₁ := 0) (s₂ := 1)
  (by norm_num) (by norm_num) (z₁ := -1) (z₂ := -1) (by norm_num) (by norm_num)

example := square_zero_pair_integral_le (Y := 4) (u := 1) (s₁ := 0) (s₂ := 1)
  (by norm_num) (by simp) (by simp) (-1) (-1)
  (by norm_num [Complex.neg_re, Complex.one_re]) (by norm_num [Complex.neg_re, Complex.one_re])

example := inverse_gap_pair_sum_le ({0} : Finset ℕ) (fun _ => 1) (fun _ => 0) 1
  (by simp)

/-- An integral of shifted powers depends continuously on the positive base. -/
theorem continuousOn_shift_cpow_integral {u : ℝ} (hu : 0 ≤ u) (z : ℂ) (hz : z ≠ -1) :
    ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..u, ((t + s : ℝ) : ℂ) ^ z) (Ioi 0) := by
  have hPow (s : ℝ) (hs : 0 ≤ s) :
      ContinuousOn (fun t : ℝ => ((t + s : ℝ) : ℂ) ^ (z + 1)) (Ioi 0) := by
    intro t ht
    have h : 0 < t + s := add_pos_of_pos_of_nonneg ht hs
    have hadd : ContinuousAt (fun v : ℝ => v + s) t := continuousAt_id.add continuousAt_const
    exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr h.ne')).comp_of_eq hadd rfl).continuousWithinAt
  refine (((hPow u hu).sub (hPow 0 le_rfl)).div_const (z + 1)).congr fun t ht => ?_
  change (∫ s in (0 : ℝ)..u, ((t + s : ℝ) : ℂ) ^ z) =
    ((((t + u : ℝ) : ℂ) ^ (z + 1)) - (((t + 0 : ℝ) : ℂ) ^ (z + 1))) / (z + 1)
  rw [intervalIntegral.integral_comp_add_left (f := fun x : ℝ => (x : ℂ) ^ z), add_zero,
    integral_cpow]
  right
  refine ⟨hz, ?_⟩
  rw [uIcc_of_le (le_add_of_nonneg_right hu)]
  exact fun h => (not_le_of_gt ht) h.1

/-- Averaging each power over the shift interval multiplies the pair bound
by the squared shift width. -/
theorem square_zero_pair_shift_integral_le {Y u : ℝ} (hY : 0 < Y) (hu : 0 ≤ u)
    (z₁ z₂ : ℂ) (hz₁ : z₁.re ∈ Icc (-1) (-1 / 2)) (hz₂ : z₂.re ∈ Icc (-1) (-1 / 2))
    (hz₂' : z₂ ≠ -1) :
    ‖∫ t in Y / 4..Y,
        (∫ s in (0 : ℝ)..u, ((t + s : ℝ) : ℂ) ^ z₁) *
        (∫ s in (0 : ℝ)..u, ((t + s : ℝ) : ℂ) ^ z₂)‖ ≤
      (128 * (1 + u / Y * (‖z₁‖ + ‖z₂‖)) * Y ^ (z₁.re + z₂.re + 1) /
        (1 + |(z₁ + z₂).im|)) * u ^ 2 := by
  let I := Icc (Y / 4) Y
  let J := Icc (0 : ℝ) u
  let P (z : ℂ) (t s : ℝ) := ((t + s : ℝ) : ℂ) ^ z
  let Q (t : ℝ) := ∫ s in (0 : ℝ)..u, P z₂ t s
  let K := 128 * (1 + u / Y * (‖z₁‖ + ‖z₂‖)) * Y ^ (z₁.re + z₂.re + 1) /
    (1 + |(z₁ + z₂).im|)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hYorder : Y / 4 ≤ Y := by linarith
  have hpositive {t s : ℝ} (ht : t ∈ I) (hs : s ∈ J) : 0 < t + s := by
    linarith [ht.1, hs.1]
  have hp (z : ℂ) : ContinuousOn (Function.uncurry (P z)) (I ×ˢ J) := by
    intro p hp
    have h : 0 < p.1 + p.2 := hpositive hp.1 hp.2
    have hadd : ContinuousAt (fun v : ℝ × ℝ => v.1 + v.2) p := by fun_prop
    have hcomp := (Complex.continuousAt_ofReal_cpow_const _ z (Or.inr h.ne')).comp_of_eq hadd rfl
    exact hcomp.continuousWithinAt
  have hslice (z : ℂ) (s : ℝ) (hs : s ∈ J) : ContinuousOn (fun t => P z t s) I :=
    (hp z).comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, hs⟩)
  have hQ : ContinuousOn Q I := (continuousOn_shift_cpow_integral hu z₂ hz₂').mono
    (fun t ht => by
      change 0 < t
      exact (show 0 < Y / 4 by positivity).trans_le ht.1)
  have hSwap₁ :
      (∫ t in Y / 4..Y, (∫ s in (0 : ℝ)..u, P z₁ t s) * Q t) =
        ∫ s in (0 : ℝ)..u, ∫ t in Y / 4..Y, P z₁ t s * Q t := by
    simp_rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral_intervalIntegral_swap
    have hcont : ContinuousOn (Function.uncurry fun t s => P z₁ t s * Q t) (I ×ˢ J) :=
      (hp z₁).mul (hQ.comp continuous_fst.continuousOn (fun _ h => h.1))
    rw [uIoc_of_le hYorder, uIoc_of_le hu]
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hSwap₂ (s₁ : ℝ) (hs₁ : s₁ ∈ J) :
      (∫ t in Y / 4..Y, P z₁ t s₁ * Q t) =
        ∫ s₂ in (0 : ℝ)..u, ∫ t in Y / 4..Y, P z₁ t s₁ * P z₂ t s₂ := by
    dsimp only [Q]
    simp_rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral_intervalIntegral_swap
    have hcont : ContinuousOn (Function.uncurry fun t s => P z₁ t s₁ * P z₂ t s) (I ×ˢ J) :=
      ((hslice z₁ s₁ hs₁).comp continuous_fst.continuousOn (fun _ h => h.1)).mul (hp z₂)
    rw [uIoc_of_le hYorder, uIoc_of_le hu]
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  change ‖∫ t in Y / 4..Y, (∫ s in (0 : ℝ)..u, P z₁ t s) * Q t‖ ≤ K * u ^ 2
  rw [hSwap₁]
  have hSwap : (∫ s₁ in (0 : ℝ)..u, ∫ t in Y / 4..Y, P z₁ t s₁ * Q t) =
      ∫ s₁ in (0 : ℝ)..u, ∫ s₂ in (0 : ℝ)..u, ∫ t in Y / 4..Y, P z₁ t s₁ * P z₂ t s₂ := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu] at hs
    exact hSwap₂ s hs
  rw [hSwap]
  have normBound (f : ℝ → ℂ) (M : ℝ) (hf : ∀ s ∈ J, ‖f s‖ ≤ M) :
      ‖∫ s in (0 : ℝ)..u, f s‖ ≤ M * u := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (f := f)
      (a := 0) (b := u) (fun s hs => by
        rw [uIoc_of_le hu] at hs
        exact hf s ⟨hs.1.le, hs.2⟩)
    simpa only [sub_zero, abs_of_nonneg hu] using h
  calc
    _ ≤ (K * u) * u := normBound _ _ (fun s₁ hs₁ =>
      normBound _ _ fun s₂ hs₂ => square_zero_pair_integral_le hY hs₁ hs₂ z₁ z₂ hz₁ hz₂)
    _ = _ := by ring

example := square_zero_pair_shift_integral_le (Y := 4) (u := 1)
  (by norm_num) (by norm_num) (-(3 / 4) : ℂ) (-(3 / 4) : ℂ)
  (by norm_num [Complex.div_re]) (by norm_num [Complex.div_re]) (by norm_num)

/-- The local ordinate counts enter the square mean only through the row sum
of the inverse gap kernel. Indices allow a zero to appear with multiplicity. -/
theorem square_shifted_zero_sum_energy_le {ι : Type*} (S : Finset ι) (z c : ι → ℂ)
    {Y u M D : ℝ} (hY : 0 < Y) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hz : ∀ i ∈ S, -1 < (z i).re ∧ (z i).re ≤ -1 / 2 ∧ ‖z i‖ ≤ M)
    (hRow : ∀ i ∈ S, (∑ j ∈ S, (1 + |(z i).im - (z j).im|)⁻¹) ≤ D) :
    (∫ t in Y / 4..Y, ‖∑ i ∈ S, c i * ∫ s in (0 : ℝ)..u, ((t + s : ℝ) : ℂ) ^ z i‖ ^ 2) ≤
      128 * (1 + u / Y * (2 * M)) * u ^ 2 * D *
        ∑ i ∈ S, (‖c i‖ * Y ^ ((z i).re + 1 / 2)) ^ 2 := by
  let I := Icc (Y / 4) Y
  let P (w : ℂ) (t : ℝ) := ∫ s in (0 : ℝ)..u, ((t + s : ℝ) : ℂ) ^ w
  let F (i : ι) (t : ℝ) := c i * P (z i) t
  let a (i : ι) := ‖c i‖ * Y ^ ((z i).re + 1 / 2)
  let γ (i : ι) := (z i).im
  let K := 128 * (1 + u / Y * (2 * M)) * u ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hYorder : Y / 4 ≤ Y := by linarith
  have hI {t : ℝ} (ht : t ∈ I) : 0 < t := (show 0 < Y / 4 by positivity).trans_le ht.1
  have hz' (i : ι) (hi : i ∈ S) : z i ≠ -1 := by
    intro he
    have h := (hz i hi).1
    rw [he] at h
    norm_num at h
  have hF (i : ι) (hi : i ∈ S) : ContinuousOn (F i) I :=
    continuousOn_const.mul ((continuousOn_shift_cpow_integral hu (z i) (hz' i hi)).mono
      (fun _ ht => hI ht))
  have hPairCont (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      ContinuousOn (fun t => F i t * (starRingEnd ℂ) (F j t)) (uIcc (Y / 4) Y) := by
    rw [uIcc_of_le hYorder]
    exact (hF i hi).mul (hF j hj).star
  let G (i j : ι) (t : ℝ) := (F i t * (starRingEnd ℂ) (F j t)).re
  have hG (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      IntervalIntegrable (G i j) volume (Y / 4) Y :=
    (Complex.continuous_re.comp_continuousOn (hPairCont i j hi hj)).intervalIntegrable
  have hExpand (t : ℝ) : ‖∑ i ∈ S, F i t‖ ^ 2 = ∑ i ∈ S, ∑ j ∈ S, G i j t := by
    rw [Complex.sq_norm]
    have h := congrArg Complex.re (Complex.mul_conj (∑ i ∈ S, F i t))
    simp only [Complex.ofReal_re] at h
    rw [← h]
    simp only [G, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
  have hGsum (i : ι) (hi : i ∈ S) :
      IntervalIntegrable (fun t => ∑ j ∈ S, G i j t) volume (Y / 4) Y := by
    convert IntervalIntegrable.sum S (fun j hj => hG i j hi hj) using 1
    ext t
    rw [Finset.sum_apply]
  have hConj (t : ℝ) (ht : t ∈ I) (w : ℂ) :
      (starRingEnd ℂ) (P w t) = P ((starRingEnd ℂ) w) t := by
    rw [show (starRingEnd ℂ) (P w t) =
      (∫ s in (0 : ℝ)..u, (starRingEnd ℂ) (((t + s : ℝ) : ℂ) ^ w)) from
        (intervalIntegral.intervalIntegral_conj (𝕜 := ℂ)).symm]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu] at hs
    have hts : 0 ≤ t + s := add_nonneg (hI ht).le hs.1
    have harg : (((t + s : ℝ) : ℂ)).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hts]
      exact Real.pi_ne_zero.symm
    simpa only [Complex.conj_ofReal] using
      (Complex.cpow_conj (((t + s : ℝ) : ℂ)) w harg).symm
  have hBound (i j : ι) (hi : i ∈ S) (hj : j ∈ S) :
      (∫ t in Y / 4..Y, G i j t) ≤ K * (a i * a j * (1 + |γ i - γ j|)⁻¹) := by
    let w := (starRingEnd ℂ) (z j)
    have hw : w.re = (z j).re := Complex.conj_re _
    have hw' : w ≠ -1 := by
      intro he
      have h := congrArg (starRingEnd ℂ) he
      exact hz' j hj (by simpa [w] using h)
    have hnorm : ‖w‖ = ‖z j‖ := Complex.norm_conj _
    have him : (z i + w).im = γ i - γ j := by
      simp only [γ, w, Complex.add_im, Complex.conj_im, sub_eq_add_neg]
    have hInt :
        (∫ t in Y / 4..Y, F i t * (starRingEnd ℂ) (F j t)) =
          (c i * (starRingEnd ℂ) (c j)) * (∫ t in Y / 4..Y, P (z i) t * P w t) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hYorder] at ht
      dsimp only [F]
      rw [map_mul, hConj t ht]
      ring
    have hPair := square_zero_pair_shift_integral_le hY hu (z i) w
      ⟨(hz i hi).1.le, (hz i hi).2.1⟩ ⟨hw ▸ (hz j hj).1.le, hw ▸ (hz j hj).2.1⟩ hw'
    change ‖∫ t in Y / 4..Y, P (z i) t * P w t‖ ≤ _ at hPair
    rw [hw, hnorm, him] at hPair
    have hpow : Y ^ ((z i).re + (z j).re + 1) =
        Y ^ ((z i).re + 1 / 2) * Y ^ ((z j).re + 1 / 2) := by
      rw [← Real.rpow_add hY]
      congr 1
      ring
    calc
      _ = (∫ t in Y / 4..Y, F i t * (starRingEnd ℂ) (F j t)).re :=
        intervalIntegral.intervalIntegral_re (hPairCont i j hi hj).intervalIntegrable
      _ ≤ ‖∫ t in Y / 4..Y, F i t * (starRingEnd ℂ) (F j t)‖ := Complex.re_le_norm _
      _ = ‖c i‖ * ‖c j‖ * ‖∫ t in Y / 4..Y, P (z i) t * P w t‖ := by
        rw [hInt, norm_mul, norm_mul, Complex.norm_conj]
      _ ≤ ‖c i‖ * ‖c j‖ *
          ((128 * (1 + u / Y * (2 * M)) * Y ^ ((z i).re + (z j).re + 1) /
            (1 + |γ i - γ j|)) * u ^ 2) := by
        have htotal : ‖z i‖ + ‖z j‖ ≤ 2 * M := by
          linarith [(hz i hi).2.2, (hz j hj).2.2]
        apply mul_le_mul_of_nonneg_left (hPair.trans ?_) (by positivity)
        gcongr
      _ = _ := by dsimp [a, K]; rw [hpow]; ring
  change (∫ t in Y / 4..Y, ‖∑ i ∈ S, F i t‖ ^ 2) ≤ K * D * _
  simp_rw [hExpand]
  rw [intervalIntegral.integral_finsetSum hGsum]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, K * (a i * a j * (1 + |γ i - γ j|)⁻¹) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [intervalIntegral.integral_finsetSum (fun j hj => hG i j hi hj)]
      exact Finset.sum_le_sum (fun j hj => hBound i j hi hj)
    _ = K * ∑ i ∈ S, ∑ j ∈ S, a i * a j * (1 + |γ i - γ j|)⁻¹ := by
      simp only [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (inverse_gap_pair_sum_le S a γ D hRow) hK).trans_eq (by ring)

example := continuousOn_shift_cpow_integral (u := 1) zero_le_one (0 : ℂ) (by norm_num)

example := square_shifted_zero_sum_energy_le ({0} : Finset ℕ) (fun _ => -(3 / 4)) (fun _ => 1)
  (Y := 4) (u := 1) (M := 1) (D := 1) (by norm_num) (by norm_num) (by norm_num)
  (by simp [div_le_iff₀]; norm_num [norm_div]) (by simp)

/-- Square mean for the zero increments that occur in the truncated explicit
formula. The weights in the resulting single sum are the squared coefficient
norms times Y to the real part of the zero minus one. -/
theorem square_zero_increment_energy_le {ι : Type*} (S : Finset ι) (ρ c : ι → ℂ)
    {Y u M D : ℝ} (hY : 0 < Y) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hρ : ∀ i ∈ S, 0 < (ρ i).re ∧ (ρ i).re ≤ 1 ∧ ‖ρ i / 2 - 1‖ ≤ M)
    (hRow : ∀ i ∈ S, (∑ j ∈ S, (1 + |(ρ i).im / 2 - (ρ j).im / 2|)⁻¹) ≤ D) :
    (∫ t in Y / 4..Y,
      ‖∑ i ∈ S, c i * ((((Real.sqrt (t + u) : ℝ) : ℂ) ^ ρ i -
        ((Real.sqrt t : ℝ) : ℂ) ^ ρ i) / ρ i)‖ ^ 2) ≤
      32 * (1 + u / Y * (2 * M)) * u ^ 2 * D * ∑ i ∈ S, ‖c i‖ ^ 2 * Y ^ ((ρ i).re - 1) := by
  let z (i : ι) := ρ i / 2 - 1
  let d (i : ι) := c i * (1 / 2 : ℂ)
  have hre (i : ι) : (z i).re = (ρ i).re / 2 - 1 := by
    simp [z, Complex.sub_re]
  have him (i : ι) : (z i).im = (ρ i).im / 2 := by
    simp [z, Complex.sub_im]
  have hz (i : ι) (hi : i ∈ S) : -1 < (z i).re ∧ (z i).re ≤ -1 / 2 ∧ ‖z i‖ ≤ M := by
    rw [hre]
    obtain ⟨hp, hle, hn⟩ := hρ i hi
    exact ⟨by linarith, by linarith, hn⟩
  have hh := square_shifted_zero_sum_energy_le S z d hY hu hM hz (by simpa only [him] using hRow)
  have hYorder : Y / 4 ≤ Y := by linarith
  have hEq :
      (∫ t in Y / 4..Y,
        ‖∑ i ∈ S, c i * ((((Real.sqrt (t + u) : ℝ) : ℂ) ^ ρ i -
          ((Real.sqrt t : ℝ) : ℂ) ^ ρ i) / ρ i)‖ ^ 2) =
      ∫ t in Y / 4..Y, ‖∑ i ∈ S, d i * ∫ s in (0 : ℝ)..u, ((t + s : ℝ) : ℂ) ^ z i‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hYorder] at ht
    have ht' : 0 < t := (show 0 < Y / 4 by positivity).trans_le ht.1
    apply congrArg (fun v : ℂ => ‖v‖ ^ 2)
    apply Finset.sum_congr rfl
    intro i hi
    have hne : ρ i ≠ 0 := by
      intro he
      have hp := (hρ i hi).1
      rw [he, Complex.zero_re] at hp
      exact (lt_irrefl 0) hp
    rw [square_zero_increment_integral ht' hu hne]
    exact (mul_assoc ..).symm
  have hWeight (i : ι) :
      (‖d i‖ * Y ^ ((z i).re + 1 / 2)) ^ 2 = (‖c i‖ ^ 2 * Y ^ ((ρ i).re - 1)) / 4 := by
    have hpow : (Y ^ ((z i).re + 1 / 2)) ^ 2 = Y ^ ((ρ i).re - 1) := by
      rw [← Real.rpow_mul_natCast hY.le, hre]
      congr 1
      push_cast
      ring
    rw [mul_pow, hpow, show ‖d i‖ = ‖c i‖ * (1 / 2) by
      simp [d], mul_pow]
    ring
  rw [hEq]
  apply hh.trans_eq
  simp_rw [hWeight, ← Finset.sum_div]
  ring

example := square_zero_increment_energy_le ({0} : Finset ℕ) (fun _ => (1 / 2 : ℂ)) (fun _ => 1)
  (Y := 4) (u := 1) (M := 2) (D := 1) (by norm_num) (by norm_num) (by norm_num)
  (by simp; norm_num [show (1 / 2 : ℂ) / 2 - 1 = - (3 / 4) by ring, norm_div])
  (by simp)

/-- Sum the inverse gap kernel over shells of integer width. Each shell lies in
two unit intervals. The number of shells costs only a harmonic factor. -/
theorem inverse_gap_row_le {ι : Type*} (S : Finset ι) (γ : ι → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (hγ : ∀ j ∈ S, |γ j| ≤ T) (N : ℕ)
    (hCount : ∀ x : ℝ, (S.filter (fun j => x ≤ γ j ∧ γ j ≤ x + 1)).card ≤ N)
    (i : ι) (hi : i ∈ S) :
    (∑ j ∈ S, (1 + |γ i - γ j|)⁻¹) ≤ 2 * (N : ℝ) * (1 + Real.log (2 * T + 1)) := by
  classical
  let δ (j : ι) := |γ i - γ j|
  let b (j : ι) := ⌊δ j⌋₊
  let K := ⌊2 * T⌋₊ + 1
  have hmap (j : ι) (hj : j ∈ S) : b j ∈ Finset.range K := by
    have hdist : δ j ≤ 2 * T := by
      dsimp [δ]
      rw [abs_le]
      obtain ⟨hi₁, hi₂⟩ := abs_le.mp (hγ i hi)
      obtain ⟨hj₁, hj₂⟩ := abs_le.mp (hγ j hj)
      constructor <;> linarith
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hdist))
  have hShell (k : ℕ) :
      (∑ j ∈ S.filter (fun j => b j = k), (1 + δ j)⁻¹) ≤
        (2 * (N : ℝ)) * ((k : ℝ) + 1)⁻¹ := by
    let F := S.filter (fun j => b j = k)
    let L := S.filter (fun j => γ i - (k + 1) ≤ γ j ∧ γ j ≤ γ i - (k + 1) + 1)
    let R := S.filter (fun j => γ i + k ≤ γ j ∧ γ j ≤ γ i + k + 1)
    have hfloor (j : ι) (hj : j ∈ F) : (k : ℝ) ≤ δ j ∧ δ j < (k : ℝ) + 1 := by
      have h := (Finset.mem_filter.mp hj).2
      rw [← h]
      exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
    have hSub : F ⊆ L ∪ R := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).1
      obtain ⟨hl, hu⟩ := hfloor j hj
      dsimp [δ] at hl hu
      apply Finset.mem_union.mpr
      rcases le_total (γ j) (γ i) with h | h
      · left
        rw [abs_of_nonneg (sub_nonneg.mpr h)] at hl hu
        exact Finset.mem_filter.mpr ⟨hj', by constructor <;> linarith⟩
      · right
        rw [abs_of_nonpos (sub_nonpos.mpr h)] at hl hu
        exact Finset.mem_filter.mpr ⟨hj', by constructor <;> linarith⟩
    have hCards : F.card ≤ 2 * N := by
      calc
        _ ≤ (L ∪ R).card := Finset.card_le_card hSub
        _ ≤ L.card + R.card := Finset.card_union_le L R
        _ ≤ 2 * N := by simpa only [two_mul] using add_le_add (hCount _) (hCount _)
    calc
      _ ≤ ∑ _j ∈ F, ((k : ℝ) + 1)⁻¹ := Finset.sum_le_sum fun j hj => by
        rw [add_comm (k : ℝ)]
        exact inv_anti₀ (by positivity) (add_le_add_right (hfloor j hj).1 1)
      _ = (F.card : ℝ) * ((k : ℝ) + 1)⁻¹ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCards) (by positivity)
  have hK : (K : ℝ) ≤ 2 * T + 1 := by
    simp only [K, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (show 0 ≤ 2 * T by positivity)) 1
  have hK0 : (0 : ℝ) < K := by dsimp [K]; positivity
  change ∑ j ∈ S, (1 + δ j)⁻¹ ≤ _
  calc
    _ = ∑ k ∈ Finset.range K, ∑ j ∈ S.filter (fun j => b j = k), (1 + δ j)⁻¹ :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ k ∈ Finset.range K, (2 * (N : ℝ)) * ((k : ℝ) + 1)⁻¹ :=
      Finset.sum_le_sum fun k _ => hShell k
    _ = 2 * (N : ℝ) * (harmonic K : ℝ) := by
      simp [harmonic, Finset.mul_sum, Rat.cast_sum]
    _ ≤ 2 * (N : ℝ) * (1 + Real.log (K : ℝ)) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (Real.log_le_log hK0 hK) 1) (by positivity)

example : ∀ i ∈ ({0} : Finset ℕ), (∑ _j ∈ ({0} : Finset ℕ),
    (1 + |(0 : ℝ) - 0|)⁻¹) ≤ 2 * (1 : ℝ) * (1 + Real.log (2 * 1 + 1)) := by
  intro i hi
  simpa only [Nat.cast_one] using
    inverse_gap_row_le {0} (fun _ => 0) (T := 1) (by norm_num) (by simp) 1
      (by intro x; exact (Finset.card_filter_le _ _).trans_eq (by simp)) i hi

/-- A short sum approximated by the explicit-formula zero sum inherits its
square mean. The remainder enters through its own square mean, which allows
an error supported only at the upper endpoint. -/
theorem square_window_energy_of_zero_approximation {ι : Type*} (S : Finset ι) (ρ c : ι → ℂ)
    {Y u M D E : ℝ} (hY : 0 < Y) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hρ : ∀ i ∈ S, 0 < (ρ i).re ∧ (ρ i).re ≤ 1 ∧ ‖ρ i / 2 - 1‖ ≤ M)
    (hRow : ∀ i ∈ S, (∑ j ∈ S, (1 + |(ρ i).im / 2 - (ρ j).im / 2|)⁻¹) ≤ D)
    (F : ℝ → ℂ) :
    let Z (t : ℝ) := ∑ i ∈ S, c i * ((((Real.sqrt (t + u) : ℝ) : ℂ) ^ ρ i -
      ((Real.sqrt t : ℝ) : ℂ) ^ ρ i) / ρ i)
    IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume (Y / 4) Y →
    IntervalIntegrable (fun t => ‖Z t‖ ^ 2) volume (Y / 4) Y →
    IntervalIntegrable (fun t => ‖F t - Z t‖ ^ 2) volume (Y / 4) Y →
    (∫ t in Y / 4..Y, ‖F t - Z t‖ ^ 2) ≤ E →
    (∫ t in Y / 4..Y, ‖F t‖ ^ 2) ≤
      2 * E + 64 * (1 + u / Y * (2 * M)) * u ^ 2 * D *
        ∑ i ∈ S, ‖c i‖ ^ 2 * Y ^ ((ρ i).re - 1) := by
  intro Z hF hZ hDiff hErr
  have hInt := intervalIntegral.integral_mono_on (show Y / 4 ≤ Y by linarith) hF
    ((hDiff.const_mul (2 : ℝ)).add (hZ.const_mul (2 : ℝ))) ?_
  swap
  · intro t _
    have h := norm_le_insert' (F t) (Z t)
    calc
      _ ≤ (‖Z t‖ + ‖F t - Z t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ ≤ _ := by nlinarith [sq_nonneg (‖F t - Z t‖ - ‖Z t‖)]
  rw [intervalIntegral.integral_add (hDiff.const_mul _) (hZ.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hInt
  have hZero := square_zero_increment_energy_le S ρ c hY hu hM hρ hRow
  change (∫ t in Y / 4..Y, ‖Z t‖ ^ 2) ≤ _ at hZero
  have h := add_le_add (mul_le_mul_of_nonneg_left hErr zero_le_two)
    (mul_le_mul_of_nonneg_left hZero zero_le_two)
  exact hInt.trans (h.trans_eq (by ring))

end LeanLab.KumchevLiu2007.BlockSplit628
