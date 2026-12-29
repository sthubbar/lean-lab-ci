import LeanLab.LPZ2007.GrahamPerron
import LeanLab.LPZ2007.GrahamCoprimeMoebius
import LeanLab.PNTPort.StrongPNT.ZetaBounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Thickening

/-!
The smoothed form of Graham 1978 page 85 displays 7 and 8.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Complex Set Filter MeasureTheory Asymptotics Metric
open scoped Topology Interval ArithmeticFunction.Moebius

/-- On a fixed bounded height interval, the pole-normalized zeta
function has a uniformly bounded reciprocal in a strip about one.
This is the bounded-height part of the contour for Graham 1978,
page 85, display 8. -/
theorem graham_bounded_height_zeta_inverse (H : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ σ t : ℝ, |σ - 1| ≤ δ → |t| ≤ H →
        riemannZeta₁ (σ + t * I) ≠ 0 ∧ ‖(riemannZeta₁ (σ + t * I))⁻¹‖ ≤ C := by
  let K := (fun t : ℝ => (1 : ℂ) + t * I) '' Icc (-H) H
  let U := {s : ℂ | riemannZeta₁ s ≠ 0}
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hU : IsOpen U :=
    isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const
  have hKU : K ⊆ U := by
    rintro _ ⟨t, _, rfl⟩
    by_cases hs : (1 : ℂ) + t * I = 1
    · simp [U, hs]
    · have hζ : riemannZeta (1 + t * I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp)
      unfold U
      intro h
      apply hζ
      rw [riemannZeta_eq_inv_sub_mul hs, h, mul_zero]
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨τ, hτ, hτK⟩ := hK.exists_isCompact_cthickening
  let δ := min ρ τ
  have hδ : 0 < δ := lt_min hρ hτ
  have hδU : cthickening δ K ⊆ U :=
    (cthickening_mono (min_le_left _ _) K).trans hρU
  have hδK : IsCompact (cthickening δ K) :=
    hτK.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) K)
  have hC : ContinuousOn (fun s : ℂ => ‖(riemannZeta₁ s)⁻¹‖) (cthickening δ K) :=
    (differentiable_riemannZeta₁.continuous.continuousOn.inv₀ (fun _ hs => hδU hs)).norm
  obtain ⟨B, hB⟩ := (hδK.image_of_continuousOn hC).bddAbove
  refine ⟨δ, max 1 B, hδ, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro σ t hσ ht
  have htK : (1 : ℂ) + t * I ∈ K := ⟨t, abs_le.mp ht, rfl⟩
  have hst : (σ : ℂ) + t * I ∈ cthickening δ K := by
    apply closedBall_subset_cthickening htK δ
    rw [mem_closedBall, dist_eq_norm, add_sub_add_right_eq_sub, ← ofReal_one, ← ofReal_sub, norm_real]
    exact hσ
  exact ⟨hδU hst, (hB ⟨_, hst, rfl⟩).trans (le_max_right _ _)⟩

/-- A uniform strip and reciprocal bound for the truncated Möbius
contour. Graham 1978, page 85, display 8. The width uses the existing
formalized inverse-zeta estimate with the ninth power of the logarithm. -/
theorem graham_zeta_perron_strip :
    ∃ A C : ℝ, 0 < A ∧ A ≤ 1 / 4 ∧ 0 < C ∧
      ∀ T : ℝ, 4 ≤ T → ∀ σ t : ℝ, |σ - 1| ≤ A / Real.log T ^ 9 →
        |t| ≤ T → (σ + t * I : ℂ) ≠ 1 →
        riemannZeta (σ + t * I) ≠ 0 ∧ ‖(riemannZeta (σ + t * I))⁻¹‖ ≤ C * Real.log T ^ 7 := by
  obtain ⟨δ, C₀, hδ, hC₀, hlow⟩ := graham_bounded_height_zeta_inverse 3
  obtain ⟨A₁, hA₁, C₁, hC₁, hinv⟩ := ZetaInvBnd
  obtain ⟨A₂, hA₂, hzero⟩ := ZetaZeroFree9
  let A := min δ (min (A₁ / 2) (A₂ / 2))
  have hA : 0 < A := lt_min hδ (lt_min (half_pos hA₁.1) (half_pos hA₂.1))
  have hAδ : A ≤ δ := min_le_left _ _
  have hAA₁ : A ≤ A₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hAA₂ : A ≤ A₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hA₄ : A ≤ 1 / 4 := by linarith [hA₁.2]
  refine ⟨A, max (4 * C₀) C₁, hA, hA₄, hC₁.trans_le (le_max_right _ _), ?_⟩
  intro T hT σ t hσ ht hne
  have hL : 1 ≤ Real.log T := (logt_gt_one (by linarith)).le
  have hL₀ : 0 < Real.log T := by linarith
  have hsmall : A / Real.log T ^ 9 ≤ A :=
    div_le_self hA.le (one_le_pow₀ hL)
  by_cases hlt : |t| ≤ 3
  · have hσδ := hσ.trans (hsmall.trans hAδ)
    obtain ⟨hζ₁, hζinv⟩ := hlow σ t hσδ hlt
    refine ⟨?_, ?_⟩
    · rw [riemannZeta_eq_inv_sub_mul hne]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hne)) hζ₁
    · have hdist : ‖(σ + t * I : ℂ) - 1‖ ≤ 4 := by
        have hσ₄ : |σ - 1| ≤ 1 / 4 := (hσ.trans hsmall).trans hA₄
        rw [show (σ + t * I : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) + t * I by push_cast; ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_real, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
        linarith
      rw [inv_riemannZeta_eq_sub_mul_of_ne_one hne, norm_mul]
      calc
        _ ≤ 4 * C₀ := mul_le_mul hdist hζinv (norm_nonneg _) (by norm_num)
        _ ≤ _ := by
          exact (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  · have ht₃ : 3 < |t| := lt_of_not_ge hlt
    have hlog : Real.log |t| ≤ Real.log T := Real.log_le_log (by linarith) ht
    have hlog₀ : 0 < Real.log |t| := by linarith [logt_gt_one ht₃.le]
    have hδ₁ : A / Real.log T ^ 9 < A₁ / Real.log |t| ^ 9 := by
      refine (div_le_div_of_nonneg_left hA.le (by positivity) (pow_le_pow_left₀ hlog₀.le hlog _)).trans_lt ?_
      exact div_lt_div_of_pos_right (hAA₁.trans_lt (half_lt_self hA₁.1)) (by positivity)
    have hδ₂ : A / Real.log T ^ 9 ≤ A₂ / Real.log |t| ^ 9 := by
      refine (div_le_div_of_nonneg_left hA.le (by positivity) (pow_le_pow_left₀ hlog₀.le hlog _)).trans ?_
      exact div_le_div_of_nonneg_right (hAA₂.trans (half_le_self hA₂.1.le)) (by positivity)
    obtain ⟨hσ₁, hσ₂⟩ := abs_le.mp hσ
    refine ⟨?_, ?_⟩
    · by_cases hh : 1 ≤ σ
      · exact riemannZeta_ne_zero_of_one_le_re (by simpa using hh)
      · apply hzero σ t ht₃
        rw [Real.rpow_ofNat]
        exact ⟨by linarith, lt_of_not_ge hh⟩
    · rw [norm_inv, ← one_div]
      have hi := hinv σ t ht₃
      simp only [Real.rpow_ofNat] at hi
      exact (hi ⟨by linarith, by linarith⟩).trans
        (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hlog₀.le hlog _) (by positivity) (by positivity))

/-- The reciprocal square controls the upper tail of a vertical
Perron integral for Graham 1978, page 85, display 8. -/
theorem graham_perron_vertical_tail {f : ℝ → ℂ} {T C : ℝ} (hT : 0 < T)
    (h : ∀ t > T, ‖f t‖ ≤ C / t ^ 2) : ‖∫ t in Ici T, f t‖ ≤ C / T := by
  rw [integral_Ici_eq_integral_Ioi]
  have hpow (t : ℝ) (ht : T < t) : t ^ (-2 : ℝ) = (t ^ (2 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (hT.trans ht).le, Real.rpow_ofNat]
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (-2 : ℝ)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT).const_mul _
  calc
    _ ≤ ∫ t in Ioi T, C * t ^ (-2 : ℝ) := by
      apply MeasureTheory.norm_integral_le_of_norm_le hint
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa only [hpow t ht, ← div_eq_mul_inv] using h t ht
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
      norm_num
      rw [Real.rpow_neg_one, div_eq_mul_inv]

/-- The integral of the reciprocal quadratic is the bound for the
left edge of the contour for Graham 1978, page 85, display 8. -/
theorem graham_perron_vertical_truncated {f : ℝ → ℂ} {T δ A : ℝ} (hT : 0 ≤ T)
    (hδ : 0 < δ) (hA : 0 ≤ A) (h : ∀ t ∈ Icc (-T) T, ‖f t‖ ≤ A / (δ ^ 2 + t ^ 2)) :
    ‖∫ t in -T..T, f t‖ ≤ A * Real.pi / δ := by
  let g (t : ℝ) := A / (δ ^ 2 + t ^ 2)
  have hscale (t : ℝ) : g t = (A / δ ^ 2) * (1 + (δ⁻¹ * t) ^ 2)⁻¹ := by
    dsimp [g]
    have hden : δ ^ 2 + t ^ 2 = δ ^ 2 * (1 + (δ⁻¹ * t) ^ 2) := by field_simp [hδ.ne']
    rw [hden]
    simp only [div_eq_mul_inv, mul_inv, mul_assoc]
  have hi : Integrable g :=
    ((integrable_inv_one_add_mul_sq (inv_ne_zero hδ.ne')).const_mul (A / δ ^ 2)).congr
      (Eventually.of_forall fun t => (hscale t).symm)
  have hset : -T ≤ T := by linarith
  calc
    _ ≤ ∫ t in Ioc (-T) T, g t := by
      rw [intervalIntegral.integral_of_le hset]
      exact MeasureTheory.norm_integral_le_of_norm_le hi.integrableOn
        ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => h t (Ioc_subset_Icc_self ht)))
    _ ≤ ∫ t : ℝ, g t := setIntegral_le_integral hi (Eventually.of_forall fun t => by dsimp [g]; positivity)
    _ = _ := by
      simp_rw [hscale, integral_const_mul]
      rw [integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hδ), div_inv_eq_mul]
      field_simp [hδ.ne']

/-- Bound the error in shifting the Perron integral to a negative
vertical line by its three new edges and the two removed tails.
This is the contour estimate for Graham 1978, page 85, display 8. -/
theorem graham_perron_rectangle_bound (f : ℂ → ℂ) {δ c T A B C : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hT : 0 < T) (hA : 0 ≤ A)
    (hi : Integrable (fun t : ℝ => f (c + t * I)))
    (hrect : RectangleIntegral' f (-↑δ - I * ↑T) (↑c + I * ↑T) = 1)
    (hl : ∀ t ∈ Icc (-T) T, ‖f (-↑δ + t * I)‖ ≤ A / (δ ^ 2 + t ^ 2))
    (hh : ∀ σ ∈ Icc (-δ) c, ∀ t : ℝ, |t| = T → ‖f (σ + t * I)‖ ≤ B)
    (htail : ∀ t : ℝ, T < |t| → ‖f (c + t * I)‖ ≤ C / t ^ 2) :
    ‖(∫ t : ℝ, f (c + t * I)) - (2 * Real.pi : ℂ)‖ ≤
      A * Real.pi / δ + 2 * B * (c + δ) + 2 * C / T := by
  have hshift : RectangleIntegral f (-↑δ - I * ↑T) (↑c + I * ↑T) = 2 * Real.pi * I := by
    have hne : (2 * Real.pi * I : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    change (1 / (2 * Real.pi * I) : ℂ) * RectangleIntegral f (-↑δ - I * ↑T) (↑c + I * ↑T) = 1 at hrect
    calc
      _ = (2 * Real.pi * I : ℂ) * ((1 / (2 * Real.pi * I) : ℂ) *
          RectangleIntegral f (-↑δ - I * ↑T) (↑c + I * ↑T)) := by field_simp
      _ = _ := by rw [hrect, mul_one]
  let J₁ := ∫ t in Iic (-T), f (c + t * I)
  let J₂ := ∫ t in Ici T, f (c + t * I)
  let L := VIntegral f (-δ) (-T) T
  let P := HIntegral f (-δ) c T
  let N := HIntegral f (-δ) c (-T)
  have heq : I * ((∫ t : ℝ, f (c + t * I)) - (2 * Real.pi : ℂ)) =
      I * J₁ + I * J₂ + L + P - N := by
    have htail := verticalIntegral_split_three (-T) T hi
    simp only [RectangleIntegral, sub_re, mul_re, I_re, add_re, ofReal_re, I_im, zero_mul,
      mul_zero, sub_zero, zero_add, add_zero, neg_re, ofReal_im, sub_im, add_im, mul_im, one_mul, neg_im, neg_zero, zero_sub] at hshift
    unfold VerticalIntegral at htail
    simp only [smul_eq_mul] at htail
    dsimp only [J₁, J₂, L, P, N]
    rw [mul_sub, htail]
    linear_combination hshift
  have hJ₂ : ‖J₂‖ ≤ C / T :=
    graham_perron_vertical_tail hT (fun t ht => htail t (by rw [abs_of_pos (hT.trans ht)]; exact ht))
  have hJ₁ : ‖J₁‖ ≤ C / T := by
    dsimp only [J₁]
    have h := integral_comp_neg_Iic (-T) (fun t : ℝ => f (c + (-t) * I))
    simp only [ofReal_neg, neg_neg] at h
    rw [h, ← integral_Ici_eq_integral_Ioi]
    refine graham_perron_vertical_tail hT fun t ht => ?_
    simpa only [ofReal_neg, neg_sq] using htail (-t) (by rw [abs_neg, abs_of_pos (hT.trans ht)]; exact ht)
  have hL : ‖L‖ ≤ A * Real.pi / δ := by
    simp only [L, VIntegral, norm_smul, norm_I, one_mul]
    exact graham_perron_vertical_truncated hT.le hδ hA (by simpa only [ofReal_neg] using hl)
  have hcδ : -δ ≤ c := by linarith
  have hside (t : ℝ) (ht : |t| = T) : ‖HIntegral f (-δ) c t‖ ≤ B * (c + δ) := by
    unfold HIntegral
    rw [← sub_neg_eq_add, ← abs_of_nonneg (sub_nonneg.mpr hcδ)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro σ hσ
    rw [uIoc_of_le hcδ] at hσ
    exact hh σ ⟨hσ.1.le, hσ.2⟩ t ht
  have hP := hside T (abs_of_pos hT)
  have hN := hside (-T) (by simp [abs_of_pos hT])
  calc
    _ = ‖I * ((∫ t : ℝ, f (c + t * I)) - (2 * Real.pi : ℂ))‖ := by
      rw [norm_mul, norm_I, one_mul]
    _ = _ := by rw [heq]
    _ ≤ ‖I * J₁‖ + ‖I * J₂‖ + ‖L‖ + ‖P‖ + ‖N‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [norm_mul, norm_I, one_mul]
      calc
        _ ≤ C / T + C / T + A * Real.pi / δ + B * (c + δ) + B * (c + δ) :=
          add_le_add (add_le_add (add_le_add (add_le_add hJ₁ hJ₂) hL) hP) hN
        _ = _ := by ring

/-- Absolute convergence on the right edge gives a bound for the
Möbius Dirichlet series in Graham 1978, page 85, display 8. -/
theorem graham_inv_zeta_right_bound {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖(riemannZeta (1 + c + t * I))⁻¹‖ ≤ 1 + c⁻¹ := by
  let s : ℂ := 1 + c + t * I
  let a : ℝ := -1 - c
  have hs : s.re = 1 + c := by simp [s]
  have hs₁ : 1 < s.re := by rw [hs]; linarith
  have ha : a < -1 := by dsimp [a]; linarith
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ a) := Real.summable_nat_rpow.mpr ha
  have hnorm (n : ℕ) : ‖(μ n : ℂ) / (n : ℂ) ^ s‖ ≤ (n : ℝ) ^ a := by
    by_cases hn : n = 0
    · simp [hn]
      positivity
    · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      rw [norm_div, ← ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnR,
        show a = -s.re by rw [hs]; dsimp [a]; ring, Real.rpow_neg hnR.le, ← one_div]
      exact div_le_div_of_nonneg_right hμ (by positivity)
  have hsumBound : (∑' n : ℕ, (n : ℝ) ^ a) ≤ 1 + c⁻¹ := by
    rw [← hsum.sum_add_tsum_nat_add 2]
    have h₀ : (0 : ℝ) ^ a = 0 := Real.zero_rpow (by linarith [ha])
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      Nat.cast_one, h₀, zero_add, Real.one_rpow]
    apply add_le_add (le_refl (1 : ℝ))
    have hanti : AntitoneOn (fun x : ℝ => x ^ a) (Ici ((1 : ℕ) : ℝ)) := by
      intro x hx y _ hxy
      have hx' : (1 : ℝ) ≤ x := by simpa only [Nat.cast_one] using (Set.mem_Ici.mp hx)
      exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx') hxy (by linarith)
    have hint := AntitoneOn.tsum_comp_add_le_integral 1 hanti
      (integrableOn_Ioi_rpow_of_lt ha (by norm_num : (0 : ℝ) < (1 : ℕ)))
      (fun x hx => Real.rpow_nonneg (by
        have hx' : (1 : ℝ) < x := by simpa only [Nat.cast_one] using (Set.mem_Ioi.mp hx)
        linarith) _)
    rw [integral_Ioi_rpow_of_lt ha (by norm_num : (0 : ℝ) < (1 : ℕ))] at hint
    simp only [Nat.cast_one, Real.one_rpow] at hint
    have hval : (-1 : ℝ) / (a + 1) = c⁻¹ := by
      rw [show a + 1 = -c by dsimp [a]; ring, div_neg, neg_div, neg_neg, one_div]
    rw [hval] at hint
    exact hint
  change ‖(riemannZeta s)⁻¹‖ ≤ _
  rw [graham_inv_zeta_moebius_series hs₁]
  have habs : Summable (fun n : ℕ => ‖(μ n : ℂ) / (n : ℂ) ^ s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hsum
  exact (norm_tsum_le_tsum_norm habs).trans ((habs.tsum_le_tsum hnorm hsum).trans hsumBound)

/-- Truncate and shift the logarithmic Möbius contour. The three
terms bound the shifted vertical edge, the two horizontal edges and
the two omitted tails. Graham 1978, page 85, display 8. -/
theorem graham_moebius_perron_shift_bound :
    ∃ A C : ℝ, 0 < A ∧ A ≤ 1 / 4 ∧ 0 < C ∧
      ∀ (T X : ℝ), 4 ≤ T → 1 ≤ X →
        let δ := A / Real.log T ^ 9
        ‖mellinInv δ (fun s : ℂ => (riemannZeta (1 + s))⁻¹ * s⁻¹ ^ 2) X⁻¹ - 1‖ ≤
          (X ^ (-δ) * C * Real.log T ^ 7) * Real.pi / δ +
          4 * (X ^ δ * C * Real.log T ^ 7 / T ^ 2) * δ +
          2 * (X ^ δ * (1 + δ⁻¹)) / T := by
  obtain ⟨A, C, hA, hA₄, hC, hstrip⟩ := graham_zeta_perron_strip
  refine ⟨A, C, hA, hA₄, hC, ?_⟩
  intro T X hT hX δ
  have hT₀ : 0 < T := by linarith
  have hX₀ : 0 < X := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let F (s : ℂ) := (X : ℂ) ^ s * (riemannZeta (1 + s))⁻¹ * s⁻¹ ^ 2
  have hnorm (σ t : ℝ) :
      ‖F (σ + t * I)‖ = X ^ σ * ‖(riemannZeta (1 + σ + t * I))⁻¹‖ / (σ ^ 2 + t ^ 2) := by
    simp only [F, norm_mul, norm_pow, norm_inv, inv_pow, Complex.sq_norm]
    simp only [Complex.norm_cpow_eq_rpow_re_of_pos hX₀, Complex.normSq_apply, add_re, add_im,
      ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, zero_add,
      add_zero, ← add_assoc, div_eq_mul_inv, pow_two]
  have hR (t : ℝ) :
      ‖F (δ + t * I)‖ ≤ (X ^ δ * (1 + δ⁻¹)) / (δ ^ 2 + t ^ 2) := by
    rw [hnorm]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (graham_inv_zeta_right_bound hδ t) (by positivity)) (by positivity)
  have hRmeas : AEStronglyMeasurable (fun t : ℝ => F (δ + t * I)) volume := by
    have hRne (t : ℝ) : (1 + δ + t * I : ℂ) ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      simp at h'
      linarith
    have hRn (t : ℝ) : (δ + t * I : ℂ) ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp [hδ.ne'] at h'
    have hct : Continuous (fun t : ℝ => (δ : ℂ) + t * I) := by fun_prop
    have hZ : Continuous (fun t : ℝ => (riemannZeta (1 + δ + t * I))⁻¹) := by
      apply Continuous.inv₀ _ (fun t => riemannZeta_ne_zero_of_one_lt_re (by simpa using hδ))
      exact continuous_iff_continuousAt.mpr fun t =>
        (differentiableAt_riemannZeta (hRne t)).continuousAt.comp (f := fun u : ℝ => 1 + δ + u * I)
          (by fun_prop)
    exact (((continuous_const_cpow' (ofReal_ne_zero.mpr hX₀.ne')).comp hct).mul
      (show Continuous (fun t : ℝ => (riemannZeta (1 + (δ + t * I)))⁻¹) by
        simpa only [← add_assoc] using hZ) |>.mul ((hct.inv₀ hRn).pow 2)).aestronglyMeasurable
  have hi : Integrable (fun t : ℝ => F (δ + t * I)) := by
    let B := X ^ δ * (1 + δ⁻¹)
    have hint : Integrable (fun t : ℝ => (B / δ ^ 2) * (1 + (δ⁻¹ * t) ^ 2)⁻¹) :=
      (integrable_inv_one_add_mul_sq (inv_ne_zero hδ.ne')).const_mul _
    apply hint.mono' hRmeas
    filter_upwards with t
    refine (hR t).trans_eq ?_
    change B / _ = _
    have hden : δ ^ 2 + t ^ 2 = δ ^ 2 * (1 + (δ⁻¹ * t) ^ 2) := by field_simp [hδ.ne']
    simp only [hden, div_eq_mul_inv, mul_inv, mul_assoc]
  let z : ℂ := -↑δ - I * ↑T
  let w : ℂ := ↑δ + I * ↑T
  have hzre : z.re = -δ := by simp [z]
  have hzim : z.im = -T := by simp [z]
  have hwre : w.re = δ := by simp [w]
  have hwim : w.im = T := by simp [w]
  have hRe : z.re ≤ w.re := by rw [hzre, hwre]; linarith
  have hIm : z.im ≤ w.im := by rw [hzim, hwim]; linarith
  have hrect : Rectangle z w ∈ 𝓝 (0 : ℂ) := by
    rw [rectangle_mem_nhds_iff, hzre, hwre, hzim, hwim,
      uIoo_of_le (by linarith : -δ ≤ δ), uIoo_of_le (by linarith : -T ≤ T)]
    exact ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, ⟨neg_lt_zero.mpr hT₀, hT₀⟩⟩
  have hζ (σ t : ℝ) (hσ : |σ| ≤ δ) (ht : |t| ≤ T) (hne : (σ + t * I : ℂ) ≠ 0) :
      riemannZeta (1 + σ + t * I) ≠ 0 ∧ ‖(riemannZeta (1 + σ + t * I))⁻¹‖ ≤ C * Real.log T ^ 7 := by
    have hs₁ : |1 + σ - 1| ≤ A / Real.log T ^ 9 := by
      simpa only [add_sub_cancel_left] using hσ
    have hs₂ : (((1 + σ : ℝ) : ℂ) + t * I) ≠ 1 := by
      intro he
      apply hne
      push_cast at he
      linear_combination he
    simpa only [ofReal_add, ofReal_one] using hstrip T hT (1 + σ) t hs₁ ht hs₂
  have hproof : RectangleIntegral' F z w = 1 := by
    refine graham_moebius_perron_rectangle hX₀ hRe hIm hrect fun s hs hs₀ => ?_
    obtain ⟨hσ₁, hσ₂, ht₁, ht₂⟩ := (mem_Rect hRe hIm s).mp hs
    rw [hzre] at hσ₁
    rw [hwre] at hσ₂
    rw [hzim] at ht₁
    rw [hwim] at ht₂
    have hh := (hζ s.re s.im (abs_le.mpr ⟨hσ₁, hσ₂⟩) (abs_le.mpr ⟨ht₁, ht₂⟩)
      (by rwa [Complex.re_add_im])).1
    rwa [add_assoc, Complex.re_add_im] at hh
  have hleft (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖F (-↑δ + t * I)‖ ≤ (X ^ (-δ) * C * Real.log T ^ 7) / (δ ^ 2 + t ^ 2) := by
    rw [← ofReal_neg, hnorm, neg_sq, mul_assoc]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hζ (-δ) t (by simp [abs_of_pos hδ]) (abs_le.mpr ht) ?_).2 (by positivity)) (by positivity)
    intro h
    have he := congrArg Complex.re h
    simp [hδ.ne'] at he
  have hhor (σ : ℝ) (hσ : σ ∈ Icc (-δ) δ) (t : ℝ) (ht : |t| = T) :
      ‖F (σ + t * I)‖ ≤ X ^ δ * C * Real.log T ^ 7 / T ^ 2 := by
    rw [hnorm]
    have ht₂ : t ^ 2 = T ^ 2 := by rw [← sq_abs, ht]
    rw [ht₂, mul_assoc]
    have hne : (σ + t * I : ℂ) ≠ 0 := by
      intro h
      have he := congrArg Complex.im h
      simp at he
      simp [he] at ht
      linarith
    exact div_le_div₀ (by positivity)
      (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hX hσ.2)
        (hζ σ t (abs_le.mpr hσ) ht.le hne).2 (norm_nonneg _) (by positivity))
      (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
  have htail (t : ℝ) (ht : T < |t|) :
      ‖F (δ + t * I)‖ ≤ X ^ δ * (1 + δ⁻¹) / t ^ 2 := by
    have ht₀ : t ≠ 0 := abs_pos.mp (hT₀.trans ht)
    exact (hR t).trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_ne_zero ht₀)
      (le_add_of_nonneg_left (sq_nonneg _)))
  have herr := graham_perron_rectangle_bound F hδ hδ hT₀
    (show 0 ≤ X ^ (-δ) * C * Real.log T ^ 7 by positivity) hi hproof hleft hhor htail
  have hk : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hk₁ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hXinv (s : ℂ) : ((X⁻¹ : ℝ) : ℂ) ^ (-s) = (X : ℂ) ^ s := by
    rw [ofReal_inv, inv_cpow_ofReal_nonneg hX₀.le, cpow_neg, inv_inv]
  rw [mellinInv]
  simp_rw [hXinv, smul_eq_mul, ← mul_assoc]
  change ‖(1 / (2 * Real.pi)) • (∫ t : ℝ, F (δ + t * I)) - 1‖ ≤ _
  rw [← show (1 / (2 * Real.pi : ℝ)) • (2 * Real.pi : ℂ) = 1 by
    rw [Complex.real_smul]
    exact_mod_cast one_div_mul_cancel hk, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfactor : 1 / (2 * Real.pi : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk₁
  exact (mul_le_of_le_one_left (norm_nonneg _) hfactor).trans (herr.trans_eq (by ring))

/-- On the positive line, the Perron integral equals the finite
logarithmic Möbius sum up to the real cutoff. Graham 1978, page 85,
display 8. -/
theorem graham_moebius_perron_finite {c X : ℝ} (hc : 0 < c) (hX : 0 < X) :
    mellinInv c (fun s : ℂ => (riemannZeta (1 + s))⁻¹ * s⁻¹ ^ 2) X⁻¹ =
      Complex.ofReal (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (μ n : ℝ) / n * Real.log (X / n)) := by
  rw [graham_moebius_perron hc (inv_pos.mpr hX)]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊X⌋₊)]
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn₀, hnX⟩ := Finset.mem_Icc.mp hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn₀)
    have hnle : (n : ℝ) ≤ X := (Nat.cast_le.mpr hnX).trans (Nat.floor_le hX.le)
    have hlog : 0 ≤ -Real.log ((n : ℝ) * X⁻¹) := by
      rw [← div_eq_mul_inv]
      exact neg_nonneg.mpr (Real.log_nonpos (by positivity) ((div_le_one hX).mpr hnle))
    have hprod : ((n : ℝ) * X⁻¹)⁻¹ = X / n := by rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    rw [max_eq_right hlog, ← Real.log_inv, hprod]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
  · intro n hn
    by_cases hn₀ : n = 0
    · simp [hn₀]
    · have hn₁ : 1 ≤ n := Nat.pos_of_ne_zero hn₀
      have hnX : ⌊X⌋₊ < n := by
        by_contra! h
        exact hn (Finset.mem_Icc.mpr ⟨hn₁, h⟩)
      have hnR : X < (n : ℝ) := (Nat.floor_lt hX.le).mp hnX
      have hlog : -Real.log ((n : ℝ) * X⁻¹) ≤ 0 := by
        rw [← div_eq_mul_inv]
        exact neg_nonpos.mpr (Real.log_nonneg ((one_le_div hX).mpr hnR.le))
      simp [max_eq_left hlog]

/-- The logarithmically weighted Möbius sum approaches one with
exponential decay in the tenth root of the logarithm of the cutoff.
Graham 1978, page 85, display 8. -/
theorem graham_moebius_log_exp_power_bound :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ u : ℝ, 2 ≤ u →
      let X := Real.exp (u ^ 10)
      |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (μ n : ℝ) / n * Real.log (X / n)) - 1| ≤
        C * u ^ 16 * Real.exp (-a * u) := by
  obtain ⟨a, B, ha, ha₄, hB, hshift⟩ := graham_moebius_perron_shift_bound
  refine ⟨a, B * Real.pi / a + 4 * B + 2 * (1 + a⁻¹), ha, by positivity, ?_⟩
  intro u hu X
  let T := Real.exp u
  let δ := a / u ^ 9
  have hu₀ : 0 < u := by linarith
  have hu₁ : 1 ≤ u := by linarith
  have hX₀ : 0 < X := Real.exp_pos _
  have hX₁ : 1 ≤ X := Real.one_le_exp (by positivity)
  have hT : 4 ≤ T := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mp
    have h : Real.log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h.trans hu
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := (div_le_self ha.le (one_le_pow₀ hu₁)).trans (by linarith)
  have hXδ : X ^ δ = Real.exp (a * u) := by
    rw [Real.rpow_def_of_pos hX₀]
    dsimp only [X, δ]
    rw [Real.log_exp]
    congr 1
    field_simp [hu₀.ne']
  have hXneg : X ^ (-δ) = Real.exp (-a * u) := by
    rw [Real.rpow_neg hX₀.le, hXδ, ← Real.exp_neg]
    ring_nf
  have h := hshift T X hT hX₁
  dsimp only at h
  change ‖mellinInv (a / Real.log T ^ 9)
    (fun s : ℂ => (riemannZeta (1 + s))⁻¹ * s⁻¹ ^ 2) X⁻¹ - 1‖ ≤ _ at h
  simp_rw [show Real.log T = u by exact Real.log_exp u] at h
  change ‖mellinInv δ (fun s : ℂ => (riemannZeta (1 + s))⁻¹ * s⁻¹ ^ 2) X⁻¹ - 1‖ ≤
    (X ^ (-δ) * B * u ^ 7) * Real.pi / δ +
      4 * (X ^ δ * B * u ^ 7 / T ^ 2) * δ +
      2 * (X ^ δ * (1 + δ⁻¹)) / T at h
  rw [graham_moebius_perron_finite hδ hX₀, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, hXδ, hXneg] at h
  have hleft : (Real.exp (-a * u) * B * u ^ 7) * Real.pi / δ =
      (B * Real.pi / a) * u ^ 16 * Real.exp (-a * u) := by
    dsimp [δ]
    field_simp [ha.ne', hu₀.ne']
  have hhoriz : 4 * (Real.exp (a * u) * B * u ^ 7 / T ^ 2) * δ ≤
      (4 * B) * u ^ 16 * Real.exp (-a * u) := by
    have hratio : Real.exp (a * u) / T ^ 2 ≤ Real.exp (-a * u) := by
      dsimp only [T]
      rw [← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
      norm_num only [Nat.cast_ofNat]
      nlinarith only [mul_nonneg hu₀.le (show 0 ≤ 2 - 2 * a by linarith)]
    calc
      _ = (4 * B) * (u ^ 7 * δ) * (Real.exp (a * u) / T ^ 2) := by ring
      _ ≤ _ := by
        gcongr
        exact (mul_le_of_le_one_right (by positivity) hδ₁).trans (pow_le_pow_right₀ hu₁ (by decide))
  have hright : 2 * (Real.exp (a * u) * (1 + δ⁻¹)) / T ≤
      (2 * (1 + a⁻¹)) * u ^ 16 * Real.exp (-a * u) := by
    have hratio : Real.exp (a * u) / T ≤ Real.exp (-a * u) := by
      dsimp only [T]
      rw [← Real.exp_sub, Real.exp_le_exp]
      nlinarith only [mul_nonneg hu₀.le (show 0 ≤ 1 - 2 * a by linarith)]
    have hs : 1 + δ⁻¹ ≤ (1 + a⁻¹) * u ^ 16 := by
      dsimp [δ]
      rw [inv_div, div_eq_mul_inv, add_mul, one_mul]
      have h₁ : 1 ≤ u ^ 16 := one_le_pow₀ hu₁
      have h₂ : u ^ 9 ≤ u ^ 16 := pow_le_pow_right₀ hu₁ (by decide)
      linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (inv_pos.mpr ha).le, mul_comm (u^16) a⁻¹]
    calc
      _ = 2 * (1 + δ⁻¹) * (Real.exp (a * u) / T) := by ring
      _ ≤ _ := by
        rw [mul_assoc, mul_assoc 2]
        have hratio₀ : 0 ≤ Real.exp (a * u) / T := by dsimp [T]; positivity
        have hscale₀ : 0 ≤ (1 + a⁻¹) * u ^ 16 := by positivity
        have hsprod := mul_le_mul hs hratio hratio₀ hscale₀
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsprod (by norm_num : (0 : ℝ) ≤ 2)
  rw [hleft] at h
  refine h.trans ((add_le_add (add_le_add le_rfl hhoriz) hright).trans_eq ?_)
  ring

/-- The smoothed form of Graham 1978, page 85, displays 7 and 8. The logarithmically weighted
reciprocal Möbius sum differs from one by less than any fixed
inverse power of the logarithm at sufficiently large cutoffs. -/
theorem graham_moebius_log_power_error (k : ℕ) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      |(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (μ n : ℝ) / n * Real.log (X / n)) - 1| ≤
        C / Real.log X ^ k := by
  obtain ⟨a, C, ha, hC, hbase⟩ := graham_moebius_log_exp_power_bound
  have hvanish : Tendsto (fun u : ℝ => u ^ (16 + 10 * k) * Real.exp (-a * u)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((16 + 10 * k : ℕ) : ℝ) a ha)
  obtain ⟨u₀, hdecay⟩ := eventually_atTop.mp
    (hvanish.eventually (isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  let v := max 2 u₀
  let X₀ := Real.exp (v ^ 10)
  have hv₂ : (2 : ℝ) ≤ v := le_max_left _ _
  have hv₀ : 0 < v := by linarith
  have hvpow : (2 : ℝ) ≤ v ^ 10 :=
    hv₂.trans (le_self_pow₀ (by linarith) (by decide : 10 ≠ 0))
  have hX₀ : (2 : ℝ) ≤ X₀ := by
    calc
      _ ≤ v ^ 10 := hvpow
      _ ≤ _ := (Real.add_one_le_exp _).trans' (by linarith)
  refine ⟨C, X₀, hC, hX₀, ?_⟩
  intro X hX
  have hX₂ := hX₀.trans hX
  have hXP : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  let u := Real.log X ^ (1 / 10 : ℝ)
  have hu : 0 < u := by dsimp [u]; positivity
  have hu₁ : u ^ 10 = Real.log X := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog.le]
    norm_num
  have hXeq : Real.exp (u ^ 10) = X := by rw [hu₁, Real.exp_log hXP]
  have hvu : v ≤ u := by
    have hlogX : v ^ 10 ≤ Real.log X := (Real.le_log_iff_exp_le hXP).mpr hX
    by_contra! hvu
    exact (not_lt_of_ge hlogX) (by rw [← hu₁]; exact pow_lt_pow_left₀ hvu hu.le (by decide))
  have h := hbase u (hv₂.trans hvu)
  dsimp only at h
  rw [hXeq] at h
  refine h.trans ((le_div_iff₀ (pow_pos hlog _)).2 ?_)
  rw [← hu₁, ← pow_mul]
  calc
    _ = C * (u ^ (16 + 10 * k) * Real.exp (-a * u)) := by rw [pow_add]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hdecay u ((le_max_right 2 u₀).trans hvu)).le hC.le).trans_eq
      (mul_one _)

open Finset in
/-- The logarithmic coprime sum is a finite average of the unrestricted
sum at scaled cutoffs. Graham 1978, page 86, proof of Lemma 2. -/
theorem coprime_moebius_log_sum_eq {q : ℕ} (hq : q ≠ 0) (X : ℝ) :
    (∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n => n.Coprime q), (μ n : ℝ) / n * Real.log (X / n)) =
      ∑ d ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun d => d ∈ Nat.factoredNumbers q.primeFactors),
        (d : ℝ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 ⌊X / (d : ℝ)⌋₊, (μ n : ℝ) / n * Real.log ((X / d) / n) := by
  have h := sum_coprime_moebius_eq_factored_convolution hq ⌊X⌋₊
    (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (X / n))
  simp_rw [← mul_assoc, ← div_eq_mul_inv] at h
  rw [h]
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.floor_div_natCast, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  push_cast
  simp only [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc]

end LeanLab.LPZ2007.SplitDensity837
