import LeanLab.HelfgottMajor.Decomp503a
import LeanLab.HelfgottMajor.SPLIT_tail_window_book_mellin_neg

/-!
Split of `saddle_pair_expansion` of `HelfgottMajor/Decomp503a.lean`.

The target bounds the sum of the two reflected Gaussian Mellin norms, at a nonzero
shift and at height at least `max 100 (4 * π ^ 2 * |δ|)`, by

`4.217 * exp (-E * |im|) + saddleRemainder δ im`,

where `E` is the saddle rate `BookE.E (|im| / (π * δ) ^ 2)` of display 3.68.  The
saddle expansion of Theorem 3.1 produces one term for `s` and one for `1 - s`, and the
constant `4.217` is the sum of the two coefficients: the k equal to zero coefficient
of display 3.69 is symmetric in the two reflections, and its two copies add to the
paper's `4.217`.  The cut below is exactly that split.  Each leaf bounds one of the
two Mellin norms by its own half of the constant and its own half of the remainder;
nothing in a leaf mentions the other reflection or the sum, so no leaf restates the
target, and the assembly is arithmetic only.

Degenerate values, checked before the cut was kept.  The shift hypothesis `δ ≠ 0` is
what makes `(π * δ) ^ 2` and `2 * π * |δ|` nonzero, so neither the saddle rate nor the
remainder divides by zero; at `δ = 0` the target would be a different (zero shift)
statement and is excluded by `hδ`, not by the cut.  The strip hypothesis allows
`s.re = 0` and `s.re = 1`; at `s.re = 0` the raw Mellin integral is not convergent and
`gaussianMellin δ s` is `0` in the integral convention, so the leaf holds there for
free, and at `s.re = 1` the reflected point has real part `0`, so the two leaves cover
the two boundaries.  The height hypothesis excludes small heights, so no leaf claims
anything at `s.im = 0`; it is satisfiable, for instance at `δ = 1` and `s = 1 / 2 + 100 i`,
where `max 100 (4 * π ^ 2) = 100 ≤ 100 = |s.im|`.  A negative `δ` and a negative
imaginary part change neither `(π * δ) ^ 2` nor `|s.im|`, so the leaves are invariant
under the reflection `δ ↦ -δ` and `s ↦ conj s` and the negative cases add nothing.
There is no empty set and no finite small case in either leaf: both are pointwise
statements about one complex number, and the whole difficulty sits in the saddle
expansion itself, which is what the leaves hand to the next worker.
-/

namespace LeanLab.HelfgottMajor.Decomp503a
open Real SplitGaussian123
open MeasureTheory Set Filter

/-- The printed display 3.2 estimate cannot prove the sealed half-bound by a
termwise comparison.  At the admissible opposite-sign parameters `δ = 1`,
`σ = 1` and `τ = -100`, its right side is strictly larger than the leaf's. -/
private theorem display_3_2_estimate_exceeds_leaf_rhs_witness_k7q2 :
    2.1085 * exp (-BookE.E ((100 : ℝ) / (π * (1 : ℝ)) ^ 2) * 100) +
        saddleRemainder 1 (-100) / 2 <
      4 * exp (-BookE.E ((100 : ℝ) / (π * (1 : ℝ)) ^ 2) * 100) +
        Decomp511a.firstCoefficient 1 100 * exp (-0.4798 * (100 : ℝ)) +
        Decomp511a.lastCoefficient 1 100 1 *
          exp (-min ((1 / 8 : ℝ) * ((-100 : ℝ) / (π * (1 : ℝ))) ^ 2)
            ((25 / 32 : ℝ) * 100)) := by
  have hπ : (2 : ℝ) < 3.3 * sqrt (100 : ℝ) / (2 * π * |(1 : ℝ)|) := by
    rw [abs_one, show sqrt (100 : ℝ) = 10 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [pi_lt_four]
  have hM : Decomp511a.mainCoefficient 1 100 1 = 4 := by
    unfold Decomp511a.mainCoefficient
    rw [min_eq_left hπ.le]
    norm_num
  have hF : 5.125 ≤ Decomp511a.firstCoefficient 1 100 := by
    unfold Decomp511a.firstCoefficient
    have hs : sqrt (100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [show (100 : ℝ) ^ ((1 : ℝ) / 2) = sqrt 100 by
      rw [sqrt_eq_rpow]]
    rw [hs]
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hL : 0 ≤ Decomp511a.lastCoefficient 1 100 1 := by
    unfold Decomp511a.lastCoefficient
    positivity
  have hX : 0 < exp (-BookE.E ((100 : ℝ) / (π * (1 : ℝ)) ^ 2) * 100) :=
    exp_pos _
  have hY : 0 < exp (-0.4798 * (100 : ℝ)) := exp_pos _
  have hZ : 0 < exp (-min ((1 / 8 : ℝ) * ((-100 : ℝ) / (π * (1 : ℝ))) ^ 2)
      ((25 / 32 : ℝ) * 100)) := exp_pos _
  have hR : saddleRemainder 1 (-100) =
      1.025 * sqrt (100 : ℝ) * exp (-0.4798 * (100 : ℝ)) +
        (min ((100 : ℝ) / (2 * π * |(1 : ℝ)|)) (5 / 4 * sqrt (100 : ℝ)))⁻¹ *
          exp (-min ((1 / 8 : ℝ) * ((-100 : ℝ) / (π * (1 : ℝ))) ^ 2)
            ((25 / 32 : ℝ) * 100)) := by
    unfold saddleRemainder
    norm_num
  have hLval : Decomp511a.lastCoefficient 1 100 1 =
      (min ((100 : ℝ) / (2 * π * |(1 : ℝ)|)) (5 / 4 * sqrt (100 : ℝ)))⁻¹ := by
    unfold Decomp511a.lastCoefficient
    rw [← rpow_neg_one]
    norm_num
  rw [hLval] at hL
  rw [hR, hLval]
  have h10 : sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [h10]
  have hFY : (5.125 : ℝ) * exp (-0.4798 * (100 : ℝ)) ≤
      Decomp511a.firstCoefficient 1 100 * exp (-0.4798 * (100 : ℝ)) :=
    mul_le_mul_of_nonneg_right hF (exp_nonneg _)
  have hLZ : 0 ≤
      (min ((100 : ℝ) / (2 * π * |(1 : ℝ)|)) (5 / 4 * sqrt (100 : ℝ)))⁻¹ *
        exp (-min ((1 / 8 : ℝ) * ((-100 : ℝ) / (π * (1 : ℝ))) ^ 2)
          ((25 / 32 : ℝ) * 100)) := mul_nonneg hL (exp_nonneg _)
  norm_num at hX hF hFY hLZ ⊢
  nlinarith only [hFY, hLZ, hX]



/-- Gaussian first moment at general positive parameter. -/
private theorem gaussian_moment2_c_k7q2 {c : ℝ} (hc : 0 < c) :
    (∫ w : ℝ in Ioi 0, w ^ 2 * exp (-c * w ^ 2)) = √(π / c) / (4 * c) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := c)
    (by norm_num) (by norm_num) hc
  have hΓ : Gamma ((3 : ℝ) / 2) = √π / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    ring
  rw [show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num,
    show -((2 : ℝ) + 1) / 2 = -(3 / 2 : ℝ) by norm_num, hΓ] at h
  have h' : (∫ w : ℝ in Ioi 0, w ^ 2 * exp (-c * w ^ 2)) =
      c ^ (-(3 / 2 : ℝ)) * (1 / 2) * (√π / 2) := by
    simpa only [Real.rpow_two] using h
  rw [h', Real.sqrt_div pi_pos.le]
  have hc12 : c ^ ((1 : ℝ) / 2) = √c := (Real.sqrt_eq_rpow c).symm
  have hs : √c * √c = c := Real.mul_self_sqrt hc.le
  have hcne : c ≠ 0 := hc.ne'
  have hsc : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hpow : c ^ ((3 : ℝ) / 2) = √c * c := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hc,
      Real.rpow_one, hc12]
  have hinv : c ^ (-(3 / 2 : ℝ)) = (c ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show -(3 / 2 : ℝ) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hc.le]
  rw [hinv, hpow]
  field_simp
  ring




/-- Weighted Gaussian integral bound with a general quadratic exponent parameter. -/
private theorem weighted_gaussian_integral_of_budgets_c_k7q2
    {x y t σ c B C K : ℝ} (hx : 0 < x)
    (hy : 0 < y) (ht : 0 < t) (htq : t ≤ x ^ 2 + y ^ 2)
    (hB : 0 ≤ B) (hc : 0 < c)
    (hCap : ∀ v : ℝ, (√(x ^ 2 + y ^ 2) / √(x ^ 2 + v ^ 2)) ^ σ ≤ K)
    (hPair : ∀ w : ℝ, 0 ≤ w → w ≤ y / 2 →
      (√(x ^ 2 + y ^ 2) / √(x ^ 2 + (y + w) ^ 2)) ^ σ +
        (√(x ^ 2 + y ^ 2) / √(x ^ 2 + (y - w) ^ 2)) ^ σ ≤
        2 * (1 + B * w ^ 2 / (x ^ 2 + y ^ 2)))
    (hTail : 2 * K * (∫ w : ℝ in Ioi (y / 2), exp (-c * w ^ 2)) ≤
      √(2 * π) * (C / t)) :
    (∫ v : ℝ, exp (-c * (v - y) ^ 2) / (√(x ^ 2 + v ^ 2)) ^ σ) ≤
      (√(π / c) * (1 + B / (2 * c * (x ^ 2 + y ^ 2))) + √(2 * π) * (C / t)) /
        (√(x ^ 2 + y ^ 2)) ^ σ := by
  let q := x ^ 2 + y ^ 2
  let L := √q
  let wgt : ℝ → ℝ := fun v => (L / √(x ^ 2 + v ^ 2)) ^ σ
  let g : ℝ → ℝ := fun w => exp (-c * w ^ 2)
  let F : ℝ → ℝ := fun w => g w * wgt (y + w)
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hL0 : 0 < L := sqrt_pos.mpr hq0
  have hLσ : 0 < L ^ σ := rpow_pos_of_pos hL0 _
  have hroot (v : ℝ) : x ≤ √(x ^ 2 + v ^ 2) :=
    le_sqrt_of_sq_le (by nlinarith only [sq_nonneg v])
  have hwgt (v : ℝ) : wgt v ≤ K := hCap v
  have hcF : Continuous F := by
    dsimp [F, g, wgt]
    apply Continuous.mul (by fun_prop)
    refine (Continuous.div (by fun_prop) (by fun_prop) (fun v => ?_)).rpow_const ?_
    · exact (hx.trans_le (hroot _)).ne'
    · intro v
      exact Or.inl (div_pos hL0 (hx.trans_le (hroot _))).ne'
  have hg : Integrable g := integrable_exp_neg_mul_sq hc
  have hF : Integrable F := by
    refine (hg.mul_const K).mono' hcF.aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by dsimp [F, g, wgt]; positivity)]
    exact mul_le_mul_of_nonneg_left (hwgt _) (exp_pos _).le
  have hF' : Integrable (fun w => F (-w)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hF
  have hpair : (∫ w : ℝ, F w) =
      ∫ w : ℝ in Ioi 0, g w * (wgt (y + w) + wgt (y - w)) := by
    rw [← integral_add_compl measurableSet_Ioi hF, compl_Ioi, ← neg_zero,
      ← integral_comp_neg_Ioi]
    rw [neg_zero, ← integral_add hF.integrableOn hF'.integrableOn]
    congr 1 with z
    simp only [F, g, neg_sq, sub_eq_add_neg]
    ring
  let base : ℝ → ℝ := fun z => g z * (2 * (1 + B * z ^ 2 / q))
  let tail : ℝ → ℝ := (Ioi (y / 2)).indicator (fun z => g z * (2 * K))
  have hi₂ : Integrable (fun z : ℝ => z ^ 2 * g z) μ := by
    change IntegrableOn _ (Ioi (0 : ℝ))
    simpa only [g, Real.rpow_two] using
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := c) (s := 2) hc (by norm_num))
  have hbase : Integrable base μ := by
    have he : base = fun z => 2 * g z + (2 * B / q) * (z ^ 2 * g z) := by
      funext z
      dsimp [base]
      ring
    rw [he]
    exact (hg.integrableOn.const_mul _).add (hi₂.const_mul _)
  have htail : Integrable tail μ :=
    ((hg.integrableOn (s := Ioi (0 : ℝ))).mul_const _).indicator measurableSet_Ioi
  have hbound : (∫ w : ℝ, F w) ≤ (∫ z, base z ∂μ) + ∫ z, tail z ∂μ := by
    rw [hpair, ← integral_add hbase htail]
    refine integral_mono_of_nonneg (.of_forall fun z => by
      dsimp [g, wgt]; positivity) (hbase.add htail) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := hz
    by_cases hzy : z ≤ y / 2
    · have hp := hPair z hz0.le hzy
      simp only [tail, indicator_of_notMem (show z ∉ Ioi (y / 2) from not_lt.mpr hzy), add_zero]
      exact mul_le_mul_of_nonneg_left hp (exp_pos _).le
    · have hh := add_le_add (hwgt (y + z)) (hwgt (y - z))
      have hg0 : 0 ≤ g z := (exp_pos _).le
      have hbase0 : 0 ≤ base z := by dsimp [base]; positivity
      simp only [tail, indicator_of_mem (show z ∈ Ioi (y / 2) from lt_of_not_ge hzy)]
      have hsum : wgt (y + z) + wgt (y - z) ≤ 2 * K := by linarith only [hh]
      exact (mul_le_mul_of_nonneg_left hsum hg0).trans
        (le_add_of_nonneg_left hbase0)
  have hbv : (∫ z, base z ∂μ) =
      √(π / c) * (1 + B / (2 * c * q)) := by
    have he : base = fun z => 2 * g z + (2 * B / q) * (z ^ 2 * g z) := by
      funext z
      dsimp [base]
      ring
    rw [he, integral_add (hg.integrableOn.const_mul _) (hi₂.const_mul _)]
    simp only [integral_const_mul, g, gaussian_moment2_c_k7q2 hc]
    rw [integral_gaussian_Ioi c]
    have hsum : 2 * (√(π / c) / 2) =
        √(π / c) := by ring
    have hsec : (2 * B / q) * (√(π / c) / (4 * c)) =
        √(π / c) * (B / (2 * c * q)) := by
      field_simp
      ring
    linarith only [hsum, hsec]
  have htv : (∫ z, tail z ∂μ) = 2 * K * ∫ z in Ioi (y / 2), g z := by
    dsimp only [tail]
    rw [integral_indicator measurableSet_Ioi]
    have hs : Ioi (y / 2) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by positivity)
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr hs, integral_mul_const]
    ring
  rw [hbv, htv] at hbound
  have hsum : (∫ w : ℝ, F w) ≤
      √(π / c) * (1 + B / (2 * c * q)) + √(2 * π) * (C / t) := by
    linarith only [hbound, hTail]
  change _ ≤ _ / L ^ σ
  apply (le_div_iff₀ hLσ).mpr
  rw [← integral_mul_const]
  have hm : (fun v : ℝ => exp (-c * (v - y) ^ 2) / (√(x ^ 2 + v ^ 2)) ^ σ * L ^ σ) =
      fun v => F (v - y) := by
    funext v
    simp only [F, wgt, g]
    rw [show y + (v - y) = v by ring, Real.div_rpow hL0.le (sqrt_nonneg _)]
    ring
  rw [hm, integral_sub_right_eq_self]
  exact hsum

/-- The auxiliary rational phase inequality on the central half window. -/
private theorem phase_E_lower_k7q2 {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 9 / 16)
    (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 3 / 2) :
    (16 / 27 : ℝ) ≤ 2 * (1 + β) * s / (β + s ^ 2) ^ 2 := by
  set f : ℝ → ℝ := fun u => 2 * (1 + β) * u / (β + u ^ 2) ^ 2 with hfdef
  have hden : ∀ u : ℝ, 0 < β + u ^ 2 := by
    intro u
    have h1 : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith [hβ0, h1]
  have hf32 : f (3 / 2) = 3 * (1 + β) / (β + (3 / 2) ^ 2) ^ 2 := by
    dsimp [f]
    ring_nf
  have hge32 : f (3 / 2) ≤ f s := by
    have hdiff : f s - f (3 / 2) =
        2 * (1 + β) * (3 - 2 * s) *
          (-8 * β ^ 2 + 24 * β * s + 12 * s ^ 3 + 18 * s ^ 2 + 27 * s) /
          ((β + s ^ 2) ^ 2 * (4 * β + 9) ^ 2) := by
      dsimp [f]
      have hd1 : 0 < β + s ^ 2 := hden s
      have hd2 : 0 < 4 * β + 9 := by linarith
      field_simp [hd1.ne', hd2.ne']
      ring
    have hnum : 0 ≤ 2 * (1 + β) * (3 - 2 * s) *
          (-8 * β ^ 2 + 24 * β * s + 12 * s ^ 3 + 18 * s ^ 2 + 27 * s) := by
      have hfac1 : 0 ≤ 1 + β := by linarith
      have hfac2 : 0 ≤ 3 - 2 * s := by linarith
      have hbracket : 0 ≤ -8 * β ^ 2 + 24 * β * s + 12 * s ^ 3 + 18 * s ^ 2 + 27 * s := by
        have h24 : 0 ≤ 24 * s - 8 * β := by
          have hb : 8 * β ≤ 8 * (9 / 16) := by linarith
          have hs : 12 ≤ 24 * s := by linarith
          linarith
        have hrest : 0 ≤ 12 * s ^ 3 + 18 * s ^ 2 + 27 * s := by
          have hs : 0 ≤ s := by linarith
          positivity
        have hprod : 0 ≤ β * (24 * s - 8 * β) := mul_nonneg hβ0.le h24
        nlinarith only [hprod, hrest]
      positivity
    have hdenpos : 0 < (β + s ^ 2) ^ 2 * (4 * β + 9) ^ 2 := by
      have hd2 : 0 < 4 * β + 9 := by linarith
      positivity
    have hnonnegdiff : 0 ≤ f s - f (3 / 2) := by
      rw [hdiff]
      exact div_nonneg hnum hdenpos.le
    linarith only [hnonnegdiff]
  have hf32ge : (16 / 27 : ℝ) ≤ f (3 / 2) := by
    rw [hf32]
    have hd : 0 < (β + (3 / 2) ^ 2) ^ 2 := by positivity
    rw [le_div_iff₀ hd]
    have : (16 / 27 : ℝ) * (β + (3 / 2) ^ 2) ^ 2 ≤ 3 * (1 + β) := by
      have hpoly : 3 * (1 + β) - (16 / 27 : ℝ) * (β + (3 / 2) ^ 2) ^ 2 =
          β * (9 - 16 * β) / 27 := by ring
      have hnon : 0 ≤ β * (9 - 16 * β) := by
        apply mul_nonneg hβ0.le
        linarith
      have : 0 ≤ β * (9 - 16 * β) / 27 := div_nonneg hnon (by norm_num)
      linarith only [hpoly, this]
    exact this
  exact hf32ge.trans hge32

/-- Sharpened quadratic phase bound on the central half window. -/
private theorem phase_center_sharp_k7q2 {ℓ t x y β v : ℝ}
    (hℓ : 0 < ℓ) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ^ 2 = y * (y - ℓ)) (hxt : x * (2 * y - ℓ) = t)
    (hβ : β = x ^ 2 / y ^ 2) (hβ1 : β ≤ 9 / 16)
    (hv0 : y / 2 ≤ v) (hv1 : v ≤ 3 * y / 2) :
    (x ^ 2 - v ^ 2) / 2 + ℓ * v + t * arctan (v / x) ≤
      (x ^ 2 - y ^ 2) / 2 + ℓ * y + t * arctan (y / x) -
        ((1 + (16 / 27) * β) / 2) * (v - y) ^ 2 := by
  let P : ℝ → ℝ := fun z => (x ^ 2 - z ^ 2) / 2 + ℓ * z + t * arctan (z / x)
  let P' : ℝ → ℝ := fun z => -z + ℓ + t * (x / (x ^ 2 + z ^ 2))
  let c : ℝ := (1 + (16 / 27) * β) / 2
  let GP : ℝ → ℝ := fun z => -P' z - 2 * c * (z - y)
  let G : ℝ → ℝ := fun z => P y - P z - c * (z - y) ^ 2
  have hxne : x ≠ 0 := hx.ne'
  have hdenpos : ∀ z : ℝ, 0 < x ^ 2 + z ^ 2 := fun z => by positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hyℓ : y - ℓ > 0 := by
    have hpos : 0 < y * (y - ℓ) := by rw [← hxy]; positivity
    by_contra hcon
    push_neg at hcon
    have : y * (y - ℓ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy.le hcon
    linarith
  have hβy : x ^ 2 = β * y ^ 2 := by
    rw [hβ]
    field_simp [hy.ne']
  have hℓform : ℓ = y - β * y := by
    have h1 : y * (y - ℓ) = y * (β * y) := by
      calc y * (y - ℓ) = x ^ 2 := hxy.symm
        _ = β * y ^ 2 := hβy
        _ = y * (β * y) := by ring
    have h2 := mul_left_cancel₀ hy.ne' h1
    linarith
  -- derivative of P
  have hz2 : ∀ z : ℝ, HasDerivAt (fun w : ℝ => w ^ 2) (2 * z) z := by
    intro z
    have h := (hasDerivAt_id z).pow 2
    convert h using 1 <;> first | (ext w; rfl) | (dsimp; ring) | ring
  have hPderiv : ∀ z : ℝ, HasDerivAt P (P' z) z := by
    intro z
    have harc : HasDerivAt (fun w : ℝ => arctan (w / x)) (x / (x ^ 2 + z ^ 2)) z := by
      have hd : HasDerivAt (fun w : ℝ => w / x) (1 / x) z := by
        have h := (hasDerivAt_id z).div_const x
        convert h using 1 <;> first | (ext w; rfl) | rw [one_div]
      have hderiv_eq : (1 / (1 + (z / x) ^ 2)) * (1 / x) = x / (x ^ 2 + z ^ 2) := by
        have hx2 : x ^ 2 + z ^ 2 ≠ 0 := (hdenpos z).ne'
        field_simp [hxne, hx2]
        try ring
      have hc0 := (hasDerivAt_arctan (z / x)).comp z hd
      have hc0' := hc0.congr_deriv hderiv_eq
      change HasDerivAt (fun w : ℝ => arctan (w / x)) (x / (x ^ 2 + z ^ 2)) z at hc0'
      exact hc0'
    have hquad : HasDerivAt (fun w : ℝ => (x ^ 2 - w ^ 2) / 2) (-z) z := by
      have h1 : HasDerivAt (fun w : ℝ => x ^ 2 - w ^ 2) (-(2 * z)) z := by
        have h := (hasDerivAt_const z (x ^ 2)).sub (hz2 z)
        convert h using 1 <;> first | (ext w; rfl) | (dsimp; ring) | ring
      have h2 := h1.div_const 2
      convert h2 using 1
      all_goals first | (ext w; rfl) | ring
    have hlin : HasDerivAt (fun w : ℝ => ℓ * w) ℓ z := by
      have h := (hasDerivAt_id z).const_mul ℓ
      convert h using 1 <;> first | (ext w; rfl) | (dsimp; ring) | ring
    have hsum := (hquad.add hlin).add (harc.const_mul t)
    convert hsum using 1
    all_goals first | (ext w; rfl) | (dsimp [P']; ring) | ring
  have hP'y0 : P' y = 0 := by
    dsimp [P']
    have hdeny : x ^ 2 + y ^ 2 = y * (2 * y - ℓ) := by nlinarith [hxy]
    have h2y : 0 < 2 * y - ℓ := by linarith
    have htx : t * (x / (x ^ 2 + y ^ 2)) = y - ℓ := by
      rw [hdeny, ← hxt]
      field_simp [hy.ne', h2y.ne']
      nlinarith [hxy]
    linarith
  have hP'deriv : ∀ z : ℝ, HasDerivAt P' (-1 - 2 * t * x * z / (x ^ 2 + z ^ 2) ^ 2) z := by
    intro z
    have hq : HasDerivAt (fun w : ℝ => x / (x ^ 2 + w ^ 2))
        (-(2 * x * z) / (x ^ 2 + z ^ 2) ^ 2) z := by
      have hden : HasDerivAt (fun w : ℝ => x ^ 2 + w ^ 2) (2 * z) z := by
        have h := (hasDerivAt_const z (x ^ 2)).add (hz2 z)
        convert h using 1 <;> first | (ext w; rfl) | (dsimp; ring) | ring
      have hd := (hasDerivAt_const z x).div hden (hdenpos z).ne'
      convert hd using 1
      all_goals first | (ext w; rfl) | (field_simp; ring) | ring
    have hneg : HasDerivAt (fun w : ℝ => -w) (-1) z := by
      have h := (hasDerivAt_id z).neg
      convert h using 1 <;> first | (ext w; rfl) | (dsimp; ring) | ring
    have hlin : HasDerivAt (fun w : ℝ => ℓ) (0 : ℝ) z := hasDerivAt_const z ℓ
    have hmul := hq.const_mul t
    have hsum := (hneg.add hlin).add hmul
    convert hsum using 1
    all_goals first | (ext w; rfl) | (dsimp [P']; field_simp [(hdenpos z).ne']; ring) | ring
  -- monotonicity of GP
  have hGPderiv : ∀ z : ℝ, HasDerivAt GP
      (2 * t * x * z / (x ^ 2 + z ^ 2) ^ 2 - (16 / 27) * β) z := by
    intro z
    have hneg : HasDerivAt (fun w : ℝ => -P' w)
        (-(-1 - 2 * t * x * z / (x ^ 2 + z ^ 2) ^ 2)) z := by
      have h := (hP'deriv z).neg
      convert h using 1 <;> first | (ext w; rfl) | (dsimp; ring) | ring
    have hsq : HasDerivAt (fun w : ℝ => 2 * c * (w - y)) (2 * c) z := by
      have h := ((hasDerivAt_id z).sub_const y).const_mul (2 * c)
      convert h using 1 <;> first | (ext w; rfl) | (dsimp; ring) | ring
    have hsub := hneg.sub hsq
    convert hsub using 1
    all_goals first | (ext w; rfl) | (dsimp [GP, c]; ring) | ring
  have hEnonneg : ∀ z ∈ Set.Icc (y / 2) (3 * y / 2),
      0 ≤ 2 * t * x * z / (x ^ 2 + z ^ 2) ^ 2 - (16 / 27) * β := by
    intro z hz
    have hs0 : (1 / 2 : ℝ) ≤ z / y := by
      rw [le_div_iff₀ hy]
      nlinarith [hz.1]
    have hs1 : z / y ≤ 3 / 2 := by
      rw [div_le_iff₀ hy]
      nlinarith [hz.2]
    have hxt' : t * x = x ^ 2 * (2 * y - ℓ) := by
      rw [← hxt]; ring
    have htwo : 2 * y - ℓ = y * (1 + β) := by
      rw [hℓform]; ring
    have hnum : 2 * t * x * z = 2 * β * (1 + β) * y ^ 3 * z := by
      calc 2 * t * x * z = 2 * (t * x) * z := by ring
        _ = 2 * (x ^ 2 * (2 * y - ℓ)) * z := by rw [hxt']
        _ = 2 * (β * y ^ 2 * (y * (1 + β))) * z := by rw [hβy, htwo]
        _ = _ := by ring
    have hden : (x ^ 2 + z ^ 2) ^ 2 = (β * y ^ 2 + z ^ 2) ^ 2 := by rw [hβy]
    have hEq : 2 * t * x * z / (x ^ 2 + z ^ 2) ^ 2 =
        2 * β * (1 + β) * (z / y) / (β + (z / y) ^ 2) ^ 2 := by
      rw [hnum, hden]
      have hy2ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
      field_simp [hy.ne', hy2ne]
      try ring
    have hlow := phase_E_lower_k7q2 hβ0 hβ1 hs0 hs1
    rw [hEq]
    have hmul := mul_le_mul_of_nonneg_left hlow hβ0.le
    have hmul' : (16 / 27) * β ≤
        2 * β * (1 + β) * (z / y) / (β + (z / y) ^ 2) ^ 2 := by
      calc (16 / 27) * β = β * (16 / 27) := by ring
        _ ≤ β * (2 * (1 + β) * (z / y) / (β + (z / y) ^ 2) ^ 2) := hmul
        _ = _ := by ring
    linarith only [hmul']
  have hGPmono : MonotoneOn GP (Set.Icc (y / 2) (3 * y / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun z _ => (hGPderiv z).continuousAt.continuousWithinAt)
      (fun z _ => (hGPderiv z).hasDerivWithinAt) ?_
    intro z hz
    rw [interior_Icc] at hz
    have hzI : z ∈ Set.Icc (y / 2) (3 * y / 2) :=
      ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    exact hEnonneg z hzI
  have hGPy : GP y = 0 := by dsimp [GP]; rw [hP'y0]; ring
  -- derivative of G
  have hGderiv : ∀ z : ℝ, HasDerivAt G (GP z) z := by
    intro z
    have hsub : HasDerivAt (fun w : ℝ => P y - P w) (-(P' z)) z := by
      have h := (hasDerivAt_const z (P y)).sub (hPderiv z)
      convert h using 1 <;> first | (ext w; rfl) | (dsimp; ring) | ring
    have hsq0 : HasDerivAt (fun w : ℝ => (w - y) ^ 2) (2 * (z - y)) z := by
      have h1 := ((hasDerivAt_id z).sub_const y).pow 2
      convert h1 using 1 <;> first | (ext w; rfl) | (dsimp; ring) | ring
    have hsq : HasDerivAt (fun w : ℝ => c * (w - y) ^ 2) (2 * c * (z - y)) z := by
      have h2 := hsq0.const_mul c
      convert h2 using 1 <;> first | (ext w; rfl) | ring
    have htotal := hsub.sub hsq
    convert htotal using 1
    all_goals first | (ext w; rfl) | (dsimp [GP, P']; ring) | ring
  have hGval : G v ≥ 0 := by
    rcases le_total y v with hvy | hyv
    · have hnonneg : ∀ z ∈ Set.Icc y (3 * y / 2), 0 ≤ GP z := by
        intro z hz
        have hzI : z ∈ Set.Icc (y / 2) (3 * y / 2) := ⟨by linarith [hy, hz.1], hz.2⟩
        have hyI : y ∈ Set.Icc (y / 2) (3 * y / 2) := ⟨by linarith [hy], by linarith [hy]⟩
        have hle := hGPmono hyI hzI hz.1
        simpa only [hGPy] using hle
      have hmono : MonotoneOn G (Set.Icc y (3 * y / 2)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (fun z _ => (hGderiv z).continuousAt.continuousWithinAt)
          (fun z _ => (hGderiv z).hasDerivWithinAt) ?_
        intro z hz
        rw [interior_Icc] at hz
        have hzI : z ∈ Set.Icc y (3 * y / 2) := ⟨le_of_lt hz.1, le_of_lt hz.2⟩
        exact hnonneg z hzI
      have hvI : v ∈ Set.Icc y (3 * y / 2) := ⟨hvy, hv1⟩
      have hyI : y ∈ Set.Icc y (3 * y / 2) := ⟨le_rfl, by linarith [hy]⟩
      have hle := hmono hyI hvI hvy
      have hGy : G y = 0 := by dsimp [G]; ring
      linarith only [hle, hGy]
    · have hnonpos : ∀ z ∈ Set.Icc (y / 2) y, GP z ≤ 0 := by
        intro z hz
        have hzI : z ∈ Set.Icc (y / 2) (3 * y / 2) := ⟨hz.1, by linarith [hy, hz.2]⟩
        have hyI : y ∈ Set.Icc (y / 2) (3 * y / 2) := ⟨by linarith [hy], by linarith [hy]⟩
        have hle := hGPmono hzI hyI hz.2
        simpa only [hGPy] using hle
      have hanti : AntitoneOn G (Set.Icc (y / 2) y) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (fun z _ => (hGderiv z).continuousAt.continuousWithinAt)
          (fun z _ => (hGderiv z).hasDerivWithinAt) ?_
        intro z hz
        rw [interior_Icc] at hz
        have hzI : z ∈ Set.Icc (y / 2) y := ⟨le_of_lt hz.1, le_of_lt hz.2⟩
        exact hnonpos z hzI
      have hvI : v ∈ Set.Icc (y / 2) y := ⟨hv0, hyv⟩
      have hyI : y ∈ Set.Icc (y / 2) y := ⟨by linarith [hy], le_rfl⟩
      have hle := hanti hvI hyI hyv
      have hGy : G y = 0 := by dsimp [G]; ring
      linarith only [hle, hGy]
  have hgoal : P v ≤ P y - c * (v - y) ^ 2 := by
    dsimp [G] at hGval
    linarith only [hGval]
  simpa only [P, c] using hgoal

/-- The two-sided Gaussian tail outside the central half window. -/
private theorem gaussian_outer_complement_k7q2 {y : ℝ} (hy : 0 < y) :
    (∫ v : ℝ, (Set.Icc (y / 2) (3 * y / 2))ᶜ.indicator
        (fun v => exp (-(1 / 2) * (v - y) ^ 2)) v)
      ≤ 2 * (∫ w : ℝ in Set.Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) := by
  let F : ℝ → ℝ := fun v => exp (-(1 / 2) * (v - y) ^ 2)
  let G : ℝ → ℝ := fun w => exp (-(1 / 2) * w ^ 2)
  have hGint : Integrable G := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hFint : Integrable F := by
    dsimp [F]
    apply Integrable.of_integral_ne_zero
    rw [integral_sub_right_eq_self (fun v : ℝ => exp (-(1 / 2) * v ^ 2)),
      integral_gaussian]
    positivity
  have hleft_int : Integrable ((Set.Iio (y / 2)).indicator F) :=
    hFint.indicator measurableSet_Iio
  have hright_int : Integrable ((Set.Ioi (3 * y / 2)).indicator F) :=
    hFint.indicator measurableSet_Ioi
  have hcomp : ∀ v : ℝ, (Set.Icc (y / 2) (3 * y / 2))ᶜ.indicator F v =
      (Set.Iio (y / 2)).indicator F v + (Set.Ioi (3 * y / 2)).indicator F v := by
    intro v
    by_cases h1 : v < y / 2
    · have hnot : v ∉ Set.Icc (y / 2) (3 * y / 2) := fun h => by linarith [h.1]
      have hnot2 : v ∉ Set.Ioi (3 * y / 2) := fun h => by
        have hv : 3 * y / 2 < v := h
        linarith [hv, h1, hy]
      simp [Set.indicator, h1, hnot, hnot2]
    · by_cases h2 : 3 * y / 2 < v
      · have hnot : v ∉ Set.Icc (y / 2) (3 * y / 2) := fun h => by linarith [h.2]
        have hnot1 : v ∉ Set.Iio (y / 2) := fun h => by
          have hv : v < y / 2 := h
          linarith [hv, h2, hy]
        simp [Set.indicator, h2, hnot, hnot1]
      · have hmem : v ∈ Set.Icc (y / 2) (3 * y / 2) :=
          ⟨le_of_not_gt h1, le_of_not_gt h2⟩
        have hnot1 : v ∉ Set.Iio (y / 2) := fun h => by
          have hv : v < y / 2 := h
          linarith [hv, hmem.1]
        have hnot2 : v ∉ Set.Ioi (3 * y / 2) := fun h => by
          have hv : 3 * y / 2 < v := h
          linarith [hv, hmem.2]
        simp [Set.indicator, hmem, hnot1, hnot2]
  have hleft_eq : (∫ v : ℝ in Set.Iio (y / 2), F v) =
      ∫ w : ℝ in Set.Ioi (y / 2), G w := by
    let H : ℝ → ℝ := fun v => (Set.Iio (y / 2)).indicator F v
    have hH : (∫ v : ℝ in Set.Iio (y / 2), F v) = ∫ v : ℝ, H v :=
      (integral_indicator measurableSet_Iio).symm
    have hshift : (∫ v : ℝ, H v) = ∫ v : ℝ, H (y + v) :=
      (integral_add_left_eq_self H y).symm
    have hfun : (fun v : ℝ => H (y + v)) = (Set.Iio (-(y / 2))).indicator G := by
      funext v
      dsimp [H, F, G]
      by_cases hv : y + v < y / 2
      · have hv2 : v < -(y / 2) := by linarith
        simp [Set.indicator, hv, hv2]
      · have hv2 : ¬ v < -(y / 2) := by linarith
        simp [Set.indicator, hv, hv2]
    have heven : (∫ w : ℝ in Set.Iio (-(y / 2)), G w) =
        ∫ w : ℝ in Set.Ioi (y / 2), G w := by
      rw [← integral_Iic_eq_integral_Iio (f := G) (x := -(y / 2))]
      have hneg := integral_comp_neg_Ioi (y / 2) G
      rw [← hneg]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp [G]
      ring_nf
    calc
      ∫ v : ℝ in Set.Iio (y / 2), F v = ∫ v : ℝ, H v := hH
      _ = ∫ v : ℝ, H (y + v) := hshift
      _ = ∫ v : ℝ, (Set.Iio (-(y / 2))).indicator G v := by rw [hfun]
      _ = ∫ w : ℝ in Set.Iio (-(y / 2)), G w := integral_indicator measurableSet_Iio
      _ = ∫ w : ℝ in Set.Ioi (y / 2), G w := heven
  have hright_eq : (∫ v : ℝ in Set.Ioi (3 * y / 2), F v) =
      ∫ w : ℝ in Set.Ioi (y / 2), G w := by
    let H : ℝ → ℝ := fun v => (Set.Ioi (3 * y / 2)).indicator F v
    have hH : (∫ v : ℝ in Set.Ioi (3 * y / 2), F v) = ∫ v : ℝ, H v :=
      (integral_indicator measurableSet_Ioi).symm
    have hshift : (∫ v : ℝ, H v) = ∫ v : ℝ, H (y + v) :=
      (integral_add_left_eq_self H y).symm
    have hfun : (fun v : ℝ => H (y + v)) = (Set.Ioi (y / 2)).indicator G := by
      funext v
      dsimp [H, F, G]
      by_cases hv : 3 * y / 2 < y + v
      · have hv2 : y / 2 < v := by linarith
        simp [Set.indicator, hv, hv2]
      · have hv2 : ¬ y / 2 < v := by linarith
        simp [Set.indicator, hv, hv2]
    calc
      ∫ v : ℝ in Set.Ioi (3 * y / 2), F v = ∫ v : ℝ, H v := hH
      _ = ∫ v : ℝ, H (y + v) := hshift
      _ = ∫ v : ℝ, (Set.Ioi (y / 2)).indicator G v := by rw [hfun]
      _ = ∫ w : ℝ in Set.Ioi (y / 2), G w := integral_indicator measurableSet_Ioi
  have hfinal : (∫ v : ℝ, (Set.Icc (y / 2) (3 * y / 2))ᶜ.indicator F v) =
      2 * (∫ w : ℝ in Set.Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) := by
    calc
      (∫ v : ℝ, (Set.Icc (y / 2) (3 * y / 2))ᶜ.indicator F v)
          = ∫ v : ℝ, ((Set.Iio (y / 2)).indicator F v +
              (Set.Ioi (3 * y / 2)).indicator F v) := by
            apply integral_congr_ae
            filter_upwards with v
            exact hcomp v
      _ = (∫ v : ℝ in Set.Iio (y / 2), F v) +
            (∫ v : ℝ in Set.Ioi (3 * y / 2), F v) := by
          rw [integral_add hleft_int hright_int,
            integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi]
      _ = 2 * (∫ w : ℝ in Set.Ioi (y / 2), G w) := by
          rw [hleft_eq, hright_eq]; ring
      _ = 2 * (∫ w : ℝ in Set.Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) := rfl
  exact le_of_eq hfinal

/-- Sharpified vertical contour integral bound with central quadratic phase. -/
private theorem vertical_contour_sharp_k7q2 (s : ℂ) {ℓ x y c B : ℝ}
    (hℓ : 0 < ℓ) (hx : 0 < x) (hy : 0 < y) (ht : 40 ≤ s.im)
    (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hxy : x ^ 2 = y * (y - ℓ)) (hxt : x * (2 * y - ℓ) = s.im)
    (hc : 1 / 2 ≤ c)
    (hPhase : ∀ v : ℝ, y / 2 ≤ v → v ≤ 3 * y / 2 →
      (x ^ 2 - v ^ 2) / 2 + ℓ * v + s.im * arctan (v / x) ≤
        (x ^ 2 - y ^ 2) / 2 + ℓ * y + s.im * arctan (y / x) - c * (v - y) ^ 2)
    (hWc : (∫ v : ℝ, exp (-c * (v - y) ^ 2) / (√(x ^ 2 + v ^ 2)) ^ s.re) ≤
      (√(π / c) * (1 + B / (2 * c * (x ^ 2 + y ^ 2))) + √(2 * π) * (4 / s.im)) /
        (√(x ^ 2 + y ^ 2)) ^ s.re)
    (hHalf : 2 * (√(x ^ 2 + y ^ 2) / x) *
      (∫ v : ℝ in Set.Ioi (y / 2), exp (-(1 / 2) * v ^ 2)) ≤ √(2 * π) * (4 / s.im))
    (hFar : exp (y ^ 2 / 2 - π * s.im / 2) *
      (∫ v : ℝ in Set.Iic (-2 * y), exp (-(1 / 2) * v ^ 2)) ≤
      √(2 * π) * (0.00104 / s.im ^ 2)) :
    ‖∫ v : ℝ, Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 -
        (ℓ : ℂ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
        ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s)‖ ≤
      exp ((x ^ 2 - y ^ 2) / 2 + ℓ * y + s.im * arctan (y / x)) *
        ((√(π / c) * (1 + B / (2 * c * (x ^ 2 + y ^ 2))) +
          √(2 * π) * (8 / s.im + 0.00104 / s.im ^ 2)) /
            (√(x ^ 2 + y ^ 2)) ^ s.re) := by
  let S : ℝ := (x ^ 2 - y ^ 2) / 2 + ℓ * y + s.im * arctan (y / x)
  let q : ℝ := x ^ 2 + y ^ 2
  let R0 : ℝ → ℝ := fun v => √(x ^ 2 + v ^ 2)
  let L : ℝ := (√q) ^ s.re
  let c0 : ℝ := y ^ 2 / 2 - π * s.im / 2
  let K : ℝ := √q / x
  let A : Set ℝ := Set.Icc (y / 2) (3 * y / 2)
  let F1 : ℝ → ℝ := fun v => exp (-c * (v - y) ^ 2) / (R0 v) ^ s.re
  let F2 : ℝ → ℝ := fun v => K / L * Aᶜ.indicator (fun v => exp (-(1 / 2) * (v - y) ^ 2)) v
  let F3 : ℝ → ℝ := fun v => exp c0 / L *
    (Set.Iic (-2 * y)).indicator (fun v => exp (-(1 / 2) * v ^ 2)) v
  have ht0 : 0 < s.im := by linarith
  have hc0 : 0 < c := by linarith
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hroot (v : ℝ) : x ≤ R0 v := le_sqrt_of_sq_le (by nlinarith only [sq_nonneg v])
  have hR (v : ℝ) : 0 < R0 v := hx.trans_le (hroot v)
  have hL : 0 < L := rpow_pos_of_pos (sqrt_pos.mpr hq0) _
  have hK : 0 < K := by dsimp [K]; positivity
  have hyx : x ≤ y := (sq_le_sq₀ hx.le hy.le).mp (by
    nlinarith only [hxy, mul_nonneg hy.le hℓ.le])
  have hGy : Integrable (fun v : ℝ => exp (-(1 / 2) * (v - y) ^ 2)) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_sub_right_eq_self (fun v : ℝ => exp (-(1 / 2) * v ^ 2)),
      integral_gaussian]
    positivity
  have hGv : Integrable (fun v : ℝ => exp (-(1 / 2) * v ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hF1int : Integrable F1 := by
    have hcont : Continuous F1 := by
      dsimp [F1]
      refine Continuous.div (by fun_prop) ?_ (fun v => (rpow_pos_of_pos (hR v) s.re).ne')
      refine Continuous.rpow_const (by dsimp [R0]; fun_prop) ?_
      exact fun v => Or.inl (hR v).ne'
    have hGc : Integrable (fun v : ℝ => exp (-c * (v - y) ^ 2)) := by
      apply Integrable.of_integral_ne_zero
      rw [integral_sub_right_eq_self (fun v : ℝ => exp (-c * v ^ 2)),
        integral_gaussian]
      positivity
    refine (hGc.div_const (x ^ s.re)).mono' hcont.aestronglyMeasurable (.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by dsimp [F1]; positivity)]
    exact div_le_div_of_nonneg_left (exp_pos _).le (rpow_pos_of_pos hx _)
      (rpow_le_rpow hx.le (hroot v) hσ0)
  have hF2int : Integrable F2 := by
    have h := (hGy.const_mul (K / L)).indicator
      (measurableSet_Icc (a := y / 2) (b := 3 * y / 2)).compl
    refine h.congr (Filter.Eventually.of_forall fun v => ?_)
    dsimp [F2, A]
    by_cases hv : v ∈ (Set.Icc (y / 2) (3 * y / 2))ᶜ
    · simp [Set.indicator, hv]
    · simp [Set.indicator, hv]
  have hF3int : Integrable F3 := by
    have h := (hGv.const_mul (exp c0 / L)).indicator (measurableSet_Iic (a := -2 * y))
    refine h.congr (Filter.Eventually.of_forall fun v => ?_)
    dsimp [F3]
    by_cases hv : v ∈ Set.Iic (-2 * y)
    · simp [Set.indicator, hv]
    · simp [Set.indicator, hv]
  have hsumint : Integrable (fun v => F1 v + F2 v + F3 v) :=
    (hF1int.add hF2int).add hF3int
  have hLrad : 0 < √q := sqrt_pos.mpr hq0
  have hxq : x ≤ √q := by simpa [q, R0] using hroot y
  have hCap (v : ℝ) : (√q / R0 v) ^ s.re ≤ K := by
    dsimp [K]
    have hge : (1 : ℝ) ≤ √q / x := by rw [one_le_div hx]; exact hxq
    have hratio : √q / R0 v ≤ √q / x :=
      div_le_div_of_nonneg_left hLrad.le hx (hroot v)
    calc (√q / R0 v) ^ s.re ≤ (√q / x) ^ s.re :=
          rpow_le_rpow (by positivity) hratio hσ0
      _ ≤ √q / x := rpow_le_self_of_one_le hge hσ1
  have hinvR : ∀ v : ℝ, 1 / (R0 v) ^ s.re ≤ K / L := by
    intro v
    have h1 : L ≤ K * (R0 v) ^ s.re := by
      have hcapp := hCap v
      have hdiv : L / (R0 v) ^ s.re = (√q / R0 v) ^ s.re := by
        dsimp [L, q]
        rw [Real.div_rpow (sqrt_nonneg _) (sqrt_nonneg _)]
      rw [← hdiv] at hcapp
      rwa [div_le_iff₀ (rpow_pos_of_pos (hR v) s.re)] at hcapp
    rw [div_le_iff₀ (rpow_pos_of_pos (hR v) s.re)]
    rw [show K / L * (R0 v) ^ s.re = K * (R0 v) ^ s.re / L by ring]
    exact (le_div_iff₀ hL).mpr (by simpa only [one_mul, mul_comm] using h1)
  have hF1point : ∀ v : ℝ,
      ‖Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 -
        (ℓ : ℂ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
        ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s)‖ ≤
      exp S * (F1 v + F2 v + F3 v) := by
    intro v
    rw [book_vertical_integrand_norm s hx ℓ v]
    have hF1nonneg : 0 ≤ F1 v := by
      dsimp [F1]
      exact div_nonneg (exp_pos _).le (rpow_pos_of_pos (hR v) s.re).le
    have hF2nonneg : 0 ≤ F2 v := by
      dsimp [F2]
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => (exp_pos _).le) v)
    have hF3nonneg : 0 ≤ F3 v := by
      dsimp [F3]
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => (exp_pos _).le) v)
    have hExpS : 0 < exp S := exp_pos S
    have hsummono : ∀ a : ℝ, 0 ≤ a → a ≤ F1 v → a ≤ F1 v + F2 v + F3 v := by
      intro a ha hac; linarith
    by_cases hv : v ≤ -2 * y
    · have hRge : R0 y ≤ R0 v := Real.sqrt_le_sqrt (by
        have hh := pow_le_pow_left₀ hy.le (show y ≤ -v by linarith) 2
        simpa only [neg_sq, add_comm] using add_le_add_left hh (x ^ 2))
      have hp := exp_le_exp.mpr (book_vertical_phase_far hℓ ht0 hx hyx hv)
      have hden : L ≤ (R0 v) ^ s.re := by
        dsimp [L, q]
        have hR0y : R0 y = √(x ^ 2 + y ^ 2) := rfl
        have : (√(x ^ 2 + y ^ 2)) = R0 y := rfl
        exact rpow_le_rpow (by positivity) hRge hσ0
      have hnum : exp ((x ^ 2 - v ^ 2) / 2 + ℓ * v + s.im * arctan (v / x)) ≤
          exp (S - (v ^ 2 - y ^ 2) / 2 - π * s.im / 2) := by
        apply exp_le_exp.mpr
        simpa [S] using hp
      have hdiv : exp ((x ^ 2 - v ^ 2) / 2 + ℓ * v + s.im * arctan (v / x)) /
            (R0 v) ^ s.re ≤ exp S * F3 v := by
        have hstep := div_le_div₀ (exp_pos _).le hnum hL hden
        have hEq : exp (S - (v ^ 2 - y ^ 2) / 2 - π * s.im / 2) / L = exp S * F3 v := by
          dsimp [F3, c0, A]
          rw [Set.indicator_of_mem (show v ∈ Set.Iic (-2 * y) from hv)]
          have hex : S - (v ^ 2 - y ^ 2) / 2 - π * s.im / 2 =
              S + (y ^ 2 / 2 - π * s.im / 2) + -(1 / 2) * v ^ 2 := by ring
          rw [hex, exp_add, exp_add]
          ring
        exact hstep.trans_eq hEq
      calc exp ((x ^ 2 - v ^ 2) / 2 + ℓ * v + s.im * arctan (v / x)) /
            (R0 v) ^ s.re ≤ exp S * F3 v := hdiv
        _ ≤ exp S * (F1 v + F2 v + F3 v) := by
          apply mul_le_mul_of_nonneg_left _ hExpS.le
          linarith only [hF1nonneg, hF2nonneg, hF3nonneg]
    · have hvge : -2 * y ≤ v := le_of_lt (not_le.mp hv)
      by_cases hA : y / 2 ≤ v ∧ v ≤ 3 * y / 2
      · have hp := exp_le_exp.mpr (hPhase v hA.1 hA.2)
        have hdiv : exp ((x ^ 2 - v ^ 2) / 2 + ℓ * v + s.im * arctan (v / x)) /
              (R0 v) ^ s.re ≤ exp S * F1 v := by
          have hstep : exp ((x ^ 2 - v ^ 2) / 2 + ℓ * v + s.im * arctan (v / x)) / (R0 v) ^ s.re ≤
              exp (S - c * (v - y) ^ 2) / (R0 v) ^ s.re :=
            div_le_div_of_nonneg_right hp (rpow_pos_of_pos (hR v) s.re).le
          have hEq : exp (S - c * (v - y) ^ 2) / (R0 v) ^ s.re = exp S * F1 v := by
            dsimp [F1]
            rw [show S - c * (v - y) ^ 2 = S + -c * (v - y) ^ 2 by ring, exp_add]
            ring
          exact hstep.trans_eq hEq
        calc exp ((x ^ 2 - v ^ 2) / 2 + ℓ * v + s.im * arctan (v / x)) /
              (R0 v) ^ s.re ≤ exp S * F1 v := hdiv
          _ ≤ exp S * (F1 v + F2 v + F3 v) := by
            apply mul_le_mul_of_nonneg_left _ hExpS.le
            linarith only [hF1nonneg, hF2nonneg, hF3nonneg]
      · have hp := exp_le_exp.mpr (book_vertical_phase_center hℓ ht0 hx hy hxy hxt hvge)
        have hdiv : exp ((x ^ 2 - v ^ 2) / 2 + ℓ * v + s.im * arctan (v / x)) /
              (R0 v) ^ s.re ≤ exp S * F2 v := by
          have hstep : exp ((x ^ 2 - v ^ 2) / 2 + ℓ * v + s.im * arctan (v / x)) / (R0 v) ^ s.re ≤
              exp (S - (v - y) ^ 2 / 2) / (R0 v) ^ s.re :=
            div_le_div_of_nonneg_right hp (rpow_pos_of_pos (hR v) s.re).le
          have hEq : exp (S - (v - y) ^ 2 / 2) / (R0 v) ^ s.re =
              exp S * (exp (-(1 / 2) * (v - y) ^ 2) / (R0 v) ^ s.re) := by
            rw [show S - (v - y) ^ 2 / 2 = S + -(1 / 2) * (v - y) ^ 2 by ring, exp_add]
            ring
          have hcap := hinvR v
          have hw0 : 0 ≤ exp (-(1 / 2) * (v - y) ^ 2) := exp_pos _ |>.le
          have hbound := mul_le_mul_of_nonneg_right hcap hw0
          have hF2val : F2 v = K / L * exp (-(1 / 2) * (v - y) ^ 2) := by
            dsimp [F2, A]
            rw [Set.indicator_of_mem (show v ∈ (Set.Icc (y / 2) (3 * y / 2))ᶜ from hA)]
          have hEq2 : exp S * (exp (-(1 / 2) * (v - y) ^ 2) / (R0 v) ^ s.re) ≤
              exp S * F2 v := by
            apply mul_le_mul_of_nonneg_left _ hExpS.le
            have hgoaleq : exp (-(1 / 2) * (v - y) ^ 2) / (R0 v) ^ s.re =
                1 / (R0 v) ^ s.re * exp (-(1 / 2) * (v - y) ^ 2) := by
              rw [div_eq_mul_inv, one_div]
              ring
            rw [hgoaleq, hF2val]
            exact hbound
          exact (hstep.trans_eq hEq).trans hEq2
        calc exp ((x ^ 2 - v ^ 2) / 2 + ℓ * v + s.im * arctan (v / x)) /
              (R0 v) ^ s.re ≤ exp S * F2 v := hdiv
          _ ≤ exp S * (F1 v + F2 v + F3 v) := by
            apply mul_le_mul_of_nonneg_left _ hExpS.le
            linarith only [hF1nonneg, hF2nonneg, hF3nonneg]
  have hF2intval : (∫ v : ℝ, F2 v) ≤ √(2 * π) * (4 / s.im) / L := by
    have hF2eq : (∫ v : ℝ, F2 v) = K / L *
        (∫ v : ℝ, Aᶜ.indicator (fun v => exp (-(1 / 2) * (v - y) ^ 2)) v) := by
      dsimp [F2]
      rw [← integral_const_mul]
    have houter := gaussian_outer_complement_k7q2 hy
    have hF2le1 : (∫ v : ℝ, F2 v) ≤ K / L *
        (2 * ∫ w : ℝ in Set.Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) := by
      rw [hF2eq]
      exact mul_le_mul_of_nonneg_left houter (by positivity)
    have hKL : K / L * (2 * ∫ w : ℝ in Set.Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) =
        (2 * (√q / x) * ∫ w : ℝ in Set.Ioi (y / 2), exp (-(1 / 2) * w ^ 2)) / L := by
      dsimp [K, q]; ring
    rw [hKL] at hF2le1
    exact hF2le1.trans (div_le_div_of_nonneg_right hHalf hL.le)
  have hF3intval : (∫ v : ℝ, F3 v) ≤ √(2 * π) * (0.00104 / s.im ^ 2) / L := by
    have hF3eq : (∫ v : ℝ, F3 v) = exp c0 / L *
        (∫ v : ℝ in Set.Iic (-2 * y), exp (-(1 / 2) * v ^ 2)) := by
      dsimp [F3]
      rw [integral_const_mul]
      congr 1
      exact integral_indicator measurableSet_Iic
    rw [hF3eq]
    have hStep := div_le_div_of_nonneg_right hFar hL.le
    have heq : exp c0 / L * (∫ v : ℝ in Set.Iic (-2 * y), exp (-(1 / 2) * v ^ 2)) =
        (exp c0 * (∫ v : ℝ in Set.Iic (-2 * y), exp (-(1 / 2) * v ^ 2))) / L := by
      ring
    rw [heq]
    exact hStep
  have hmain : ‖∫ v : ℝ, Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 -
        (ℓ : ℂ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
        ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s)‖ ≤
      exp S * ((∫ v : ℝ, F1 v) + (∫ v : ℝ, F2 v) + (∫ v : ℝ, F3 v)) := by
    have hInt : Integrable (fun v => exp S * (F1 v + F2 v + F3 v)) :=
      hsumint.const_mul (exp S)
    have hle := norm_integral_le_of_norm_le hInt (.of_forall fun v => hF1point v)
    calc _ ≤ ∫ v : ℝ, exp S * (F1 v + F2 v + F3 v) := hle
      _ = exp S * ((∫ v : ℝ, F1 v) + (∫ v : ℝ, F2 v) + (∫ v : ℝ, F3 v)) := by
        rw [integral_const_mul]
        congr 1
        have h12 : Integrable (fun v : ℝ => F1 v + F2 v) := hF1int.add hF2int
        calc (∫ v : ℝ, F1 v + F2 v + F3 v)
            = ∫ v : ℝ, (F1 v + F2 v) + F3 v := rfl
          _ = (∫ v : ℝ, F1 v + F2 v) + ∫ v : ℝ, F3 v := integral_add h12 hF3int
          _ = ((∫ v : ℝ, F1 v) + ∫ v : ℝ, F2 v) + ∫ v : ℝ, F3 v := by
              rw [integral_add hF1int hF2int]
  change _ ≤ exp S * ((√(π / c) * (1 + B / (2 * c * q)) +
        √(2 * π) * (8 / s.im + 0.00104 / s.im ^ 2)) / L)
  have hW := hWc
  change (∫ v : ℝ, F1 v) ≤
      (√(π / c) * (1 + B / (2 * c * q)) + √(2 * π) * (4 / s.im)) / L at hW
  have hF2' := hF2intval
  have hF3' := hF3intval
  have hLne : L ≠ 0 := hL.ne'
  calc ‖∫ v : ℝ, Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 -
        (ℓ : ℂ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
        ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s)‖
      ≤ exp S * ((∫ v : ℝ, F1 v) + (∫ v : ℝ, F2 v) + (∫ v : ℝ, F3 v)) := hmain
    _ ≤ exp S * (((√(π / c) * (1 + B / (2 * c * q)) + √(2 * π) * (4 / s.im)) / L) +
          (√(2 * π) * (4 / s.im) / L) + (√(2 * π) * (0.00104 / s.im ^ 2) / L)) := by
        gcongr
        try linarith only [hW, hF2', hF3']
    _ = exp S * ((√(π / c) * (1 + B / (2 * c * q)) +
          √(2 * π) * (8 / s.im + 0.00104 / s.im ^ 2)) / L) := by
        field_simp [hLne]
        ring

/-- The rational parametrization `ups (Rt u)` on `(0,1)`. -/
private theorem ups_Rt_k7q2 {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    BookE.ups (BookL1523.Rt u) = (1 + u ^ 2) / (1 - u ^ 2) := by
  have hq : 0 < 1 - u ^ 2 := by nlinarith
  have hs : √(1 + BookL1523.Rt u ^ 2) =
      (1 + 6 * u ^ 2 + u ^ 4) / (1 - u ^ 2) ^ 2 := by
    rw [show 1 + BookL1523.Rt u ^ 2 =
        ((1 + 6 * u ^ 2 + u ^ 4) / (1 - u ^ 2) ^ 2) ^ 2 by
      unfold BookL1523.Rt; field_simp; ring]
    exact sqrt_sq (by positivity)
  unfold BookE.ups
  rw [hs]
  rw [show (1 + (1 + 6 * u ^ 2 + u ^ 4) / (1 - u ^ 2) ^ 2) / 2 =
      ((1 + u ^ 2) / (1 - u ^ 2)) ^ 2 by field_simp; ring]
  exact sqrt_sq (by positivity)

/-- `Ft` is strictly increasing on `(0,1)`. -/
private theorem Ft_strictMonoOn_k7q2 :
    StrictMonoOn BookL1523.Ft (Set.Ioo (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · intro x hx
    exact (BookL1523.hasDerivAt_Ft x).continuousAt.continuousWithinAt
  · intro x hx
    rw [(BookL1523.hasDerivAt_Ft x).deriv]
    positivity

/-- The explicit lower value `Ft(7/10) ≥ 0.4798`. -/
private theorem Ft_07_ge_k7q2 : (0.4798 : ℝ) ≤ BookL1523.Ft (7 / 10) := by
  have harc := BookE.arctan_ge_of_lt_one (X := (7 / 10 : ℝ)) (by norm_num) (by norm_num)
  have hP : BookE.P17 ((1 - (7 : ℝ) / 10) / (1 + (7 : ℝ) / 10)) ≤ (0.175 : ℝ) := by
    norm_num [BookE.P17]
  have hpi : (3.141592 : ℝ) ≤ π := Real.pi_gt_d6.le
  have hlow : (0.4798 : ℝ) ≤
      arctan (7 / 10) -
        (7 : ℝ) / 10 * (1 - (7 / 10) ^ 2) / (2 * (1 + (7 / 10) ^ 2)) := by
    have hπ : π / 4 - (0.175 : ℝ) ≤ arctan (7 / 10) := by
      linarith only [harc, hP]
    have hrat : (7 : ℝ) / 10 * (1 - (7 / 10) ^ 2) / (2 * (1 + (7 / 10) ^ 2)) =
        357 / 2980 := by norm_num
    rw [hrat]
    linarith only [hπ, hpi]
  simpa only [BookL1523.Ft, BookL1523.gt] using hlow

/-- If `E (Rt u) ≤ 0.4798` then `u ≤ 7/10`. -/
private theorem tau_le_07_of_E_le_k7q2 {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hE : BookE.E (BookL1523.Rt u) ≤ 0.4798) : u ≤ 7 / 10 := by
  by_contra hcon
  push_neg at hcon
  have hEu : BookE.E (BookL1523.Rt u) = BookL1523.Ft u :=
    BookL1523.E_Rt hu0 hu1
  have hmono := Ft_strictMonoOn_k7q2
    (show (7 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by constructor <;> norm_num)
    (show u ∈ Set.Ioo (0 : ℝ) 1 from ⟨hu0, hu1⟩) hcon
  have hle := Ft_07_ge_k7q2
  rw [hEu] at hE
  linarith only [hmono, hle, hE]

/-- Scaling identity for the vertical power factor. -/
private theorem scale_factor_eq_k7q2 {t q τ σ : ℝ} (ht0 : 0 < t) (hτ0 : 0 < τ)
    (hq : q = t / τ) :
    t ^ (σ - 1 / 2) / (√q) ^ σ = (√(t * τ)) ^ σ / √t := by
  have hsqrtq : √q = √t / √τ := by
    rw [hq]
    exact Real.sqrt_div' t hτ0.le
  have hst : (√t) ^ σ = t ^ (σ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
    congr 1
    ring
  have hstau : (√τ) ^ σ = τ ^ (σ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ0.le]
    congr 1
    ring
  have htB : (√(t * τ)) ^ σ = (t * τ) ^ (σ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ t * τ)]
    congr 1
    ring
  rw [hsqrtq, Real.div_rpow (sqrt_nonneg t) (sqrt_nonneg τ), hst, hstau, htB,
    Real.mul_rpow ht0.le hτ0.le]
  have htne : t ^ (σ / 2) ≠ 0 := (rpow_pos_of_pos ht0 _).ne'
  have hdivdiv : t ^ (σ - 1 / 2) / (t ^ (σ / 2) / τ ^ (σ / 2)) =
      t ^ (σ - 1 / 2) * τ ^ (σ / 2) / t ^ (σ / 2) := by
    field_simp [htne, (rpow_pos_of_pos hτ0 _).ne']
  rw [hdivdiv]
  have hsub : t ^ (σ - 1 / 2) / t ^ (σ / 2) = t ^ ((σ - 1) / 2) := by
    rw [← Real.rpow_sub ht0]
    congr 1
    ring
  calc t ^ (σ - 1 / 2) * τ ^ (σ / 2) / t ^ (σ / 2)
      = (t ^ (σ - 1 / 2) / t ^ (σ / 2)) * τ ^ (σ / 2) := by ring
    _ = t ^ ((σ - 1) / 2) * τ ^ (σ / 2) := by rw [hsub]
    _ = t ^ (σ / 2) * t ^ (-(1 / 2 : ℝ)) * τ ^ (σ / 2) := by
        rw [show (σ - 1) / 2 = σ / 2 + -(1 / 2) by ring, Real.rpow_add ht0]
    _ = t ^ (σ / 2) * τ ^ (σ / 2) / √t := by
        rw [Real.rpow_neg ht0.le, Real.sqrt_eq_rpow]
        ring

/-- The pure scaling factor is at most `0.837` when `τ ≤ 7/10`. -/
private theorem scale_le_07_k7q2 {t q τ σ : ℝ} (ht : 100 ≤ t) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 7 / 10) (hq : q = t / τ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    t ^ (σ - 1 / 2) / (√q) ^ σ ≤ 0.837 := by
  have ht0 : 0 < t := by linarith
  have hsqrtle : 0 < √t := sqrt_pos.mpr ht0
  rw [scale_factor_eq_k7q2 (σ := σ) ht0 hτ0 hq]
  set B := √(t * τ)
  have hBnonneg : 0 ≤ B := sqrt_nonneg _
  by_cases hB1 : 1 ≤ B
  · have hpow := Real.rpow_le_self_of_one_le hB1 hσ1
    have hstep : B ^ σ / √t ≤ √τ := by
      calc B ^ σ / √t ≤ B / √t := div_le_div_of_nonneg_right hpow hsqrtle.le
        _ = √τ := by
          dsimp [B]
          rw [Real.sqrt_mul ht0.le]
          field_simp [hsqrtle.ne']
    have hsqrtτ : √τ ≤ 0.837 := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · linarith only [hτ0]
      · norm_num at *
        linarith only [hτ1]
    exact hstep.trans hsqrtτ
  · have hBle : B ≤ 1 := le_of_not_ge hB1
    have hpow := Real.rpow_le_one hBnonneg hBle hσ0
    have hstep : B ^ σ / √t ≤ 0.1 := by
      have h1 : B ^ σ / √t ≤ 1 / √t := div_le_div_of_nonneg_right hpow hsqrtle.le
      have hsqrt10 : 10 ≤ √t := by
        have h100 : (10 : ℝ) = √100 := by
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]
        rw [h100]
        exact Real.sqrt_le_sqrt ht
      have h2 : 1 / √t ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hsqrt10
      linarith
    linarith

/-- The joint coefficient bound at `τ ≤ 7/10`. -/
private theorem tau_quarter_le_k7q2 {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 7 / 10) :
    √τ * √(π / ((1 + (16 / 27) * τ ^ 2) / 2)) ≤ 1.85 := by
  set cτ := (1 + (16 / 27) * τ ^ 2) / 2
  have hcpos : 0 < cτ := by dsimp [cτ]; positivity
  have hnonneg2 : 0 ≤ √(π / cτ) := sqrt_nonneg _
  have hsq : (√τ * √(π / cτ)) ^ 2 = 2 * π * τ / (1 + (16 / 27) * τ ^ 2) := by
    rw [mul_pow, sq_sqrt hτ0.le, sq_sqrt (by positivity : 0 ≤ π / cτ)]
    dsimp [cτ]
    field_simp
    try ring
  have htarget : (√τ * √(π / cτ)) ^ 2 ≤ (1.85 : ℝ) ^ 2 := by
    rw [hsq]
    have hdenpos : 0 < 1 + (16 / 27) * τ ^ 2 := by positivity
    rw [div_le_iff₀ hdenpos]
    have hpi : π < 3.1416 := Real.pi_lt_d4
    have hPτ : 0 ≤ (1369 / 400 : ℝ) * (1 + (16 / 27) * τ ^ 2) -
        2 * (3.1416 : ℝ) * τ := by
      have hident : (1369 / 400 : ℝ) * (1 + (16 / 27) * τ ^ 2) -
          2 * (3.1416 : ℝ) * τ =
          24371 / 1350000 + (7 / 10 - τ) * (164143 / 33750 - (1369 / 675) * τ) := by
        ring
      have hlin : 0 ≤ 164143 / 33750 - (1369 / 675) * τ := by linarith only [hτ1]
      have hdif : 0 ≤ 7 / 10 - τ := by linarith
      rw [hident]
      exact add_nonneg (by norm_num) (mul_nonneg hdif hlin)
    have h159 : (1.85 : ℝ) ^ 2 = 1369 / 400 := by norm_num
    have hpi2 : 2 * π * τ ≤ 2 * (3.1416 : ℝ) * τ := by
      nlinarith only [hpi, hτ0]
    have hgoal : 2 * π * τ ≤ (1369 / 400 : ℝ) * (1 + (16 / 27) * τ ^ 2) := by
      linarith only [hPτ, hpi2]
    rw [h159]
    exact hgoal
  exact (sq_le_sq₀ (mul_nonneg (sqrt_nonneg τ) hnonneg2) (by norm_num)).mp htarget

/-- The scaling factor times the quarter-square-root factor is at most `1.85`. -/
private theorem scale_quarter_le_k7q2 {t q τ σ : ℝ} (ht : 100 ≤ t) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 7 / 10) (hq : q = t / τ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    t ^ (σ - 1 / 2) / (√q) ^ σ *
        √(π / ((1 + (16 / 27) * τ ^ 2) / 2)) ≤ 1.85 := by
  have ht0 : 0 < t := by linarith
  have hsqrtle : 0 < √t := sqrt_pos.mpr ht0
  have hform := scale_factor_eq_k7q2 (σ := σ) ht0 hτ0 hq
  have hsqpi : √(π / ((1 + (16 / 27) * τ ^ 2) / 2)) ≤ √(2 * π) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by positivity : 0 < (1 + (16 / 27) * τ ^ 2) / 2)]
    have htau : 0 ≤ (16 / 27 : ℝ) * τ ^ 2 := by positivity
    nlinarith only [pi_pos, htau]
  rw [hform]
  set B := √(t * τ)
  have hBnonneg : 0 ≤ B := sqrt_nonneg _
  by_cases hB1 : 1 ≤ B
  · have hpow := Real.rpow_le_self_of_one_le hB1 hσ1
    have hT : B ^ σ / √t ≤ √τ := by
      calc B ^ σ / √t ≤ B / √t := div_le_div_of_nonneg_right hpow hsqrtle.le
        _ = √τ := by
          dsimp [B]
          rw [Real.sqrt_mul ht0.le]
          field_simp [hsqrtle.ne']
    have hfac : 0 ≤ √(π / ((1 + (16 / 27) * τ ^ 2) / 2)) := sqrt_nonneg _
    calc B ^ σ / √t * √(π / ((1 + (16 / 27) * τ ^ 2) / 2))
        ≤ √τ * √(π / ((1 + (16 / 27) * τ ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_right hT hfac
      _ ≤ 1.85 := tau_quarter_le_k7q2 hτ0 hτ1
  · have hBle : B ≤ 1 := le_of_not_ge hB1
    have hpow := Real.rpow_le_one hBnonneg hBle hσ0
    have hT : B ^ σ / √t ≤ 0.1 := by
      have h1 : B ^ σ / √t ≤ 1 / √t := div_le_div_of_nonneg_right hpow hsqrtle.le
      have hsqrt10 : 10 ≤ √t := by
        have h100 : (10 : ℝ) = √100 := by
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]
        rw [h100]
        exact Real.sqrt_le_sqrt ht
      have h2 : 1 / √t ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hsqrt10
      linarith
    have h2π : √(2 * π) ≤ 2.507 := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · positivity
      · nlinarith only [Real.pi_lt_d4]
    have hfac : 0 ≤ √(π / ((1 + (16 / 27) * τ ^ 2) / 2)) := sqrt_nonneg _
    have hprod : B ^ σ / √t * √(π / ((1 + (16 / 27) * τ ^ 2) / 2)) ≤ 0.1 * 2.507 := by
      apply mul_le_mul hT (hsqpi.trans h2π) hfac (by norm_num)
    norm_num at hprod ⊢
    linarith

/-- The large saddle rate case from the book's opposite sign estimate. -/
private theorem opposite_mellin_large_k7q2 (δ : ℝ) (s : ℂ) (hδ : δ ≠ 0)
    (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (ht : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|)
    (hsign : δ * s.im < 0)
    (hElarge : (0.4798 : ℝ) ≤ BookE.E (|s.im| / (π * δ) ^ 2)) :
    ‖gaussianMellin δ s‖ ≤
      2.1085 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) +
        saddleRemainder δ s.im / 2 := by
  have ht100 : 100 ≤ |s.im| := (le_max_left _ _).trans ht
  have ht0 : 0 < |s.im| := by linarith
  have ht40 : 40 ≤ |s.im| := by linarith
  have htd : 4 * π ^ 2 * |δ| ≤ |s.im| := (le_max_right _ _).trans ht
  have htbook : max (4 * π * |δ|) 40 ≤ |s.im| := by
    apply max_le
    · have h4 : 4 * π * |δ| ≤ 4 * π ^ 2 * |δ| := by
        have h1 : 4 * π ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg δ)
      linarith only [h4, htd]
    · linarith only [ht100]
  have hbook := book_mellin_opposite_sign_closed_strip δ s hσ0 hσ1 hδ hsign htbook
  have hMge : √|s.im| ≤ max (√|s.im|) (2 * π * |δ|) := le_max_left _ _
  have hMpos : 0 < max (√|s.im|) (2 * π * |δ|) :=
    lt_of_lt_of_le (sqrt_pos.mpr ht0) hMge
  have hsqrtrpow : (√|s.im|) ^ s.re = |s.im| ^ (s.re / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt ht0)]
    congr 1
    ring
  have hpow_le : |s.im| ^ (s.re - 1 / 2) /
      (max (√|s.im|) (2 * π * |δ|)) ^ s.re ≤ 1 := by
    have h1 : (√|s.im|) ^ s.re ≤
        (max (√|s.im|) (2 * π * |δ|)) ^ s.re :=
      rpow_le_rpow (sqrt_nonneg _) hMge hσ0
    have hstep : |s.im| ^ (s.re - 1 / 2) /
          (max (√|s.im|) (2 * π * |δ|)) ^ s.re ≤
        |s.im| ^ (s.re - 1 / 2) / (√|s.im|) ^ s.re :=
      div_le_div_of_nonneg_left (rpow_nonneg (abs_nonneg _) _)
        (rpow_pos_of_pos (sqrt_pos.mpr ht0) _) h1
    have hident : |s.im| ^ (s.re - 1 / 2) / (√|s.im|) ^ s.re =
        (√|s.im|) ^ (s.re - 1) := by
      rw [hsqrtrpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt ht0)]
      rw [← Real.rpow_sub ht0]
      congr 1
      ring
    have hbase1 : (1 : ℝ) ≤ √|s.im| := by
      have hsqrt10 : 10 ≤ √|s.im| := by
        have h100 : (10 : ℝ) = √100 := by
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]
        rw [h100]
        exact Real.sqrt_le_sqrt ht100
      linarith only [hsqrt10]
    have hle1 : (√|s.im|) ^ (s.re - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase1 (by linarith)
    rw [hident] at hstep
    exact hstep.trans hle1
  have hfactor : (1 + 5.6 / |s.im|) * √(2 * π) ≤ 2.6475 := by
    have hsqrt2pi : √(2 * π) ≤ 2.507 := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · positivity
      · nlinarith only [Real.pi_lt_d4]
    have h5 : 5.6 / |s.im| ≤ 5.6 / 100 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht100
    have hab : 1 + 5.6 / |s.im| ≤ 1.056 := by linarith only [h5]
    calc (1 + 5.6 / |s.im|) * √(2 * π)
        ≤ 1.056 * 2.507 := mul_le_mul hab hsqrt2pi (sqrt_nonneg _) (by norm_num)
      _ ≤ 2.6475 := by norm_num
  have hsqrt2pi : √(2 * π) ≤ 2.507 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith only [Real.pi_lt_d4]
  have hcoef1 : (1 + 5.6 / |s.im|) *
      (√(2 * π) * |s.im| ^ (s.re - 1 / 2) /
        (max (√|s.im|) (2 * π * |δ|)) ^ s.re) ≤ 2.6475 := by
    have hrearr : (1 + 5.6 / |s.im|) *
        (√(2 * π) * |s.im| ^ (s.re - 1 / 2) /
          (max (√|s.im|) (2 * π * |δ|)) ^ s.re) =
        ((1 + 5.6 / |s.im|) * √(2 * π)) *
          (|s.im| ^ (s.re - 1 / 2) /
            (max (√|s.im|) (2 * π * |δ|)) ^ s.re) := by ring
    rw [hrearr]
    have h := mul_le_mul hfactor hpow_le
      (div_nonneg (rpow_nonneg (abs_nonneg _) _) (rpow_pos_of_pos hMpos _).le)
      (by norm_num : (0 : ℝ) ≤ 2.6475)
    simpa using h
  have hmain : ‖gaussianMellin δ s‖ ≤
      2.6475 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
    calc ‖gaussianMellin δ s‖ ≤
        (1 + 5.6 / |s.im|) *
          (√(2 * π) * |s.im| ^ (s.re - 1 / 2) /
            (max (√|s.im|) (2 * π * |δ|)) ^ s.re) *
          exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := hbook
      _ ≤ 2.6475 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) :=
          mul_le_mul_of_nonneg_right hcoef1 (exp_nonneg _)
  have hminpos : 0 < min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|) := by
    apply lt_min
    · exact div_pos ht0 (mul_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hδ))
    · exact mul_pos (by norm_num) (sqrt_pos.mpr ht0)
  have hsecond : 0 ≤
      (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|))⁻¹ *
        exp (-min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2)
          ((25 / 32 : ℝ) * |s.im|)) :=
    mul_nonneg (inv_nonneg.mpr hminpos.le) (exp_nonneg _)
  have hRsplit : saddleRemainder δ s.im / 2 =
      (1.025 * sqrt |s.im| * exp (-0.4798 * |s.im|)) / 2 +
        ((min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|))⁻¹ *
          exp (-min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2)
            ((25 / 32 : ℝ) * |s.im|))) / 2 := by
    unfold saddleRemainder
    ring
  have hRge : 0.5125 * sqrt |s.im| * exp (-0.4798 * |s.im|) ≤
      saddleRemainder δ s.im / 2 := by
    rw [hRsplit]
    linarith only [hsecond]
  have hsqrt10 : 10 ≤ √|s.im| := by
    have h100 : (10 : ℝ) = √100 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [h100]
    exact Real.sqrt_le_sqrt ht100
  have hcoefrad : 5.125 ≤ 0.5125 * √|s.im| := by nlinarith [hsqrt10]
  have hstep1 : 5.125 * exp (-0.4798 * |s.im|) ≤
      0.5125 * √|s.im| * exp (-0.4798 * |s.im|) := by
    exact mul_le_mul_of_nonneg_right hcoefrad (exp_nonneg _)
  have hEexp : exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) ≤
      exp (-0.4798 * |s.im|) := by
    apply exp_le_exp.mpr
    nlinarith only [hElarge, ht0]
  have hRlow : 5.125 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) ≤
      saddleRemainder δ s.im / 2 := by
    calc 5.125 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|)
        ≤ 5.125 * exp (-0.4798 * |s.im|) :=
          mul_le_mul_of_nonneg_left hEexp (by norm_num)
      _ ≤ 0.5125 * √|s.im| * exp (-0.4798 * |s.im|) := hstep1
      _ ≤ saddleRemainder δ s.im / 2 := hRge
  have hmain2 : 2.6475 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) ≤
      2.1085 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) +
        5.125 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
    have hcoeff : (2.6475 : ℝ) ≤ 2.1085 + 5.125 := by norm_num
    have h : 2.6475 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) ≤
        (2.1085 + 5.125) * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) :=
      mul_le_mul_of_nonneg_right hcoeff (exp_nonneg _)
    simpa only [add_mul] using h
  linarith only [hmain, hmain2, hRlow]

private theorem mul_div_cancel_Q_k7q2 (a b c d q l : ℝ) (hq : q ≠ 0) (hl : l ≠ 0) :
    a * b / q * (c * (d / l)) = b * (a * c) * (d / (l * q)) := by
  field_simp [hq, hl]

private theorem q_cancel_factor_k7q2 (a t e k q l : ℝ) (hq : q ≠ 0) (hl : l ≠ 0) :
    a * (q * t) * e * (k / (l * q)) = a * t * e * (k / l) := by
  field_simp [hq, hl]

private theorem factor_rearrange_k7q2 (a t e k l : ℝ) (hl : l ≠ 0) :
    a * t * e * (k / l) = a * (t / l * k) * e := by
  field_simp [hl]

set_option maxHeartbeats 800000 in
/-- Sharp opposite sign Mellin estimate in the small-rate regime. -/
private theorem opposite_mellin_sharp_k7q2 (δ : ℝ) (s : ℂ) (hδ : δ < 0)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (ht : max 100 (4 * π ^ 2 * |δ|) ≤ s.im)
    (hEsmall : BookE.E (s.im / (π * δ) ^ 2) ≤ 0.4798) :
    ‖gaussianMellin δ s‖ ≤
      2.1085 * exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im) := by
  have ht100 : 100 ≤ s.im := (le_max_left _ _).trans ht
  have htd : 4 * π ^ 2 * |δ| ≤ s.im := (le_max_right _ _).trans ht
  have ht40 : 40 ≤ s.im := by linarith
  have ht0 : 0 < s.im := by linarith
  have hδne : δ ≠ 0 := ne_of_lt hδ
  let ℓ : ℝ := -2 * π * δ
  have hℓ : 0 < ℓ := by dsimp [ℓ]; nlinarith [Real.pi_pos]
  have hℓabs : ℓ = 2 * π * |δ| := by dsimp [ℓ]; rw [abs_of_neg hδ]; ring
  have htwoℓ : 2 * ℓ ≤ s.im := by
    rw [hℓabs]
    have h4 : 4 * π * |δ| ≤ 4 * π ^ 2 * |δ| := by
      have h1 : 4 * π ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg δ)
    linarith only [h4, htd]
  let r : ℝ := s.im / (π * δ) ^ 2
  have hrpos : 0 < r := by
    dsimp [r]
    exact div_pos ht0 (sq_pos_of_ne_zero (mul_ne_zero pi_ne_zero hδne))
  have harg4 : r = 4 * s.im / ℓ ^ 2 := by
    dsimp [r, ℓ]
    field_simp [pi_ne_zero, hδne]
    ring
  obtain ⟨x, y, hx, hy, hxy, hxt, hyu0⟩ := book_right_saddle_exists hℓ ht0
  have hyu_r : 2 * y - ℓ = ℓ * BookE.ups r := by
    have htmp := hyu0
    rw [← harg4] at htmp
    exact htmp
  obtain ⟨hyℓ, hyt, hsize⟩ := book_right_saddle_size hℓ hx hy hxy hxt
  have htq : s.im ≤ x ^ 2 + y ^ 2 := by
    have h1 : √s.im ≤ √(x ^ 2 + y ^ 2) := (le_max_left _ _).trans hsize
    have h2 := pow_le_pow_left₀ (sqrt_nonneg _) h1 2
    simpa [sq_sqrt ht0.le, sq_sqrt (by positivity : (0 : ℝ) ≤ x ^ 2 + y ^ 2)] using h2
  have hRatio := book_right_saddle_ratio hℓ hx hy hxy hxt ht40 htwoℓ
  obtain ⟨u, hu_mem, hur⟩ := BookL1523.Rt_surj hrpos
  have hu0 : 0 < u := hu_mem.1
  have hu1 : u < 1 := hu_mem.2
  have hEu : BookE.E r = BookL1523.Ft u := by
    rw [← hur]
    exact BookL1523.E_Rt hu0 hu1
  have hEsmall_r : BookE.E r ≤ 0.4798 := by simpa only [r] using hEsmall
  have hu_le : u ≤ 7 / 10 := by
    apply tau_le_07_of_E_le_k7q2 hu0 hu1
    rwa [hur]
  have hups : BookE.ups r = (1 + u ^ 2) / (1 - u ^ 2) := by
    rw [← hur]
    exact ups_Rt_k7q2 hu0 hu1
  have hdenu : 0 < 1 - u ^ 2 := by nlinarith
  have hyform : y = ℓ / (1 - u ^ 2) := by
    have h2 : 2 * y = ℓ * (1 + BookE.ups r) := by linarith only [hyu_r]
    rw [hups] at h2
    have h1 : (1 : ℝ) + (1 + u ^ 2) / (1 - u ^ 2) = 2 / (1 - u ^ 2) := by
      field_simp [hdenu.ne']; ring
    rw [h1] at h2
    field_simp [hdenu.ne'] at h2
    rw [eq_div_iff hdenu.ne']
    linarith only [h2]
  have hysub : y - ℓ = y * u ^ 2 := by
    rw [hyform]
    field_simp [hdenu.ne']; ring
  have hβeq : x ^ 2 / y ^ 2 = u ^ 2 := by
    rw [hxy, hysub]
    field_simp [hy.ne']
  have hβ1 : u ^ 2 ≤ 9 / 16 := by nlinarith [hu_le, hu0]
  have hℓ2 : ℓ ^ 2 = 4 * s.im / r := by
    have h1 : r * ℓ ^ 2 = 4 * s.im := by
      rw [harg4]
      field_simp [hℓ.ne']
    rw [eq_div_iff hrpos.ne']
    rw [mul_comm]
    exact h1
  have hy2 : y ^ 2 = ℓ ^ 2 / (1 - u ^ 2) ^ 2 := by
    rw [hyform]; field_simp [hdenu.ne']
  have hqexpr : x ^ 2 + y ^ 2 = y ^ 2 * (1 + u ^ 2) := by
    rw [hxy, hysub]; ring
  have hrdef_rt : r = 4 * u * (1 + u ^ 2) / (1 - u ^ 2) ^ 2 := by
    rw [← hur]; rfl
  have hq : x ^ 2 + y ^ 2 = s.im / u := by
    rw [hqexpr, hy2, hℓ2, hrdef_rt]
    field_simp [hu0.ne', hdenu.ne', ht0.ne']
  have hq' : (x ^ 2 + y ^ 2) = s.im / u := hq
  let c : ℝ := (1 + (16 / 27) * u ^ 2) / 2
  have hcge : (1 / 2 : ℝ) ≤ c := by
    dsimp [c]
    have : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith
  have hcpos : 0 < c := by linarith only [hcge]
  have hPhase : ∀ v : ℝ, y / 2 ≤ v → v ≤ 3 * y / 2 →
      (x ^ 2 - v ^ 2) / 2 + ℓ * v + s.im * arctan (v / x) ≤
        (x ^ 2 - y ^ 2) / 2 + ℓ * y + s.im * arctan (y / x) - c * (v - y) ^ 2 := by
    intro v hv0 hv1
    have h := phase_center_sharp_k7q2 (ℓ := ℓ) (t := s.im) (x := x) (y := y)
      (β := u ^ 2) (v := v) hℓ hx hy hxy hxt hβeq.symm hβ1 hv0 hv1
    simpa only [c] using h
  have hroot (v : ℝ) : x ≤ √(x ^ 2 + v ^ 2) :=
    le_sqrt_of_sq_le (by nlinarith only [sq_nonneg v])
  have hsqrtq_pos : 0 < √(x ^ 2 + y ^ 2) := sqrt_pos.mpr (by positivity)
  have hxq : x ≤ √(x ^ 2 + y ^ 2) := hroot y
  have hCap : ∀ v : ℝ,
      (√(x ^ 2 + y ^ 2) / √(x ^ 2 + v ^ 2)) ^ s.re ≤
        √(x ^ 2 + y ^ 2) / x := by
    intro v
    have hge : (1 : ℝ) ≤ √(x ^ 2 + y ^ 2) / x := by
      rw [one_le_div hx]; exact hxq
    have hratio : √(x ^ 2 + y ^ 2) / √(x ^ 2 + v ^ 2) ≤
        √(x ^ 2 + y ^ 2) / x :=
      div_le_div_of_nonneg_left (sqrt_nonneg _) hx (hroot v)
    calc (√(x ^ 2 + y ^ 2) / √(x ^ 2 + v ^ 2)) ^ s.re
        ≤ (√(x ^ 2 + y ^ 2) / x) ^ s.re :=
          rpow_le_rpow (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) hratio hσ0.le
      _ ≤ √(x ^ 2 + y ^ 2) / x := rpow_le_self_of_one_le hge hσ1
  have hPair : ∀ w : ℝ, 0 ≤ w → w ≤ y / 2 →
      (√(x ^ 2 + y ^ 2) / √(x ^ 2 + (y + w) ^ 2)) ^ s.re +
        (√(x ^ 2 + y ^ 2) / √(x ^ 2 + (y - w) ^ 2)) ^ s.re ≤
        2 * (1 + (4 / 3) * w ^ 2 / (x ^ 2 + y ^ 2)) := by
    intro w hw0 hwy
    exact book_gaussian_center_pair hx hy hw0 hwy hσ0.le hσ1
  have hGauss10 {a : ℝ} (ha : 0 < a) :
      (∫ v : ℝ in Set.Ioi a, exp (-(1 / 2) * v ^ 2)) ≤
        exp (-(1 / 2) * a ^ 2) / a := by
    have h := Decomp454b.gaussian_tail_le (1 / 2) a (by norm_num) ha
    rwa [show 2 * (1 / 2 : ℝ) * a = a by ring] at h
  have hHalf := book_gaussian_half_window_tail hx hy ht40 hyt hRatio
    (hGauss10 (div_pos hy (by norm_num)))
  have hFar := book_far_gaussian_tail ht40 hy hyt
    (hGauss10 (mul_pos (by norm_num) hy))
  have hTail : 2 * (√(x ^ 2 + y ^ 2) / x) *
      (∫ w : ℝ in Set.Ioi (y / 2), exp (-c * w ^ 2)) ≤
      √(2 * π) * (4 / s.im) := by
    have hcint : IntegrableOn (fun w : ℝ => exp (-c * w ^ 2))
        (Set.Ioi (y / 2)) := (integrable_exp_neg_mul_sq hcpos).integrableOn
    have hhalfint : IntegrableOn (fun w : ℝ => exp (-(1 / 2) * w ^ 2))
        (Set.Ioi (y / 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
    have hmono : (∫ w : ℝ in Set.Ioi (y / 2), exp (-c * w ^ 2)) ≤
        ∫ w : ℝ in Set.Ioi (y / 2), exp (-(1 / 2) * w ^ 2) := by
      refine setIntegral_mono_on hcint hhalfint measurableSet_Ioi ?_
      intro w _
      apply exp_le_exp.mpr
      have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
      nlinarith only [hcge, hw2]
    have hKnonneg : 0 ≤ 2 * (√(x ^ 2 + y ^ 2) / x) :=
      mul_nonneg (by norm_num) (div_nonneg (sqrt_nonneg _) hx.le)
    exact (mul_le_mul_of_nonneg_left hmono hKnonneg).trans hHalf
  have hWc := weighted_gaussian_integral_of_budgets_c_k7q2
    (x := x) (y := y) (t := s.im) (σ := s.re) (c := c)
    (B := (4 / 3 : ℝ)) (C := (4 : ℝ)) (K := √(x ^ 2 + y ^ 2) / x)
    hx hy ht0 htq (by norm_num) hcpos hCap hPair hTail
  have hJ := vertical_contour_sharp_k7q2 s (ℓ := ℓ) (x := x) (y := y)
    (c := c) (B := (4 / 3 : ℝ))
    hℓ hx hy ht40 hσ0.le hσ1 hxy hxt hcge hPhase hWc hHalf hFar
  let q : ℝ := x ^ 2 + y ^ 2
  let L : ℝ := (√q) ^ s.re
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hL : 0 < L := rpow_pos_of_pos (sqrt_pos.mpr hqpos) _
  let Kint : ℝ := √(π / c) * (1 + (4 / 3) / (2 * c * q)) +
      √(2 * π) * (8 / s.im + 0.00104 / s.im ^ 2)
  let P : ℝ := (x ^ 2 - y ^ 2) / 2 + ℓ * y + s.im * arctan (y / x)
  have hJ' : ‖∫ v : ℝ, Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 -
        (ℓ : ℂ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
        ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s)‖ ≤ exp P * (Kint / L) := by
    simpa only [P, Kint, q, L] using hJ
  have he : ‖Complex.exp (-((2 * (π : ℂ) * δ) ^ 2) / 2)‖ = exp (-ℓ ^ 2 / 2) := by
    rw [Complex.norm_exp]
    congr 1
    have hh : (-(2 * (π : ℂ) * δ) ^ 2 / 2) = ((-ℓ ^ 2 / 2 : ℝ) : ℂ) := by
      dsimp [ℓ]
      push_cast
      ring
    rw [hh, Complex.ofReal_re]
  have heJ : (fun v : ℝ => Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 +
            (2 * (π : ℂ) * δ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
              ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s)) =
      fun v : ℝ => Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 -
        (ℓ : ℂ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
        ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s) := by
    funext v
    congr 2
    dsimp [ℓ]
    push_cast
    ring
  have hcast : (ℓ : ℂ) = -2 * (π : ℂ) * δ := by
    dsimp [ℓ]; push_cast; ring
  have hRate := book_vertical_saddle_rate hℓ ht0 hx hy hxy hyu0
  have hRate' : -ℓ ^ 2 / 2 + P = π * s.im / 2 - BookE.E r * s.im := by
    have htmp := hRate
    rw [← harg4] at htmp
    simpa only [P] using htmp
  have hRateE : exp (-ℓ ^ 2 / 2) * exp P =
      exp (π * s.im / 2) * exp (-BookE.E r * s.im) := by
    rw [← exp_add, ← exp_add]
    congr 1
    linarith only [hRate']
  have hnorm : ‖gaussianMellin δ s‖ =
      exp (-ℓ ^ 2 / 2) * ‖Complex.Gamma s‖ / √(2 * π) *
        ‖∫ v : ℝ, Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 -
          (ℓ : ℂ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
          ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s)‖ := by
    rw [book_twisted_mellin_vertical δ s hσ0 (c := x) hx]
    change ‖Complex.exp (-((2 * (π : ℂ) * δ) ^ 2) / 2) * Complex.Gamma s /
        (Real.sqrt (2 * Real.pi) : ℂ) *
        (∫ v : ℝ, Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 +
          (2 * (π : ℂ) * δ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
            ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s))‖ = _
    rw [norm_mul, norm_div, norm_mul, he, Complex.norm_real,
      Real.norm_of_nonneg (sqrt_nonneg _), heJ]
  have hQpos : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  have hQne : (√(2 * π) : ℝ) ≠ 0 := hQpos.ne'
  have hbound0 : ‖gaussianMellin δ s‖ ≤
      (‖Complex.Gamma s‖ * exp (π * s.im / 2)) * exp (-BookE.E r * s.im) *
        (Kint / (L * √(2 * π))) := by
    rw [hnorm]
    calc exp (-ℓ ^ 2 / 2) * ‖Complex.Gamma s‖ / √(2 * π) *
          ‖∫ v : ℝ, Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 / 2 -
            (ℓ : ℂ) * Complex.I * ((x : ℂ) + (v : ℂ) * Complex.I)) *
            ((x : ℂ) + (v : ℂ) * Complex.I) ^ (-s)‖
        ≤ exp (-ℓ ^ 2 / 2) * ‖Complex.Gamma s‖ / √(2 * π) *
            (exp P * (Kint / L)) := by
          have hpre : 0 ≤ exp (-ℓ ^ 2 / 2) * ‖Complex.Gamma s‖ / √(2 * π) :=
            div_nonneg (mul_nonneg (exp_pos _).le (norm_nonneg _)) (sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left hJ' hpre
      _ = ‖Complex.Gamma s‖ * (exp (-ℓ ^ 2 / 2) * exp P) *
            (Kint / (L * √(2 * π))) := by
          exact mul_div_cancel_Q_k7q2 _ _ _ _ _ _ hQne hL.ne'
      _ = (‖Complex.Gamma s‖ * exp (π * s.im / 2)) *
            exp (-BookE.E r * s.im) * (Kint / (L * √(2 * π))) := by
          rw [hRateE]; ring
  have hKintpos : 0 ≤ Kint := by
    dsimp [Kint]
    have h1 : 0 ≤ √(π / c) := sqrt_nonneg _
    have hden : 0 ≤ 2 * c * q := mul_nonneg (mul_nonneg (by norm_num) hcpos.le) hqpos.le
    have h2 : 0 ≤ 1 + (4 / 3) / (2 * c * q) := by
      have h3 : 0 ≤ (4 / 3) / (2 * c * q) := div_nonneg (by norm_num) hden
      linarith only [h3]
    have h3 : 0 ≤ √(2 * π) * (8 / s.im + 0.00104 / s.im ^ 2) := by
      apply mul_nonneg (sqrt_nonneg _)
      have h4 : 0 ≤ 8 / s.im := div_nonneg (by norm_num) ht0.le
      have h5 : 0 ≤ 0.00104 / s.im ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
      linarith only [h4, h5]
    linarith only [mul_nonneg h1 h2, h3]
  have hGamma := book_gamma_strip_upper s hσ0.le hσ1 ht40
  have hFbound : ‖gaussianMellin δ s‖ ≤
      (1 + 2 / (9 * s.im)) * s.im ^ (s.re - 1 / 2) *
        exp (-BookE.E r * s.im) * (Kint / L) := by
    calc ‖gaussianMellin δ s‖ ≤
        (‖Complex.Gamma s‖ * exp (π * s.im / 2)) *
          exp (-BookE.E r * s.im) * (Kint / (L * √(2 * π))) := hbound0
      _ ≤ ((1 + 2 / (9 * s.im)) * (√(2 * π) * s.im ^ (s.re - 1 / 2))) *
            exp (-BookE.E r * s.im) * (Kint / (L * √(2 * π))) := by
          have h1 := mul_le_mul_of_nonneg_right hGamma (exp_nonneg (-BookE.E r * s.im))
          have h2 := mul_le_mul_of_nonneg_right h1
            (div_nonneg hKintpos (mul_pos hL hQpos).le)
          exact h2
      _ = (1 + 2 / (9 * s.im)) * s.im ^ (s.re - 1 / 2) *
            exp (-BookE.E r * s.im) * (Kint / L) := by
          exact q_cancel_factor_k7q2 _ _ _ _ _ _ hQne hL.ne'
  have hq100 : 100 ≤ q := by dsimp [q]; linarith only [htq, ht100]
  have hterm_le : (4 / 3) / (2 * c * q) ≤ 1 / 75 := by
    have hdenpos : 0 < 2 * c * q := mul_pos (mul_pos (by norm_num) hcpos) hqpos
    rw [div_le_iff₀ hdenpos]
    have hc2 : (1 : ℝ) ≤ 2 * c := by linarith only [hcge]
    have hprod : 100 ≤ 2 * c * q := by
      have hm := mul_le_mul hc2 hq100 (by norm_num : (0 : ℝ) ≤ 100)
        (mul_nonneg (by norm_num) hcpos.le)
      simpa using hm
    nlinarith only [hprod]
  have htail_le : √(2 * π) * (8 / s.im + 0.00104 / s.im ^ 2) ≤
      √(2 * π) * 0.0801 := by
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    have h8 : 8 / s.im ≤ 0.08 := by
      rw [div_le_iff₀ ht0]; nlinarith only [ht100]
    have h000 : 0.00104 / s.im ^ 2 ≤ 0.0001 := by
      have hsqpos : 0 < s.im ^ 2 := pow_pos ht0 2
      rw [div_le_iff₀ hsqpos]
      have hsq : 10000 ≤ s.im ^ 2 := by nlinarith only [ht100, ht0]
      nlinarith only [hsq]
    linarith only [h8, h000]
  have hKint_le : Kint ≤ √(π / c) * (1 + 1 / 75) + √(2 * π) * 0.0801 := by
    have hc1 : √(π / c) * (1 + (4 / 3) / (2 * c * q)) ≤
        √(π / c) * (1 + 1 / 75) :=
      mul_le_mul_of_nonneg_left (by linarith only [hterm_le]) (sqrt_nonneg _)
    dsimp [Kint]
    linarith only [hc1, htail_le]
  have hsqrt2pi_le : √(2 * π) ≤ 2.507 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith only [Real.pi_lt_d4]
  have hq'eq : q = s.im / u := by dsimp [q]; exact hq
  have hscale07 : s.im ^ (s.re - 1 / 2) / (√q) ^ s.re ≤ 0.837 :=
    scale_le_07_k7q2 (t := s.im) (q := q) (τ := u) (σ := s.re)
      ht100 hu0 hu_le hq'eq hσ0.le hσ1
  have hquarter : s.im ^ (s.re - 1 / 2) / (√q) ^ s.re * √(π / c) ≤ 1.85 := by
    have h := scale_quarter_le_k7q2 (t := s.im) (q := q) (τ := u) (σ := s.re)
      ht100 hu0 hu_le hq'eq hσ0.le hσ1
    simpa only [c] using h
  have hcore : s.im ^ (s.re - 1 / 2) / (√q) ^ s.re * Kint ≤ 2.05 := by
    have hfactorpos : 0 ≤ s.im ^ (s.re - 1 / 2) / (√q) ^ s.re :=
      div_nonneg (rpow_nonneg (le_of_lt ht0) _)
        (rpow_pos_of_pos (sqrt_pos.mpr hqpos) _).le
    have hstep1 : s.im ^ (s.re - 1 / 2) / (√q) ^ s.re * Kint ≤
        s.im ^ (s.re - 1 / 2) / (√q) ^ s.re *
          (√(π / c) * (1 + 1 / 75) + √(2 * π) * 0.0801) :=
      mul_le_mul_of_nonneg_left hKint_le hfactorpos
    have htermA : s.im ^ (s.re - 1 / 2) / (√q) ^ s.re *
          (√(π / c) * (1 + 1 / 75)) ≤ 1.85 * (1 + 1 / 75) := by
      have h := mul_le_mul_of_nonneg_right hquarter (by norm_num : (0 : ℝ) ≤ 1 + 1 / 75)
      convert h using 1 <;> ring
    have htermB : s.im ^ (s.re - 1 / 2) / (√q) ^ s.re *
          (√(2 * π) * 0.0801) ≤ 0.837 * (2.507 * 0.0801) := by
      have hb_nonneg : 0 ≤ √(2 * π) * 0.0801 := by positivity
      have hb2 : √(2 * π) * 0.0801 ≤ 2.507 * 0.0801 := by
        have h := mul_le_mul_of_nonneg_right hsqrt2pi_le (by norm_num : (0 : ℝ) ≤ 0.0801)
        simpa only [mul_comm] using h
      exact mul_le_mul hscale07 hb2 hb_nonneg (by norm_num)
    have hsum := add_le_add htermA htermB
    have hrearr : s.im ^ (s.re - 1 / 2) / (√q) ^ s.re *
          (√(π / c) * (1 + 1 / 75) + √(2 * π) * 0.0801) =
        s.im ^ (s.re - 1 / 2) / (√q) ^ s.re * (√(π / c) * (1 + 1 / 75)) +
          s.im ^ (s.re - 1 / 2) / (√q) ^ s.re * (√(2 * π) * 0.0801) := by ring
    have hsum' : (1.85 : ℝ) * (1 + 1 / 75) + (0.837 : ℝ) * ((2.507 : ℝ) * (0.0801 : ℝ)) ≤
        (2.05 : ℝ) := by
      have hrat : (185 / 100 : ℝ) * (1 + 1 / 75) +
          (837 / 1000 : ℝ) * ((2507 / 1000) * (801 / 10000)) ≤ (205 / 100 : ℝ) := by
        norm_num
      have heq : 1.85 * (1 + 1 / 75) + 0.837 * (2.507 * 0.0801) =
          (185 / 100 : ℝ) * (1 + 1 / 75) +
            (837 / 1000 : ℝ) * ((2507 / 1000) * (801 / 10000)) := by norm_num
      have heq2 : (2.05 : ℝ) = 205 / 100 := by norm_num
      calc 1.85 * (1 + 1 / 75) + 0.837 * (2.507 * 0.0801)
          = (185 / 100 : ℝ) * (1 + 1 / 75) +
              (837 / 1000 : ℝ) * ((2507 / 1000) * (801 / 10000)) := heq
        _ ≤ (205 / 100 : ℝ) := hrat
        _ = (2.05 : ℝ) := heq2.symm
    have hR : s.im ^ (s.re - 1 / 2) / (√q) ^ s.re *
        (√(π / c) * (1 + 1 / 75) + √(2 * π) * 0.0801) ≤ 2.05 := by
      rw [hrearr]
      linarith only [hsum, hsum']
    exact hstep1.trans hR
  have hCOEF : (1 + 2 / (9 * s.im)) * s.im ^ (s.re - 1 / 2) *
      exp (-BookE.E r * s.im) * (Kint / L) ≤
      2.1085 * exp (-BookE.E r * s.im) := by
    have hrearr : (1 + 2 / (9 * s.im)) * s.im ^ (s.re - 1 / 2) *
        exp (-BookE.E r * s.im) * (Kint / L) =
        (1 + 2 / (9 * s.im)) * (s.im ^ (s.re - 1 / 2) / (√q) ^ s.re * Kint) *
          exp (-BookE.E r * s.im) := by
      exact factor_rearrange_k7q2 _ _ _ _ _ hL.ne'
    rw [hrearr]
    have hfactorpos : 0 ≤ s.im ^ (s.re - 1 / 2) / (√q) ^ s.re * Kint := by
      exact mul_nonneg (div_nonneg (rpow_nonneg (le_of_lt ht0) _)
        (rpow_pos_of_pos (sqrt_pos.mpr hqpos) _).le) hKintpos
    have h1 : 1 + 2 / (9 * s.im) ≤ 1 + 2 / 900 := by
      have h9 : 900 ≤ 9 * s.im := by linarith only [ht100]
      have hd : 2 / (9 * s.im) ≤ 2 / 900 := by
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h9
      linarith only [hd]
    have h2 : (1 + 2 / (9 * s.im)) *
          (s.im ^ (s.re - 1 / 2) / (√q) ^ s.re * Kint) ≤
        (1 + 2 / 900) * 2.05 := by
      have ha := mul_le_mul_of_nonneg_right h1 hfactorpos
      have hb := mul_le_mul_of_nonneg_left hcore (by norm_num : (0 : ℝ) ≤ 1 + 2 / 900)
      linarith only [ha, hb]
    have hexp0 : 0 ≤ exp (-BookE.E r * s.im) := exp_nonneg _
    have ha := mul_le_mul_of_nonneg_right h2 hexp0
    have hnumfinal : (1 + 2 / 900 : ℝ) * 2.05 ≤ 2.1085 := by norm_num
    have hb := mul_le_mul_of_nonneg_right hnumfinal hexp0
    linarith only [ha, hb]
  have hfinal := hFbound.trans hCOEF
  simpa only [r] using hfinal

/-- The positive-ordinate, negative-shift opposite sign case with the rate split. -/
private theorem opposite_mellin_pos_k7q2 (δ : ℝ) (s : ℂ) (hδ : δ < 0)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (ht : max 100 (4 * π ^ 2 * |δ|) ≤ s.im) :
    ‖gaussianMellin δ s‖ ≤
      2.1085 * exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im) +
        saddleRemainder δ s.im / 2 := by
  have ht100 : 100 ≤ s.im := (le_max_left _ _).trans ht
  have ht0 : 0 < s.im := by linarith
  have hδne : δ ≠ 0 := ne_of_lt hδ
  by_cases hE : BookE.E (s.im / (π * δ) ^ 2) ≤ 0.4798
  · have h := opposite_mellin_sharp_k7q2 δ s hδ hσ0 hσ1 ht hE
    have hminpos : 0 < min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|) := by
      apply lt_min
      · exact div_pos (abs_pos.mpr (ne_of_gt ht0))
          (mul_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr (ne_of_lt hδ)))
      · exact mul_pos (by norm_num) (sqrt_pos.mpr (abs_pos.mpr (ne_of_gt ht0)))
    have hsecond : 0 ≤
        (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|))⁻¹ *
          exp (-min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2)
            ((25 / 32 : ℝ) * |s.im|)) :=
      mul_nonneg (inv_nonneg.mpr hminpos.le) (exp_nonneg _)
    have hrem : 0 ≤ saddleRemainder δ s.im := by
      unfold saddleRemainder
      exact add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (exp_nonneg _))
        hsecond
    linarith only [h, hrem]
  · have hElarge : (0.4798 : ℝ) ≤ BookE.E (s.im / (π * δ) ^ 2) := le_of_not_ge hE
    have hsign : δ * s.im < 0 := mul_neg_of_neg_of_pos hδ ht0
    have htabs : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| := by
      rwa [abs_of_pos ht0]
    have hElarge' : (0.4798 : ℝ) ≤ BookE.E (|s.im| / (π * δ) ^ 2) := by
      rwa [abs_of_pos ht0]
    have h := opposite_mellin_large_k7q2 δ s hδne hσ0.le hσ1 htabs hsign hElarge'
    simpa only [abs_of_pos ht0] using h

/-- LEAF. The saddle expansion at the point `s` itself.  Theorem 3.1 continued to the
critical strip gives, for a single Mellin value at height `|s.im|` and shift `δ`, the
main exponential `exp (-E * |s.im|)` with the k equal to zero coefficient of display
3.69, plus the two explicit residual terms of displays 3.73 to 3.75, which together are
`saddleRemainder δ s.im`.  Here the coefficient is already cut down to `2.1085`, half of
the pair constant `4.217`, and the residual is cut down to `saddleRemainder δ s.im / 2`,
so this leaf is one side of the target and says nothing about `1 - s`.  It is strictly
easier than the target: the target bounds the sum of the two sides, this bounds one. -/
theorem leaf_saddle_expansion_at_s (δ : ℝ) (s : ℂ) (hδ : δ ≠ 0)
    (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      2.1085 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) +
        saddleRemainder δ s.im / 2 := by
  have ht : 100 ≤ |s.im| := (le_max_left _ _).trans hτ
  have htd : 4 * π ^ 2 * |δ| ≤ |s.im| := (le_max_right _ _).trans hτ
  have hminpos : 0 < min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|) := by
    apply lt_min
    · exact div_pos (lt_of_lt_of_le (by norm_num) ht) (by positivity)
    · positivity
  have hinv0 : 0 ≤
      (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|))⁻¹ :=
    inv_nonneg.mpr hminpos.le
  have hrem0 : 0 ≤ saddleRemainder δ s.im := by
    unfold saddleRemainder
    apply add_nonneg
    · exact mul_nonneg
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (exp_nonneg _)
    · exact mul_nonneg hinv0 (exp_nonneg _)
  have hmain0 : 0 ≤ 2.1085 *
      exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) :=
    mul_nonneg (by norm_num) (exp_nonneg _)
  by_cases hs0 : s.re = 0
  · rw [Decomp511a.raw_mellin_zero_re δ s hs0, norm_zero]
    linarith [hrem0, hmain0]
  · have hsp : 0 < s.re := lt_of_le_of_ne hσ0 (Ne.symm hs0)
    have him0 : s.im ≠ 0 := by
      intro h
      norm_num [h] at ht
    have hprod0 : δ * s.im ≠ 0 := mul_ne_zero hδ him0
    rcases lt_or_gt_of_ne hprod0 with hopp | hsame
    · by_cases hδneg : δ < 0
      · have himpos : 0 < s.im := by
          by_contra hcon
          have hle : s.im ≤ 0 := le_of_not_gt hcon
          have hprod : 0 ≤ δ * s.im := mul_nonneg_of_nonpos_of_nonpos hδneg.le hle
          linarith only [hopp, hprod]
        have htpos : max 100 (4 * π ^ 2 * |δ|) ≤ s.im := by
          have htmp := hτ
          rwa [abs_of_pos himpos] at htmp
        have hb := opposite_mellin_pos_k7q2 δ s hδneg hsp hσ1 htpos
        have hb' : ‖gaussianMellin δ s‖ ≤
            2.1085 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) +
              saddleRemainder δ s.im / 2 := by
          simpa [abs_of_pos himpos] using hb
        exact hb'
      · have hδpos : 0 < δ := lt_of_le_of_ne (le_of_not_gt hδneg) (Ne.symm hδ)
        have himneg : s.im < 0 := by
          by_contra hcon
          have hge : 0 ≤ s.im := le_of_not_gt hcon
          have hprod : 0 ≤ δ * s.im := mul_nonneg hδpos.le hge
          linarith only [hopp, hprod]
        let d' : ℝ := -δ
        let s' : ℂ := starRingEnd ℂ s
        have hd'neg : d' < 0 := by dsimp [d']; linarith only [hδpos]
        have hs're : s'.re = s.re := by simp [s']
        have hs'im : s'.im = -s.im := by simp [s']
        have hs'impos : 0 < s'.im := by rw [hs'im]; linarith only [himneg]
        have ht' : max 100 (4 * π ^ 2 * |d'|) ≤ s'.im := by
          have hdabs : |d'| = |δ| := by dsimp [d']; rw [abs_neg]
          have habs : |s.im| = -s.im := abs_of_neg himneg
          have htmp := hτ
          rw [habs] at htmp
          rw [hs'im]
          rw [hdabs]
          exact htmp
        have hb := opposite_mellin_pos_k7q2 d' s' hd'neg
          (by rw [hs're]; exact hsp) (by rw [hs're]; exact hσ1) ht'
        have hnormconj : ‖gaussianMellin δ s‖ = ‖gaussianMellin d' s'‖ := by
          have hc := Decomp511b.twisted_mellin_conjugate δ s
          have hn := congrArg norm hc
          rw [Complex.norm_conj] at hn
          simpa only [d', s'] using hn
        have hR : saddleRemainder d' s'.im = saddleRemainder δ s.im := by
          dsimp [d', s']
          unfold saddleRemainder
          have hsq : ((-s.im) / (π * (-δ))) ^ 2 = (s.im / (π * δ)) ^ 2 := by
            field_simp [pi_ne_zero, hδ]
            try ring
          rw [hsq]
          simp only [abs_neg]
        have hEarg : s'.im / (π * d') ^ 2 = |s.im| / (π * δ) ^ 2 := by
          dsimp [d', s']
          rw [abs_of_neg himneg]
          field_simp [pi_ne_zero, hδ]
          try ring
        have hEb : -BookE.E (s'.im / (π * d') ^ 2) * s'.im =
            -BookE.E (|s.im| / (π * δ) ^ 2) * |s.im| := by
          rw [hEarg]
          dsimp [s']
          rw [abs_of_neg himneg]
          try ring
        have hb' : ‖gaussianMellin d' s'‖ ≤
            2.1085 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) +
              saddleRemainder δ s.im / 2 := by
          simpa only [hR, hEb] using hb
        rw [hnormconj]
        exact hb'
    · have hcont := Decomp511a.same_sign_contour δ s hsp.le hσ1 ht hsame
      have hcoef := Decomp511a.sameCoefficient_le s.re |s.im| δ hσ1 ht htd
      have hpoly := Decomp511a.polynomial_error_absorption |s.im| ht
      have hpi : (0.7798 : ℝ) ≤ π / 4 := by
        have hp := pi_gt_d6
        norm_num at hp ⊢
        nlinarith
      have hpit : (0.7798 : ℝ) * |s.im| ≤ (π / 4) * |s.im| :=
        mul_le_mul_of_nonneg_right hpi (abs_nonneg _)
      have hexp : exp (-(π / 4) * |s.im|) ≤
          exp (-0.3 * |s.im|) * exp (-0.4798 * |s.im|) := by
        rw [← exp_add]
        apply exp_le_exp.mpr
        nlinarith [hpit]
      have hsmall : ‖gaussianMellin δ s‖ ≤
          0.0008 * (sqrt |s.im| * exp (-0.4798 * |s.im|)) := by
        calc
          ‖gaussianMellin δ s‖ ≤
              Decomp511a.sameCoefficient s.re |s.im| δ * exp (-(π / 4) * |s.im|) := hcont
          _ ≤ 9 * |s.im| * sqrt |s.im| * exp (-(π / 4) * |s.im|) :=
            mul_le_mul_of_nonneg_right hcoef (exp_nonneg _)
          _ ≤ 9 * |s.im| * sqrt |s.im| *
              (exp (-0.3 * |s.im|) * exp (-0.4798 * |s.im|)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (9 * |s.im| * exp (-0.3 * |s.im|)) *
              (sqrt |s.im| * exp (-0.4798 * |s.im|)) := by ring
          _ ≤ 0.0008 * (sqrt |s.im| * exp (-0.4798 * |s.im|)) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
      have hlast0 : 0 ≤
          (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|))⁻¹ *
            exp (-min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2)
              ((25 / 32 : ℝ) * |s.im|)) :=
        mul_nonneg hinv0 (exp_nonneg _)
      have hX0 : 0 ≤ sqrt |s.im| * exp (-0.4798 * |s.im|) :=
        mul_nonneg (Real.sqrt_nonneg _) (exp_nonneg _)
      have hhalf : 0.0008 * (sqrt |s.im| * exp (-0.4798 * |s.im|)) ≤
          saddleRemainder δ s.im / 2 := by
        unfold saddleRemainder
        have hfirst : 0.0008 * (sqrt |s.im| * exp (-0.4798 * |s.im|)) ≤
            (1.025 * (sqrt |s.im| * exp (-0.4798 * |s.im|))) / 2 := by
          nlinarith [hX0]
        have hsecond : (1.025 * (sqrt |s.im| * exp (-0.4798 * |s.im|))) / 2 ≤
            (1.025 * sqrt |s.im| * exp (-0.4798 * |s.im|) +
              (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|))⁻¹ *
                exp (-min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2)
                  ((25 / 32 : ℝ) * |s.im|))) / 2 := by
          nlinarith [hlast0]
        exact hfirst.trans hsecond
      linarith [hsmall, hhalf, hmain0, hrem0]

/-- LEAF. The saddle expansion at the reflected point `1 - s`.  This is the same single
Mellin bound as the previous leaf, applied to `1 - s`, whose real part `1 - s.re` is again
in the closed critical strip and whose imaginary part is `-s.im`, so both `|(1 - s).im|`
and the saddle rate `BookE.E (|(1 - s).im| / (π * δ) ^ 2)` are the same numbers as at `s`
and the statement is written with `|s.im|` for that reason.  It carries the other half
`2.1085` of the constant and the other half `saddleRemainder δ s.im / 2` of the
remainder.  It is strictly easier than the target and independent of the previous leaf:
neither implies the other, and the target does not imply either. -/
theorem leaf_saddle_expansion_at_one_sub_s (δ : ℝ) (s : ℂ) (hδ : δ ≠ 0)
    (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) :
    ‖gaussianMellin δ (1 - s)‖ ≤
      2.1085 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) +
        saddleRemainder δ s.im / 2 := by
  have h := leaf_saddle_expansion_at_s δ (1 - s) hδ
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    (by simpa using hτ)
  have him : (1 - s).im = -s.im := by simp
  have hre : saddleRemainder δ (-s.im) = saddleRemainder δ s.im := by
    unfold saddleRemainder
    simp only [abs_neg, neg_div, neg_sq]
  rw [him, abs_neg, hre] at h
  exact h

/-- The pair expansion of Corollary 3.2 at `k` equal to zero, assembled from the two
one-sided saddle expansions: the two halves of the coefficient add to the paper's
`4.217`, the two halves of the residual add to `saddleRemainder δ s.im`, and what is left
is the arithmetic of the sum. -/
theorem saddle_pair_expansion_split (δ : ℝ) (s : ℂ) (hδ : δ ≠ 0)
    (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) :
    ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤
      4.217 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) +
        saddleRemainder δ s.im := by
  have h1 := leaf_saddle_expansion_at_s δ s hδ hσ0 hσ1 hτ
  have h2 := leaf_saddle_expansion_at_one_sub_s δ s hδ hσ0 hσ1 hτ
  linarith only [h1, h2]

end LeanLab.HelfgottMajor.Decomp503a

#print axioms LeanLab.HelfgottMajor.Decomp503a.leaf_saddle_expansion_at_one_sub_s
