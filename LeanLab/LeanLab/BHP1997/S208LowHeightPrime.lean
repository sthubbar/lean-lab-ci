import Mathlib
import LeanLab.BHP1997.Abel514
import LeanLab.BHP1997.ContourDecay11051
import LeanLab.BHP1997.T131PrimeWindow866

namespace LeanLab.BHP1997.DecompC165d

open Complex Filter MeasureTheory Set

/-- P0069 page 20, Lemma 5. Abel summation transfers a uniform error for theta
to a weighted prime sum. The main term is the integral of the weight. -/
theorem s208_weighted_prime_discrepancy {u v E D : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    {f g : ℝ → ℂ} (hder : ∀ y ∈ Icc u v, HasDerivAt f (g y) y)
    (hg : ContinuousOn g (Icc u v))
    (hθ : ∀ y ∈ Icc u v, |Chebyshev.theta y - y| ≤ E)
    (hD : ∀ y ∈ Icc u v, ‖g y‖ ≤ D) :
    ‖(∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
        f p * (Real.log p : ℂ)) - ∫ y in u..v, f y‖ ≤
      E * (‖f u‖ + ‖f v‖ + (v - u) * D) := by
  classical
  let c (n : ℕ) : ℂ := if n.Prime then (Real.log n : ℂ) else 0
  let err (y : ℝ) : ℂ := ((Chebyshev.theta y - y : ℝ) : ℂ)
  have hprefix (y : ℝ) : (∑ n ∈ Finset.Icc 0 ⌊y⌋₊, c n) = (Chebyshev.theta y : ℂ) := by
    rw [Chebyshev.theta_eq_sum_Icc, ofReal_sum, Finset.sum_filter]
  have hgInt : IntegrableOn g (Icc u v) := hg.integrableOn_Icc
  have hEq : EqOn (deriv f) g (Icc u v) := fun y hy => (hder y hy).deriv
  have hDInt : IntegrableOn (deriv f) (Icc u v) := hgInt.congr_fun hEq.symm measurableSet_Icc
  have hf : ContinuousOn f (Icc u v) := fun y hy => (hder y hy).continuousAt.continuousWithinAt
  have hthetaInt : IntervalIntegrable (fun y => g y * (Chebyshev.theta y : ℂ)) volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    simpa only [hprefix] using (integrableOn_mul_sum_Icc (m := 0) c hu hgInt)
  have hyInt : IntervalIntegrable (fun y : ℝ => g y * (y : ℂ)) volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact hg.mul Complex.continuous_ofReal.continuousOn
  have hfInt : IntervalIntegrable f volume u v := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le huv]
  have hprod : ∫ y in u..v, (f y + g y * (y : ℂ)) = f v * (v : ℂ) - f u * (u : ℂ) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro y hy
      rw [uIcc_of_le huv] at hy
      have hcast : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 y := by
        exact (hasDerivAt_id y).ofReal_comp
      convert (hder y hy).mul hcast using 1
      simp only [mul_one, add_comm]
    · exact hfInt.add hyInt
  rw [intervalIntegral.integral_add hfInt hyInt] at hprod
  have hsum :
      (∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ)) =
        f v * (Chebyshev.theta v : ℂ) - f u * (Chebyshev.theta u : ℂ) -
        ∫ y in u..v, g y * (Chebyshev.theta y : ℂ) := by
    have hAbel := sum_mul_eq_sub_sub_integral_mul c hu huv
      (fun y hy => (hder y hy).differentiableAt) hDInt
    have hi : (∫ y in Ioc u v, deriv f y * (Chebyshev.theta y : ℂ)) =
        ∫ y in u..v, g y * (Chebyshev.theta y : ℂ) := by
      rw [intervalIntegral.integral_of_le huv]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
        rw [hEq (Ioc_subset_Icc_self hy)]
    rw [Finset.sum_filter]
    simp only [hprefix, hi] at hAbel
    convert hAbel using 1
    exact Finset.sum_congr rfl fun n _ => by by_cases hp : n.Prime <;> simp [c, hp]
  have hmain : ∫ y in u..v, f y =
      f v * (v : ℂ) - f u * (u : ℂ) - ∫ y in u..v, g y * (y : ℂ) := by
    exact eq_sub_of_add_eq hprod
  have herr : (∫ y in u..v, g y * err y) =
      (∫ y in u..v, g y * (Chebyshev.theta y : ℂ)) -
        ∫ y in u..v, g y * (y : ℂ) := by
    simp only [err, ofReal_sub, mul_sub]
    rw [intervalIntegral.integral_sub hthetaInt hyInt]
  have hId :
      (∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ)) -
        (∫ y in u..v, f y) =
        f v * err v - f u * err u - ∫ y in u..v, g y * err y := by
    rw [hsum, hmain, herr]
    simp only [err, ofReal_sub]
    ring
  rw [hId]
  have hEnorm (y : ℝ) (hy : y ∈ Icc u v) : ‖err y‖ ≤ E := by
    simpa only [err, Complex.norm_real, Real.norm_eq_abs] using hθ y hy
  have hIntBound : ‖∫ y in u..v, g y * err y‖ ≤ D * E * (v - u) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr huv)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le huv] at hy
    have hy' := Ioc_subset_Icc_self hy
    rw [norm_mul]
    exact mul_le_mul (hD y hy') (hEnorm y hy') (norm_nonneg _) ((norm_nonneg _).trans (hD y hy'))
  calc
    _ ≤ ‖f v * err v‖ + ‖f u * err u‖ + ‖∫ y in u..v, g y * err y‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖f v‖ * E + ‖f u‖ * E + D * E * (v - u) := by
      rw [norm_mul, norm_mul]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hEnorm v ⟨huv, le_rfl⟩) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hEnorm u ⟨le_rfl, huv⟩) (norm_nonneg _))) hIntBound
    _ = _ := by ring

/-- P0069 page 20, Lemma 5. The main integral for the logarithmically weighted
prime polynomial is bounded by the reciprocal height. The theta error contributes
at most a linear factor in the height. -/
theorem s208_theta_twist_le {u v E t : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 2 * u)
    (ht : t ≠ 0) (hE : 0 ≤ E)
    (hθ : ∀ y ∈ Icc u v, |Chebyshev.theta y - y| ≤ E * y) :
    ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
        (Real.log p : ℂ) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      3 * u ^ (1 / 2 : ℝ) / |t| + 2 * E * (3 + |t|) * u ^ (1 / 2 : ℝ) := by
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  let f (y : ℝ) := (y : ℂ) ^ (-s)
  let g (y : ℝ) := (-s) * (y : ℂ) ^ (-s - 1)
  have hsr : s.re = 1 / 2 := by simp [s]
  have hsi : s.im = t := by simp [s]
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hsr
    norm_num at hsr
  have hsNorm : ‖s‖ ≤ 1 + |t| := calc
    _ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
    _ ≤ _ := by norm_num [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have huI (y : ℝ) (hy : y ∈ Icc u v) : 0 < y := hu.trans_le hy.1
  have hder (y : ℝ) (hy : y ∈ Icc u v) : HasDerivAt f (g y) y :=
    hasDerivAt_ofReal_cpow_const (huI y hy).ne' (neg_ne_zero.mpr hs0)
  have hg : ContinuousOn g (Icc u v) := by
    apply continuousOn_const.mul
    intro y hy
    exact (continuousAt_ofReal_cpow_const y (-s - 1) (Or.inr (huI y hy).ne')).continuousWithinAt
  have hfNorm (y : ℝ) (hy : y ∈ Icc u v) : ‖f y‖ ≤ u ^ (-1 / 2 : ℝ) := by
    change ‖(y : ℂ) ^ (-s)‖ ≤ _
    rw [norm_cpow_eq_rpow_re_of_pos (huI y hy), neg_re, hsr, neg_div]
    exact Real.rpow_le_rpow_of_nonpos hu hy.1 (by norm_num)
  have hgNorm (y : ℝ) (hy : y ∈ Icc u v) : ‖g y‖ ≤ (1 + |t|) * u ^ (-3 / 2 : ℝ) := by
    change ‖(-s) * (y : ℂ) ^ (-s - 1)‖ ≤ _
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (huI y hy), sub_re, neg_re, hsr, one_re,
      show -(1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]
    exact mul_le_mul hsNorm (Real.rpow_le_rpow_of_nonpos hu hy.1 (by norm_num))
      (Real.rpow_nonneg (huI y hy).le _) (by positivity)
  have hdisc := s208_weighted_prime_discrepancy hu.le huv hder hg
    (E := E * (2 * u)) (fun y hy => (hθ y hy).trans (mul_le_mul_of_nonneg_left (hy.2.trans hv) hE))
    hgNorm
  have hp₁ : u * u ^ (-1 / 2 : ℝ) = u ^ (1 / 2 : ℝ) := by
    calc
      _ = u ^ (1 : ℝ) * u ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hu]; norm_num
  have hp₃ : u * u ^ (-3 / 2 : ℝ) = u ^ (-1 / 2 : ℝ) := by
    calc
      _ = u ^ (1 : ℝ) * u ^ (-3 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hu]; norm_num
  have hscale : (v - u) * ((1 + |t|) * u ^ (-3 / 2 : ℝ)) ≤
      (1 + |t|) * u ^ (-1 / 2 : ℝ) := calc
    _ ≤ u * ((1 + |t|) * u ^ (-3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [mul_left_comm, hp₃]
  have hdiscBound : E * (2 * u) * (‖f u‖ + ‖f v‖ +
      (v - u) * ((1 + |t|) * u ^ (-3 / 2 : ℝ))) ≤
      2 * E * (3 + |t|) * u ^ (1 / 2 : ℝ) := calc
    _ ≤ E * (2 * u) * (u ^ (-1 / 2 : ℝ) + u ^ (-1 / 2 : ℝ) +
        (1 + |t|) * u ^ (-1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (hfNorm u ⟨le_rfl, huv⟩) (hfNorm v ⟨huv, le_rfl⟩)) hscale) (by positivity)
    _ = 2 * E * (3 + |t|) * (u * u ^ (-1 / 2 : ℝ)) := by ring
    _ = _ := by rw [hp₁]
  have hsr' : (-s + 1).re = (1 / 2 : ℝ) := by rw [add_re, neg_re, hsr, one_re]; norm_num
  have hden : |t| ≤ ‖-s + 1‖ := by simpa [hsi] using Complex.abs_im_le_norm (-s + 1)
  have hmain : ‖∫ y in u..v, f y‖ ≤ 3 * u ^ (1 / 2 : ℝ) / |t| := by
    change ‖∫ y in u..v, (y : ℂ) ^ (-s)‖ ≤ _
    rw [integral_cpow (Or.inl (show (-1 : ℝ) < (-s).re by rw [neg_re, hsr]; norm_num)),
      norm_div]
    refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)).trans ?_
    rw [norm_cpow_eq_rpow_re_of_pos (hu.trans_le huv), norm_cpow_eq_rpow_re_of_pos hu, hsr']
    have hroot : v ^ (1 / 2 : ℝ) ≤ 2 * u ^ (1 / 2 : ℝ) := calc
      _ ≤ (2 * u) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (hu.trans_le huv).le hv (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hu.le
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_le_iff).mpr (by norm_num)
    exact div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr ht) hden |>.trans' <|
      div_le_div_of_nonneg_right (by linarith [hroot]) (norm_nonneg _)
  have hsum : (∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ)) =
      ∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (Real.log p : ℂ) / (p : ℂ) ^ s := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [f, ofReal_natCast, cpow_neg, div_eq_mul_inv, mul_comm]
  rw [← hsum]
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hmain (hdisc.trans hdiscBound))

/-- P0069 page 20, final step of the prime polynomial estimate in Lemma 5.
A uniform bound on the logarithmically weighted prime prefixes bounds the
bare prime polynomial when the reciprocal logarithm is at most one. -/
theorem s208_remove_log_weight {u v R : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) (hR : 0 ≤ R)
    (t : ℝ)
    (h : ∀ w ∈ Icc u v, ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime,
        (Real.log p : ℂ) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ R) :
    ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
      1 / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ R := by
  classical
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  let L : ℕ := ⌊u⌋₊ + 1
  let U : ℕ := ⌊v⌋₊
  let S := (Finset.Ioc ⌊u⌋₊ U).filter Nat.Prime
  let g (p : ℕ) : ℝ := 1 / Real.log (p : ℝ)
  let f (p : ℕ) : ℂ := (g p : ℂ)
  let a (p : ℕ) : ℂ := (Real.log p : ℂ) / (p : ℂ) ^ s
  by_cases hLU : L ≤ U
  swap
  · have hS : S = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp _
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hp
      exact hLU ((Nat.succ_le_iff.mpr h₁).trans h₂)
    change ‖∑ p ∈ S, 1 / (p : ℂ) ^ s‖ ≤ R
    simpa [hS] using hR
  have hs : ∀ p ∈ S, L ≤ p ∧ p ≤ U := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    exact ⟨Nat.succ_le_iff.mpr h₁, h₂⟩
  have huL : u < (L : ℝ) := by simpa only [L, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one u
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu
  have hlog (p : ℕ) (hp : L ≤ p) : 1 ≤ Real.log (p : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (hu.trans (huL.le.trans (by exact_mod_cast hp)))
  have hg0 (p : ℕ) (hp : L ≤ p) : 0 ≤ g p := one_div_nonneg.mpr (zero_le_one.trans (hlog p hp))
  have hstep (i : ℕ) (hi : i ∈ Finset.Ico L U) :
      ‖f (i + 1) - f i‖ = g i - g (i + 1) := by
    have hiL := (Finset.mem_Ico.mp hi).1
    have hi0 : 0 < (i : ℝ) := hu0.trans (huL.trans_le (by exact_mod_cast hiL))
    have hm : g (i + 1) ≤ g i := by
      apply one_div_le_one_div_of_le (zero_lt_one.trans_le (hlog i hiL))
      exact Real.log_le_log hi0 (by exact_mod_cast Nat.le_succ i)
    change ‖(g (i + 1) : ℂ) - (g i : ℂ)‖ = _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hm)]
    ring
  have htel : ∑ i ∈ Finset.Ico L U, (g i - g (i + 1)) = g L - g U := by
    calc
      _ = -(∑ i ∈ Finset.Ico L U, (g (i + 1) - g i)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.sum_Ico_sub (f := g) hLU]; ring
  have hvariation : ‖f U‖ + ∑ i ∈ Finset.Ico L U, ‖f (i + 1) - f i‖ ≤ 1 := by
    change ‖(g U : ℂ)‖ + _ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg0 U hLU),
      Finset.sum_congr rfl hstep, htel]
    have hval : g L ≤ 1 := (div_le_one (zero_lt_one.trans_le (hlog L le_rfl))).2 (hlog L le_rfl)
    linarith
  have hpref (i : ℕ) (hi : i ∈ Finset.Ico L U) : ‖∑ p ∈ S.filter (fun p => p ≤ i), a p‖ ≤ R := by
    obtain ⟨hiL, hiU⟩ := Finset.mem_Ico.mp hi
    have hi_mem : (i : ℝ) ∈ Icc u v :=
      ⟨huL.le.trans (by exact_mod_cast hiL), (Nat.cast_le.mpr hiU.le).trans (Nat.floor_le (hu0.le.trans huv))⟩
    have heq : S.filter (fun p => p ≤ i) = (Finset.Ioc ⌊u⌋₊ i).filter Nat.Prime := by
      ext p
      simp only [S, U, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hlo, _⟩, hp⟩, hpi⟩
        exact ⟨⟨hlo, hpi⟩, hp⟩
      · rintro ⟨⟨hlo, hpi⟩, hp⟩
        exact ⟨⟨⟨hlo, hpi.trans hiU.le⟩, hp⟩, hpi⟩
    rw [heq]
    simpa only [Nat.floor_natCast] using h i hi_mem
  have hsum : (∑ p ∈ S, f p * a p) = ∑ p ∈ S, 1 / (p : ℂ) ^ s := by
    refine Finset.sum_congr rfl fun p hp => ?_
    change (g p : ℂ) * ((Real.log p : ℂ) / _) = _
    rw [← mul_div_assoc, ← ofReal_mul]
    have hl : Real.log (p : ℝ) ≠ 0 := (zero_lt_one.trans_le (hlog p (hs p hp).1)).ne'
    rw [show g p * Real.log (p : ℝ) = 1 by dsimp [g]; field_simp, ofReal_one]
  change ‖∑ p ∈ S, 1 / (p : ℂ) ^ s‖ ≤ R
  rw [← hsum]
  exact (Decomp514Abel.weighted_sum_norm_le S hs f a (h v ⟨huv, le_rfl⟩) hpref).trans
    (mul_le_of_le_one_left hR hvariation)

/-- P0069 page 20, Lemma 5. In the lower height range the strong prime number
theorem gives every logarithmic saving for the logarithmically weighted prime sum. -/
theorem s208_theta_twist_low_height {a : ℝ} (ha : 0 < a) {B : ℝ} (hB : 1 ≤ B) (A : ℝ) :
    ∃ K X : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X ≤ x → ∀ u v : ℝ,
      x ^ a ≤ u → u ≤ v → v ≤ 2 * u →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| →
        |t| ≤ Real.exp (B * Real.log x ^ (1 / 3 : ℝ)) →
        ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
          (Real.log p : ℂ) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * u ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨C, X, hC, hX⟩ := T131PrimeWindow866.theta_error_scaled ha
    (show 0 < B + 1 by linarith)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually
    (f11051_eventually_exp_neg_rpow_le A (1 / 3) 1 (by norm_num) zero_lt_one))
  refine ⟨3 + 8 * C, max 1 (max X Y), by positivity, ?_⟩
  intro x hx u v hxU huv hv t htlo hthi
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hxXY : max X Y ≤ x := (le_max_right _ _).trans hx
  have hu : 0 < u := (Real.rpow_pos_of_pos hx0 a).trans_le hxU
  let L : ℝ := Real.log x ^ (1 / 3 : ℝ)
  have hL : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg hx1) _
  let E : ℝ := C * Real.exp (-(B + 1) * L)
  have hE : 0 ≤ E := by positivity
  have ht0 : 0 < |t| := (Real.exp_pos _).trans_le htlo
  have htheta : ∀ y ∈ Icc u v, |Chebyshev.theta y - y| ≤ E * y := by
    intro y hy
    exact (hX x ((le_max_left _ _).trans hxXY) y (hxU.trans hy.1)).trans_eq (by dsimp [E, L]; ring)
  have hab := s208_theta_twist_le hu huv hv (abs_pos.mp ht0) hE htheta
  have he : Real.exp (-L) ≤ Real.log x ^ (-A) := by
    simpa only [L, one_mul] using (hY x ((le_max_right _ _).trans hxXY)).2
  have hinv : 1 / |t| ≤ Real.exp (-L) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos L) htlo
  have hthree : 3 + |t| ≤ 4 * Real.exp (B * L) := by
    have h₁ : 1 ≤ Real.exp (B * L) := Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) hL)
    linarith
  have hbudget : E * (3 + |t|) ≤ 4 * C * Real.exp (-L) := calc
    _ ≤ E * (4 * Real.exp (B * L)) := mul_le_mul_of_nonneg_left hthree hE
    _ = 4 * C * (Real.exp (-(B + 1) * L) * Real.exp (B * L)) := by dsimp [E]; ring
    _ = _ := by rw [← Real.exp_add, show -(B + 1) * L + B * L = -L by ring]
  calc
    _ ≤ _ := hab
    _ ≤ 3 * u ^ (1 / 2 : ℝ) * Real.exp (-L) +
        2 * (4 * C * Real.exp (-L)) * u ^ (1 / 2 : ℝ) := by
      rw [div_eq_mul_one_div]
      refine add_le_add (mul_le_mul_of_nonneg_left hinv (by positivity)) ?_
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbudget zero_le_two) (Real.rpow_nonneg hu.le _)
    _ = (3 + 8 * C) * u ^ (1 / 2 : ℝ) * Real.exp (-L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

/-- P0069 page 20, Lemma 5, for the bare prime sum at lower heights.
The strong prime number theorem and Abel summation supply the logarithmic decay. -/
theorem s208_prime_twist_low_height {a : ℝ} (ha : 0 < a) {B : ℝ} (hB : 1 ≤ B) (A : ℝ) :
    ∃ K X : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X ≤ x → ∀ u v : ℝ,
      x ^ a ≤ u → u ≤ v → v ≤ 2 * u →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| →
        |t| ≤ Real.exp (B * Real.log x ^ (1 / 3 : ℝ)) →
        ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,
          1 / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * u ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨K, X, hK, hX⟩ := s208_theta_twist_low_height ha hB A
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop ha).eventually_ge_atTop (Real.exp 1))
  refine ⟨K, max 1 (max X Y), hK, ?_⟩
  intro x hx u v hxU huv hv t htlo hthi
  have hx1 := (le_max_left _ _).trans hx
  have hxXY := (le_max_right _ _).trans hx
  have hu : Real.exp 1 ≤ u := (hY x ((le_max_right _ _).trans hxXY)).trans hxU
  have hR : 0 ≤ K * u ^ (1 / 2 : ℝ) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg hK (Real.rpow_nonneg ((Real.exp_pos 1).trans_le hu).le _))
      (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  refine s208_remove_log_weight hu huv hR t fun w hw => ?_
  exact hX x ((le_max_left _ _).trans hxXY) u w hxU hw.1 (hw.2.trans hv) t htlo hthi

/-- P0069 page 20, comparison for the vertical contour. At power scales a
reciprocal logarithmic width gives a constant decay factor, so that factor is
eventually larger than any fixed multiple of a negative power of the logarithm. -/
theorem s208_classical_width_no_log_saving (δ β c K : ℝ) (hβ : 0 < β) {A : ℝ}
    (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop,
      (x ^ δ) ^ (-(c / Real.log (x ^ β))) = Real.exp (-(c * δ / β)) ∧
      K * Real.log x ^ (-A) < (x ^ δ) ^ (-(c / Real.log (x ^ β))) := by
  have hlim : Tendsto (fun x : ℝ => K * Real.log x ^ (-A)) atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop hA).comp Real.tendsto_log_atTop).const_mul K
  have hlt := (tendsto_order.mp hlim).2 _ (Real.exp_pos (-(c * δ / β)))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlt] with x hx hxlt
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have he : (x ^ δ) ^ (-(c / Real.log (x ^ β))) = Real.exp (-(c * δ / β)) := by
    rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx0 δ), Real.log_rpow hx0, Real.log_rpow hx0]
    congr 1
    field_simp [hβ.ne', hL]
  exact ⟨he, by simpa only [he] using hxlt⟩

end LeanLab.BHP1997.DecompC165d
