import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
Pintz 2018 page 23, display 8.6.
The two elementary bounds on a zero contribution at the prime-window endpoints.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open MeasureTheory intervalIntegral

/-- The change of a single zero term is bounded both by the window length
times the derivative bound and by the endpoint powers divided by height. -/
theorem pintz_zero_endpoint_min869 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (ρ : ℂ)
    (hρ : 1 / 2 ≤ ρ.re) (hρ₁ : ρ.re ≤ 1) :
    ‖((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤
      min ((b - a) * a ^ (ρ.re - 1)) (6 * b ^ ρ.re / (1 + |ρ.im|)) := by
  have hb := ha.trans_le hab
  have hre : 0 < ρ.re := by linarith
  apply le_min
  · have hp : -1 < (ρ - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
    have hI : (∫ x : ℝ in a..b, (x : ℂ) ^ (ρ - 1)) =
        ((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ := by
      simpa only [sub_add_cancel] using
        integral_cpow (a := a) (b := b) (r := ρ - 1) (Or.inl hp)
    rw [← hI, mul_comm, ← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans hx.1), Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos ha hx.1.le (sub_nonpos.mpr hρ₁)
  · have hRe : ρ.re ≤ ‖ρ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hIm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm _
    have hn : 0 < ‖ρ‖ := hre.trans_le hRe
    have hh : 0 < 1 + |ρ.im| := by linarith [abs_nonneg ρ.im]
    rw [norm_div]
    calc
      ‖(b : ℂ) ^ ρ - (a : ℂ) ^ ρ‖ / ‖ρ‖ ≤ (2 * b ^ ρ.re) / ‖ρ‖ := by
        apply div_le_div_of_nonneg_right _ hn.le
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hb, Complex.norm_cpow_eq_rpow_re_of_pos ha]
        linarith [Real.rpow_le_rpow ha.le hab hre.le]
      _ ≤ (6 * b ^ ρ.re) / (1 + |ρ.im|) := by
        apply (div_le_div_iff₀ hn hh).mpr
        have hden : 1 + |ρ.im| ≤ 3 * ‖ρ‖ := by linarith
        nlinarith only [mul_le_mul_of_nonneg_left hden
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hb.le ρ.re))]


/-- The integrated cross term in display 8.22 gains the reciprocal of the
separation between the two ordinates. -/
theorem pintz_zero_pair_window869 {x : ℝ} (hx : 0 < x) (ρ τ : ℂ)
    (hρ : 0 ≤ ρ.re) (hρ₁ : ρ.re ≤ 1) (hτ : 0 ≤ τ.re) (hτ₁ : τ.re ≤ 1) :
    ‖∫ u : ℝ in x..3 * x, (u : ℂ) ^ (ρ + star τ)‖ ≤
      108 * x ^ (ρ.re + τ.re + 1) / (1 + |ρ.im - τ.im|) := by
  let s := ρ + star τ
  have hRe : (s + 1).re = ρ.re + τ.re + 1 := by simp [s]
  have hIm : (s + 1).im = ρ.im - τ.im := by simp [s, sub_eq_add_neg]
  have hRe1 : 1 ≤ (s + 1).re := by rw [hRe]; linarith
  have hn : 0 < ‖s + 1‖ := by
    have h := (le_abs_self (s + 1).re).trans (Complex.abs_re_le_norm (s + 1))
    linarith
  have him := Complex.abs_im_le_norm (s + 1)
  have hre := (le_abs_self (s + 1).re).trans (Complex.abs_re_le_norm (s + 1))
  have hden : 1 + |ρ.im - τ.im| ≤ 2 * ‖s + 1‖ := by rw [← hIm]; linarith
  have hdpos : 0 < 1 + |ρ.im - τ.im| := by linarith [abs_nonneg (ρ.im - τ.im)]
  have hs : -1 < s.re := by simp [s]; linarith
  have hx3 : 0 < 3 * x := by linarith
  change ‖∫ u : ℝ in x..3 * x, (u : ℂ) ^ s‖ ≤ _
  rw [integral_cpow (Or.inl hs), norm_div]
  calc
    _ ≤ (2 * (3 * x) ^ (s + 1).re) / ‖s + 1‖ := by
      apply div_le_div_of_nonneg_right _ hn.le
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx3, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      linarith [Real.rpow_le_rpow hx.le (show x ≤ 3 * x by linarith)
        (zero_le_one.trans hRe1)]
    _ ≤ (4 * (3 * x) ^ (s + 1).re) / (1 + |ρ.im - τ.im|) := by
      apply (div_le_div_iff₀ hn hdpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hden
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hx3.le (s + 1).re))]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hdpos.le
      rw [Real.mul_rpow (by norm_num) hx.le, hRe]
      have hp : (3 : ℝ) ^ (ρ.re + τ.re + 1) ≤ 27 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (show ρ.re + τ.re + 1 ≤ 3 by linarith)).trans_eq (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hx.le
        (ρ.re + τ.re + 1))]

open scoped ComplexConjugate in
/-- The cross-term estimate in display 8.22 bounds the integrated square
of a finite zero sum with fixed coefficients on the interval. -/
theorem pintz_zero_sum_energy869 {ι : Type*} (S : Finset ι) (ρ c : ι → ℂ)
    {x : ℝ} (hx : 0 < x) (hρ : ∀ j ∈ S, 0 ≤ (ρ j).re ∧ (ρ j).re ≤ 1) :
    (∫ u : ℝ in x..3 * x, ‖∑ j ∈ S, c j * (u : ℂ) ^ ρ j‖ ^ 2) ≤
      ∑ j ∈ S, ∑ k ∈ S, ‖c j‖ * ‖c k‖ *
        (108 * x ^ ((ρ j).re + (ρ k).re + 1) / (1 + |(ρ j).im - (ρ k).im|)) := by
  classical
  let f (j : ι) (u : ℝ) := c j * (u : ℂ) ^ ρ j
  let g (j k : ι) (u : ℝ) := c j * conj (c k) * (u : ℂ) ^ (ρ j + conj (ρ k))
  have hxx : x ≤ 3 * x := by linarith
  have hcont (j k : ι) : ContinuousOn (g j k) (Set.Icc x (3 * x)) := by
    apply continuousOn_const.mul
    intro u hu
    exact (Complex.continuousAt_ofReal_cpow_const u _
      (Or.inr (hx.trans_le hu.1).ne')).continuousWithinAt
  have hpoint (u : ℝ) (hu : u ∈ Set.Icc x (3 * x)) :
      (↑(‖∑ j ∈ S, f j u‖ ^ 2) : ℂ) = ∑ j ∈ S, ∑ k ∈ S, g j k u := by
    have hu₀ := hx.trans_le hu.1
    have hc (z : ℂ) : conj ((u : ℂ) ^ z) = (u : ℂ) ^ conj z := by
      have harg : (u : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hu₀.le]
        exact Real.pi_ne_zero.symm
      simpa only [Complex.conj_ofReal] using (Complex.cpow_conj (u : ℂ) z harg).symm
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    change (∑ j ∈ S, f j u) * starRingEnd ℂ (∑ j ∈ S, f j u) = _
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    change f j u * conj (f k u) = g j k u
    rw [show conj (f k u) = conj (c k) * conj ((u : ℂ) ^ ρ k) by
      dsimp only [f]
      exact map_mul (starRingEnd ℂ) _ _, hc]
    dsimp only [g, f]
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu₀.ne')]
    ring
  have hint : (↑(∫ u : ℝ in x..3 * x, ‖∑ j ∈ S, f j u‖ ^ 2) : ℂ) =
      ∑ j ∈ S, ∑ k ∈ S, (c j * conj (c k)) *
        ∫ u : ℝ in x..3 * x, (u : ℂ) ^ (ρ j + conj (ρ k)) := by
    rw [← intervalIntegral.integral_ofReal]
    refine (intervalIntegral.integral_congr (g := fun u => ∑ j ∈ S, ∑ k ∈ S, g j k u) ?_).trans ?_
    · intro u hu
      rw [Set.uIcc_of_le hxx] at hu
      exact hpoint u hu
    · rw [intervalIntegral.integral_finsetSum
        (fun j _ => (continuousOn_finsetSum _ (fun k _ => hcont j k)).intervalIntegrable_of_Icc hxx)]
      apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_finsetSum (fun k _ => (hcont j k).intervalIntegrable_of_Icc hxx)]
      apply Finset.sum_congr rfl
      intro k _
      exact intervalIntegral.integral_const_mul _ _
  change (∫ u : ℝ in x..3 * x, ‖∑ j ∈ S, f j u‖ ^ 2) ≤ _
  rw [← Complex.ofReal_re (∫ u : ℝ in x..3 * x, ‖∑ j ∈ S, f j u‖ ^ 2), hint]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun j hj => (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left
    (pintz_zero_pair_window869 hx (ρ j) (ρ k) (hρ j hj).1 (hρ j hj).2 (hρ k hk).1 (hρ k hk).2)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Pintz display 8.22. A bound for the sum of the reciprocal ordinate gaps
from each zero gives an energy estimate in terms of the diagonal sum. -/
theorem pintz_zero_sum_energy_of_row_bound869 {ι : Type*} (S : Finset ι)
    (ρ c : ι → ℂ) {x L : ℝ} (hx : 0 < x)
    (hρ : ∀ j ∈ S, 0 ≤ (ρ j).re ∧ (ρ j).re ≤ 1)
    (hL : ∀ j ∈ S, ∑ k ∈ S, (1 + |(ρ j).im - (ρ k).im|)⁻¹ ≤ L) :
    (∫ u : ℝ in x..3 * x, ‖∑ j ∈ S, c j * (u : ℂ) ^ ρ j‖ ^ 2) ≤
      108 * x * L * ∑ j ∈ S, (‖c j‖ * x ^ (ρ j).re) ^ 2 := by
  let a (j : ι) := ‖c j‖ * x ^ (ρ j).re
  let w (j k : ι) := (1 + |(ρ j).im - (ρ k).im|)⁻¹
  have hsym (j k : ι) : w j k = w k j := by
    dsimp only [w]
    rw [abs_sub_comm]
  have hfactor (j k : ι) :
      ‖c j‖ * ‖c k‖ * (108 * x ^ ((ρ j).re + (ρ k).re + 1) /
        (1 + |(ρ j).im - (ρ k).im|)) = 108 * x * (a j * a k * w j k) := by
    dsimp only [a, w]
    rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
    ring
  have hpair (j k : ι) : a j * a k * w j k ≤
      (a j ^ 2 * w j k + a k ^ 2 * w k j) / 2 := by
    have h := mul_le_mul_of_nonneg_right
      (by simpa only [mul_assoc] using two_mul_le_add_sq (a j) (a k))
      (show 0 ≤ w j k by dsimp only [w]; positivity)
    rw [← hsym j k]
    linarith only [h]
  have hrows : (∑ j ∈ S, ∑ k ∈ S, a j ^ 2 * w j k) ≤ L * ∑ j ∈ S, a j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Finset.mul_sum, mul_comm L]
    exact mul_le_mul_of_nonneg_left (hL j hj) (sq_nonneg _)
  have hsum : (∑ j ∈ S, ∑ k ∈ S, (a j ^ 2 * w j k + a k ^ 2 * w k j) / 2) =
      ∑ j ∈ S, ∑ k ∈ S, a j ^ 2 * w j k := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    rw [show (∑ j ∈ S, ∑ k ∈ S, a k ^ 2 * w k j) =
      (∑ j ∈ S, ∑ k ∈ S, a j ^ 2 * w j k) from Finset.sum_comm]
    ring
  calc
    _ ≤ _ := pintz_zero_sum_energy869 S ρ c hx hρ
    _ = 108 * x * ∑ j ∈ S, ∑ k ∈ S, a j * a k * w j k := by
      simp only [hfactor, Finset.mul_sum]
    _ ≤ 108 * x * ∑ j ∈ S, ∑ k ∈ S, (a j ^ 2 * w j k + a k ^ 2 * w k j) / 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpair j k) (by positivity)
    _ = 108 * x * ∑ j ∈ S, ∑ k ∈ S, a j ^ 2 * w j k := by rw [hsum]
    _ ≤ 108 * x * (L * ∑ j ∈ S, a j ^ 2) := mul_le_mul_of_nonneg_left hrows (by positivity)
    _ = _ := by dsimp only [a]; ring

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.pintz_zero_endpoint_min869

#print axioms LeanLab.LPZ2007.pintz_zero_pair_window869

#print axioms LeanLab.LPZ2007.pintz_zero_sum_energy869

#print axioms LeanLab.LPZ2007.pintz_zero_sum_energy_of_row_bound869
