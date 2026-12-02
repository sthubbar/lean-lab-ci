import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
The Young comparison at odd cosine critical points.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real Finset Complex
open scoped ComplexConjugate

private theorem young_root_of_critical (n : ℕ) (x : ℝ)
    (hcrit : ∑ j ∈ Icc 1 n, Real.sin (j * x) = 0) :
    let z := Complex.exp ((x : ℂ) * I)
    z ^ n = 1 ∨ z ^ (n + 1) = 1 := by
  have hs : ∑ i ∈ range n, Real.sin (x * i + x) = 0 := by
    rw [← hcrit, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ring
  have ht := Real.sin_mul_sum_sin n x x
  rw [hs, mul_zero, show ((n : ℝ) - 1) * x / 2 + x = ((n : ℝ) + 1) * x / 2 by ring] at ht
  have hp (k : ℕ) (hk : Real.sin ((k : ℝ) * x / 2) = 0) :
      Complex.exp ((x : ℂ) * I) ^ k = 1 := by
    obtain ⟨a, ha⟩ := Real.sin_eq_zero_iff.mp hk
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I a]
    congr 1
    have hc : ((a : ℝ) * Real.pi : ℝ) = (k : ℝ) * x / 2 := ha
    have hcast := congrArg (fun r : ℝ => (r : ℂ)) hc
    push_cast at hcast
    linear_combination -2 * I * hcast
  rcases mul_eq_zero.mp ht.symm with h | h
  · exact Or.inl (hp n h)
  · exact Or.inr (hp (n + 1) (by simpa only [Nat.cast_add, Nat.cast_one] using h))

private theorem young_weighted_ge (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (hr : z ^ n = 1 ∨ z ^ (n + 1) = 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    -(1 + t ^ n) / (1 + t) ≤
      (∑ i ∈ range n, (t : ℂ) ^ i * z ^ (i + 1)).re := by
  let p : ℂ := ∑ i ∈ range n, (t : ℂ) ^ i * z ^ (i + 1)
  let d : ℂ := 1 - (t : ℂ) * z
  have hgeom : p * d = z - (t : ℂ) ^ n * z ^ (n + 1) := by
    have hp : p = z * ∑ i ∈ range n, ((t : ℂ) * z) ^ i := by
      dsimp only [p]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_succ, mul_pow]
      ring
    rw [hp, mul_assoc, geom_sum_mul_neg]
    simp [mul_pow, pow_succ]
    ring
  have hne : d ≠ 0 := by
    intro he
    have h1 : (t : ℂ) * z = 1 := (sub_eq_zero.mp he).symm
    have hh := congrArg norm h1
    simp [Complex.norm_real, abs_of_nonneg ht0, hz] at hh
    linarith
  have hnorm : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hsq : normSq d = 1 - 2 * t * z.re + t ^ 2 := by
    dsimp [d]
    simp only [Complex.normSq_apply, sub_re, one_re, mul_re, ofReal_re,
      ofReal_im, zero_mul, sub_zero, sub_im, one_im, mul_im, zero_sub]
    linear_combination t ^ 2 * hnorm
  have hD : 0 < normSq d := Complex.normSq_pos.mpr hne
  have hC : 0 ≤ z.re + 1 := by
    have hb := Complex.abs_re_le_norm z
    rw [hz] at hb
    linarith [(abs_le.mp hb).1]
  have hta : 0 < 1 + t := by positivity
  have hw (k : ℕ) : t ^ k ≤ 1 := by
    simpa using pow_le_pow_left₀ ht0 ht1.le k
  have hm : p * (normSq d : ℂ) = (z - (t : ℂ) ^ n * z ^ (n + 1)) * conj d := by
    rw [← Complex.mul_conj, ← mul_assoc, hgeom]
  have hreal : p.re * normSq d =
      ((z - (t : ℂ) ^ n * z ^ (n + 1)) * conj d).re := by
    calc
      _ = (p * (normSq d : ℂ)).re := by simp [Complex.mul_re]
      _ = _ := congrArg Complex.re hm
  change -(1 + t ^ n) / (1 + t) ≤ p.re
  rw [div_le_iff₀ hta]
  apply (mul_le_mul_iff_left₀ hD).mp
  rw [show p.re * (1 + t) * normSq d = (p.re * normSq d) * (1 + t) by ring, hreal]
  rcases hr with hn | hn
  · have hz' : z ^ (n + 1) = z := by rw [pow_succ, hn, one_mul]
    rw [hz']
    have hnr : ((z - (t : ℂ) ^ n * z) * conj d).re =
        (1 - t ^ n) * (z.re - t) := by
      dsimp [d]
      rw [← Complex.ofReal_pow]
      simp only [mul_re, sub_re, conj_re, one_re, ofReal_re, ofReal_im, zero_mul,
        sub_zero, sub_im, one_im, mul_im, zero_sub, conj_im]
      linear_combination -t * (1 - t ^ n) * hnorm
    have hnp : 0 ≤ t ^ n := by positivity
    have hdiff : 0 ≤ (1 - t ^ n) * (1 - t) * (z.re + 1) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (hw n)) (sub_nonneg.mpr ht1.le)) hC
    have hextra : 0 ≤ 2 * t ^ n * normSq d := by positivity
    rw [hnr]
    rw [hsq] at hextra ⊢
    nlinarith only [hdiff, hextra]
  · have hnr : ((z - (t : ℂ) ^ n) * conj d).re =
        z.re * (1 + t ^ (n + 1)) - t - t ^ n := by
      dsimp [d]
      rw [← Complex.ofReal_pow, pow_succ]
      simp only [mul_re, sub_re, conj_re, one_re, ofReal_re, ofReal_im, zero_mul,
        sub_zero, sub_im, one_im, mul_im, zero_sub, conj_im]
      linear_combination -t * hnorm
    have hdiff : 0 ≤ (1 - t) * (1 - t ^ (n + 1)) * (z.re + 1) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr (hw (n + 1)))) hC
    rw [hn, mul_one]
    rw [hnr, hsq]
    rw [show t ^ (n + 1) = t ^ n * t by rw [pow_succ]] at hdiff ⊢
    nlinarith only [hdiff]


/-- Pomerance 2011, page 4, proof of Lemma 2. At any interior critical
point, the odd cosine partial sum is at least its value at pi. -/
theorem young_critical_value_odd_765 (n : ℕ) (hn : Odd n) (x : ℝ)
    (_hx0 : 0 < x) (_hxpi : x < Real.pi)
    (hcrit : ∑ j ∈ Icc 1 n, Real.sin (j * x) = 0) :
    ∑ j ∈ Icc 1 n, (-1 : ℝ) ^ j / (j : ℝ) ≤
      ∑ j ∈ Icc 1 n, Real.cos (j * x) / (j : ℝ) := by
  let f (a t : ℝ) := ∑ i ∈ range n, t ^ i * Real.cos ((i + 1 : ℕ) * a)
  have hfi (a : ℝ) : IntervalIntegrable (f a) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp only [f]
    fun_prop
  have heval (a : ℝ) :
      (∫ t : ℝ in 0..1, f a t) =
        ∑ j ∈ Icc 1 n, Real.cos (j * a) / (j : ℝ) := by
    dsimp only [f]
    rw [intervalIntegral.integral_finsetSum]
    · rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_mul_const, integral_pow]
      push_cast
      simp
      ring_nf
    · intro i _
      exact (by fun_prop : Continuous (fun t : ℝ => t ^ i * Real.cos ((i + 1 : ℕ) * a))).intervalIntegrable ..
  have hm : (∫ t : ℝ in 0..1, f Real.pi t) ≤ ∫ t : ℝ in 0..1, f x t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hfi _) (hfi _) ?_
    intro t ht
    set z := Complex.exp ((x : ℂ) * I) with hz
    have hzN : ‖z‖ = 1 := by simp [hz, Complex.norm_exp]
    have hr : z ^ n = 1 ∨ z ^ (n + 1) = 1 := young_root_of_critical n x hcrit
    have hright : (∑ i ∈ range n, (t : ℂ) ^ i * z ^ (i + 1)).re = f x t := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Complex.ofReal_pow, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hz, ← Complex.exp_nat_mul]
      congr 1
      rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
    have hleft : f Real.pi t = -(1 + t ^ n) / (1 + t) := by
      have hprod := geom_sum_mul_neg (-t) n
      rw [show (1 - -t : ℝ) = 1 + t by ring, hn.neg_pow] at hprod
      have hs : f Real.pi t = -(∑ i ∈ range n, (-t) ^ i) := by
        dsimp only [f]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Real.cos_nat_mul_pi, pow_succ, neg_pow]
        ring
      rw [hs, eq_div_iff (by linarith [ht.1] : (1 + t) ≠ 0), neg_mul, hprod]
      ring
    rw [hleft, ← hright]
    exact young_weighted_ge n z hzN hr t ht.1.le ht.2
  rw [heval, heval] at hm
  simpa only [Real.cos_nat_mul_pi] using hm

end LeanLab.HelfgottMajor
