import LeanLab.ChirreHagen2025.Audit377
import LeanLab.ChirreHagen2025.Decomp358d
import Mathlib.NumberTheory.AbelSummation

/-!
Chirre and Hagen, arXiv 2512.23534 page 14, Lemma A.2.
Abel summation starts at 1024 and includes the earlier primes by a rational certificate.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ChirreHagen2025.AppendixThetaBound

open Finset MeasureTheory Set
open LeanLab.ChirreHagen2025.Decomp358d.Cert (Aseq D D_pos cval cval_sound log_bounds upNat Aseq_succ)

/-- Rational majorant for one prime at the finite Abel cutoff. -/
private def primeHeadUpper (p : ℕ) : ℕ :=
  cval p (Aseq p) * Aseq p

/-- Accumulated rational numerator and logarithm bound for the finite head. -/
private def primeHeadAccum : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (0, 0)
  | n + 2 =>
      let prev := primeHeadAccum (n + 1)
      let A := prev.1 + upNat (n + 1)
      (A, prev.2 + cval (n + 2) A * A)

/-- Page 14, the accumulator agrees with the numerator sum. -/
private theorem primeHeadAccum_eq : ∀ n : ℕ,
    primeHeadAccum n = (Aseq n, ∑ p ∈ Finset.Icc 2 n, primeHeadUpper p)
  | 0 => by norm_num [primeHeadAccum, Aseq]
  | 1 => by norm_num [primeHeadAccum, Aseq]
  | n + 2 => by
      rw [primeHeadAccum, primeHeadAccum_eq (n + 1),
        Finset.sum_Icc_succ_top (a := 2) (b := n + 1) (by omega), Aseq_succ (n + 1) (by omega)]
      rfl

/-- Page 14, certificate for the prime contribution through 1024. -/
private theorem prime_head_le :
    (∑ p ∈ (Finset.Icc 1 1024).filter Nat.Prime, Real.log (p : ℝ) ^ 2 / p) ≤ 24 := by
  have hcert : (primeHeadAccum 1024).2 ≤ 24 * D ^ 2 := by decide +kernel
  rw [primeHeadAccum_eq] at hcert
  have hcast : (∑ p ∈ Finset.Icc 2 1024, (primeHeadUpper p : ℝ)) ≤
      24 * (D : ℝ) ^ 2 := by exact_mod_cast hcert
  have hsub : (Finset.Icc 1 1024).filter Nat.Prime ⊆ Finset.Icc 2 1024 := by
    intro p hp
    obtain ⟨hpIcc, hpPrime⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨hpPrime.two_le, (Finset.mem_Icc.mp hpIcc).2⟩
  have hb : (∑ p ∈ (Finset.Icc 1 1024).filter Nat.Prime, (primeHeadUpper p : ℝ) / (D : ℝ) ^ 2) ≤ 24 := by
    rw [← Finset.sum_div]
    apply (div_le_iff₀ (pow_pos D_pos 2)).2
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans hcast
  apply le_trans (Finset.sum_le_sum fun p hp => ?_) hb
  have hprime := (Finset.mem_filter.mp hp).2
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
  have hl := (log_bounds p hprime.one_lt.le).2
  have hm := cval_sound p (Aseq p) hprime.two_le hl
  rw [ArithmeticFunction.vonMangoldt_apply_prime hprime] at hm
  calc
    Real.log (p : ℝ) ^ 2 / p = (Real.log p / p) * Real.log p := by ring
    _ ≤ ((cval p (Aseq p) : ℝ) / D) * ((Aseq p : ℝ) / D) :=
      mul_le_mul hm hl (Real.log_nonneg h1) (by positivity)
    _ = _ := by rw [primeHeadUpper, Nat.cast_mul]; ring

/-- Page 14, the endpoint error for the Abel sum, bounded at the finite cutoff. -/
private theorem theta_boundary_le (x : ℝ) (hx : 1024 ≤ x) :
    Real.log x ^ 3 / (8 * Real.pi * Real.sqrt x) ≤ 1 / 2 := by
  have he : Real.exp 6 ≤ (1024 : ℝ) := by
    rw [show (6 : ℝ) = ↑(6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc
      Real.exp 1 ^ 6 ≤ (3 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
      _ ≤ _ := by norm_num
  have hm := Real.log_div_self_rpow_antitoneOn (by norm_num : (0 : ℝ) < 1 / 6)
  have hm' : Real.log x / x ^ (1 / 6 : ℝ) ≤ Real.log 1024 / (1024 : ℝ) ^ (1 / 6 : ℝ) :=
    hm (by norm_num; exact he) (by norm_num; exact he.trans hx) hx
  have hpow (y : ℝ) (hy : 1 ≤ y) : (Real.log y / y ^ (1 / 6 : ℝ)) ^ 3 =
      Real.log y ^ 3 / Real.sqrt y := by
    have hh : (y ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ y), Real.sqrt_eq_rpow]
      norm_num
    rw [div_pow, hh]
  have hL := Real.log_nonneg (show 1 ≤ x by linarith)
  have hmul := pow_le_pow_left₀ (div_nonneg hL (Real.rpow_nonneg (by linarith : 0 ≤ x) _)) hm' 3
  rw [hpow x (by linarith), hpow 1024 (by norm_num)] at hmul
  have hlog : Real.log (1024 : ℝ) ≤ 7 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hcube := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1024)) hlog 3
  have hroot : Real.sqrt (1024 : ℝ) = 32 := by norm_num
  rw [hroot] at hmul
  rw [show 8 * Real.pi * Real.sqrt x = Real.sqrt x * (8 * Real.pi) by ring, ← div_div]
  apply (div_le_iff₀ (by positivity : 0 < 8 * Real.pi)).2
  nlinarith [Real.pi_gt_three]

/-- Page 14, the integrated error budget at the alternate cutoff. -/
private theorem theta_integral_budget :
    Audit377.errorPrimitive 1024 / (8 * Real.pi) ≤ 2 := by
  have hlog : Real.log (1024 : ℝ) ≤ 7 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hL := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1024)
  have hsq := pow_le_pow_left₀ hL hlog 2
  have hcube := pow_le_pow_left₀ hL hlog 3
  unfold Audit377.errorPrimitive
  rw [show Real.sqrt (1024 : ℝ) = 32 by norm_num, div_div]
  apply (div_le_iff₀ (by positivity : 0 < 32 * (8 * Real.pi))).2
  linarith [Real.pi_gt_three]

/-- Page 14, the real logarithm at the finite cutoff. -/
private theorem cutoff_log_square :
    (24 : ℝ) ≤ Real.log (1024 : ℝ) ^ 2 / 2 := by
  have hlog : (6.931 : ℝ) ≤ Real.log (1024 : ℝ) := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6.931) hlog 2]


/-- Page 14, Abel summation for the prime logarithm weights above 1024,
with the earlier primes collected in the finite head. -/
private theorem theta_abel_split (x : ℝ) (hx : 1024 ≤ x) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) ^ 2 / p) =
      (∑ p ∈ (Finset.Icc 1 1024).filter Nat.Prime, Real.log (p : ℝ) ^ 2 / p) +
      Real.log x / x * Chebyshev.theta x - Real.log 1024 / 1024 * Chebyshev.theta 1024 +
      ∫ y in Set.Ioc 1024 x, ((Real.log y - 1) / y ^ 2) * Chebyshev.theta y := by
  classical
  let c := fun n : ℕ => if n.Prime then Real.log n else 0
  let f := fun y : ℝ => Real.log y / y
  let w := fun y : ℝ => (Real.log y - 1) / y ^ 2
  have hct (y : ℝ) : (∑ p ∈ Finset.Icc 0 ⌊y⌋₊, c p) = Chebyshev.theta y := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt f (-w y) y := by
    have h := (Real.hasDerivAt_log hy.ne').div (hasDerivAt_id y) hy.ne'
    simp only [id_eq, mul_one, inv_mul_cancel₀ hy.ne'] at h
    convert h using 1
    · funext z
      rfl
    · dsimp [w]
      ring
  have hw : ContinuousOn w (Set.Icc 1024 x) := by
    have hlog : ContinuousOn Real.log (Set.Icc 1024 x) := Real.continuousOn_log.mono (by
      intro y hy
      exact ne_of_gt (by linarith [hy.1] : 0 < y))
    apply (hlog.sub continuousOn_const).div (continuousOn_id.pow 2)
    intro y hy
    change y ^ 2 ≠ 0
    exact pow_ne_zero 2 (ne_of_gt (by linarith [hy.1] : 0 < y))
  have hIntD : IntegrableOn (deriv f) (Set.Icc 1024 x) := by
    refine (hw.neg.integrableOn_compact isCompact_Icc).congr_fun ?_ measurableSet_Icc
    intro y hy
    exact (hd y (by linarith [hy.1])).deriv.symm
  have hmain := sum_mul_eq_sub_sub_integral_mul (c := c) (f := f)
    (by norm_num : (0 : ℝ) ≤ 1024) hx
    (fun y hy => (hd y (by linarith [hy.1])).differentiableAt) hIntD
  have hI : (∫ y in Set.Ioc 1024 x, deriv f y * ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, c k) =
      -(∫ y in Set.Ioc 1024 x, w y * Chebyshev.theta y) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    dsimp only
    rw [(hd y (by linarith [hy.1])).deriv, hct, neg_mul]
  rw [hct, hct, hI, show ⌊(1024 : ℝ)⌋₊ = 1024 by norm_num] at hmain
  have ht : 1024 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hdisj : Disjoint (Finset.Icc 1 1024) (Finset.Ioc 1024 ⌊x⌋₊) := by
    rw [Finset.disjoint_left]
    intro p ha hb
    exact (not_lt_of_ge (Finset.mem_Icc.mp ha).2) (Finset.mem_Ioc.mp hb).1
  have hsplit : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 1024 ∪ Finset.Ioc 1024 ⌊x⌋₊ := by
    ext p
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    omega
  have hterms (A : Finset ℕ) : (∑ p ∈ A.filter Nat.Prime, Real.log (p : ℝ) ^ 2 / p) =
      ∑ p ∈ A, f p * c p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> simp [f, c, hp]
    ring
  rw [hterms, hsplit, Finset.sum_union hdisj, ← hterms]
  rw [hmain]
  dsimp [f, w]
  ring


/-- Page 14, the prime square sum from one-sided Schoenfeld theta bound.
The cutoff 1024 keeps the finite head and the analytic error within the target budget. -/
theorem prime_square_sum_of_theta_upper (x : ℝ) (hx : 10 ^ 13 ≤ x)
    (hθ : ∀ y : ℝ, 1024 ≤ y →
      Chebyshev.theta y - y ≤ Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi))
    (hCut : Real.log 1024 - 1 / 2 ≤ Real.log 1024 / 1024 * Chebyshev.theta 1024) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) ^ 2 / p) ≤
      Real.log x ^ 2 / 2 + 3.5402 := by
  have hxA : (1024 : ℝ) ≤ x := (by norm_num : (1024 : ℝ) ≤ 10 ^ 13).trans hx
  let w := fun y : ℝ => (Real.log y - 1) / y ^ 2
  let b := fun y : ℝ => (Real.log y - 1) / y
  let e := fun y : ℝ => (Real.log y - 1) * Real.log y ^ 2 / (y * Real.sqrt y) / (8 * Real.pi)
  let E := fun y : ℝ => Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi)
  have hLog (y : ℝ) (hy : 1024 ≤ y) : 1 ≤ Real.log y := by
    have hlog := Real.log_le_log (x := (3 : ℝ)) (by norm_num) (show 3 ≤ y by linarith)
    linarith [Real.log_three_gt_d9]
  have hx0 : 0 < x := by linarith
  have hEnd : Real.log x / x * Chebyshev.theta x ≤ Real.log x + 1 / 2 := by
    have hn : 0 ≤ Real.log x / x := div_nonneg (by linarith [hLog x hxA]) hx0.le
    have he : Real.log x / x * E x = Real.log x ^ 3 / (8 * Real.pi * Real.sqrt x) := by
      dsimp [E]
      field_simp [hx0.ne', (Real.sqrt_pos.2 hx0).ne', Real.pi_ne_zero]
      rw [Real.sq_sqrt hx0.le]
    have hf : Real.log x / x * x = Real.log x := by field_simp
    have h := mul_le_mul_of_nonneg_left (show Chebyshev.theta x - x ≤ E x from hθ x hxA) hn
    rw [mul_sub, he, hf] at h
    linarith [theta_boundary_le x hxA]
  have hContW : ContinuousOn w (Set.Icc 1024 x) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hl := Real.continuousAt_log hy0.ne'
    exact ((hl.sub continuousAt_const).div (continuousAt_id.pow 2)
      (pow_ne_zero 2 hy0.ne')).continuousWithinAt
  have hContB : ContinuousOn b (Set.Icc 1024 x) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hl := Real.continuousAt_log hy0.ne'
    exact ((hl.sub continuousAt_const).div continuousAt_id hy0.ne').continuousWithinAt
  have hContE : ContinuousOn e (Set.Icc 1024 x) := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hl := Real.continuousAt_log hy0.ne'
    have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.2 hy0).ne'
    exact (((hl.sub continuousAt_const).mul (hl.pow 2)).div
      (continuousAt_id.mul Real.continuous_sqrt.continuousAt) (mul_ne_zero hy0.ne' hs)
      |>.div_const (8 * Real.pi)).continuousWithinAt
  have hIntW := hContW.integrableOn_compact (μ := volume) isCompact_Icc
  have hIntB := hContB.integrableOn_compact (μ := volume) isCompact_Icc
  have hIntE := hContE.integrableOn_compact (μ := volume) isCompact_Icc
  have hIntTheta : IntegrableOn (fun y => w y * Chebyshev.theta y) (Set.Icc 1024 x) := by
    simp_rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
    exact integrableOn_mul_sum_Icc (fun n => if n.Prime then Real.log n else 0)
      (by norm_num : (0 : ℝ) ≤ 1024) hIntW
  have hPoint (y : ℝ) (hy : y ∈ Set.Ioc 1024 x) : w y * Chebyshev.theta y ≤ b y + e y := by
    have hyA : (1024 : ℝ) ≤ y := hy.1.le
    have hy0 : 0 < y := by linarith
    have hw : 0 ≤ w y := div_nonneg (sub_nonneg.mpr (hLog y hyA)) (by positivity)
    have h := hθ y hyA
    have hb : w y * y = b y := by
      dsimp [w, b]
      field_simp
    have he : w y * E y = e y := by
      dsimp [w, E, e]
      field_simp [hy0.ne', (Real.sqrt_pos.2 hy0).ne', Real.pi_ne_zero]
      rw [Real.sq_sqrt hy0.le]
    have hm := mul_le_mul_of_nonneg_left (show Chebyshev.theta y - y ≤ E y from h) hw
    rw [mul_sub, hb, he] at hm
    linarith
  have hIntB' := hIntB.mono_set Set.Ioc_subset_Icc_self
  have hIntE' := hIntE.mono_set Set.Ioc_subset_Icc_self
  have hIntTheta' := hIntTheta.mono_set Set.Ioc_subset_Icc_self
  have hIntBound : (∫ y in Set.Ioc 1024 x, w y * Chebyshev.theta y) ≤
      (∫ y in Set.Ioc 1024 x, b y) + ∫ y in Set.Ioc 1024 x, e y := by
    rw [← integral_add hIntB' hIntE']
    exact setIntegral_mono_on hIntTheta' (hIntB'.add hIntE') measurableSet_Ioc hPoint
  have hB : (∫ y in Set.Ioc 1024 x, b y) =
      (Real.log x ^ 2 / 2 - Real.log x) - (Real.log 1024 ^ 2 / 2 - Real.log 1024) := by
    rw [← intervalIntegral.integral_of_le hxA]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [Set.uIcc_of_le hxA]
      intro y hy
      have hy0 : 0 < y := by linarith [hy.1]
      have hl := Real.hasDerivAt_log hy0.ne'
      convert ((hl.pow 2).div_const 2).sub hl using 1
      dsimp [b]
      ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hxA).2 hIntB
  have hE : (∫ y in Set.Ioc 1024 x, e y) ≤ 2 := by
    have he : (∫ y in Set.Ioc 1024 x, e y) =
        -Audit377.errorPrimitive x / (8 * Real.pi) +
          Audit377.errorPrimitive 1024 / (8 * Real.pi) := by
      rw [← intervalIntegral.integral_of_le hxA]
      convert intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => -Audit377.errorPrimitive y / (8 * Real.pi)) (fun y hy => ?_)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hxA).2 hIntE) using 1
      · ring
      · rw [Set.uIcc_of_le hxA] at hy
        have hd := (Audit377.errorPrimitive_hasDerivAt y (by linarith [hy.1])).neg.div_const
          (8 * Real.pi)
        simpa only [Pi.neg_apply, neg_neg, e] using hd
    rw [he]
    have hP : 0 ≤ Audit377.errorPrimitive x := by
      have hL : 0 ≤ Real.log x := by linarith [hLog x hxA]
      unfold Audit377.errorPrimitive
      positivity
    rw [neg_div]
    exact (add_le_add (neg_nonpos.mpr (div_nonneg hP (by positivity))) theta_integral_budget).trans
      (by norm_num)
  rw [theta_abel_split x hxA]
  change _ + _ - _ + (∫ y in Set.Ioc 1024 x, w y * Chebyshev.theta y) ≤ _
  rw [hB] at hIntBound
  linarith only [hIntBound, hE, hEnd, hCut,
    cutoff_log_square, prime_head_le]

/-- Page 14, the prime square sum from the absolute Schoenfeld theta bound. -/
theorem prime_square_sum_of_theta (x : ℝ) (hx : 10 ^ 13 ≤ x)
    (hθ : ∀ y : ℝ, 1024 ≤ y →
      |Chebyshev.theta y - y| ≤ Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi)) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) ^ 2 / p) ≤
      Real.log x ^ 2 / 2 + 3.5402 := by
  apply prime_square_sum_of_theta_upper x hx
  · intro y hy
    exact (le_abs_self _).trans (hθ y hy)
  · have h := (abs_le.mp (hθ 1024 le_rfl)).1
    have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1024)
    have hm := mul_le_mul_of_nonneg_left h
      (show 0 ≤ Real.log 1024 / 1024 by positivity)
    have hs : Real.sqrt (1024 : ℝ) = 32 := by norm_num
    have he : Real.log 1024 / 1024 *
        (Real.sqrt 1024 * Real.log 1024 ^ 2 / (8 * Real.pi)) =
        Real.log 1024 ^ 3 / (8 * Real.pi * Real.sqrt 1024) := by
      rw [hs]
      ring
    rw [mul_neg, mul_sub, he] at hm
    have hscalar : Real.log 1024 / 1024 * 1024 = Real.log 1024 := by ring
    rw [hscalar] at hm
    linarith [theta_boundary_le 1024 le_rfl]

#print axioms primeHeadUpper
#print axioms primeHeadAccum
#print axioms primeHeadAccum_eq
#print axioms prime_head_le
#print axioms theta_boundary_le
#print axioms theta_integral_budget
#print axioms cutoff_log_square
#print axioms theta_abel_split

end LeanLab.ChirreHagen2025.AppendixThetaBound
