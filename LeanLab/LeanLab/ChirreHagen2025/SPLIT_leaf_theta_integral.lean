import LeanLab.ChirreHagen2025.DecompJ611

/-!
Split of the prime-sum logarithmic bound into small leaves.
Route: Abel summation cut off at 6 on the primes 2, 3 and 5; one-sided
theta-envelope for the upper endpoint and for the integrand; elementary
antiderivative identities; one improper tail estimate; one scalar check.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.DecompJ611

open Real ArithmeticFunction

/-- Private helper: Abel summation for the prime logarithm weights above 6. -/
private theorem theta_abel_split_six_z9v4q (x : ℝ) (hx : 6 ≤ x) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) ^ 2 / p) =
      (∑ p ∈ (Finset.Icc 1 6).filter Nat.Prime, Real.log (p : ℝ) ^ 2 / p) +
      Real.log x / x * Chebyshev.theta x - Real.log 6 / 6 * Chebyshev.theta 6 +
      ∫ y in Set.Ioc 6 x, ((Real.log y - 1) / y ^ 2) * Chebyshev.theta y := by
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
  have hw : ContinuousOn w (Set.Icc 6 x) := by
    have hlog : ContinuousOn Real.log (Set.Icc 6 x) := Real.continuousOn_log.mono (by
      intro y hy
      exact ne_of_gt (by linarith [hy.1] : 0 < y))
    apply (hlog.sub continuousOn_const).div (continuousOn_id.pow 2)
    intro y hy
    change y ^ 2 ≠ 0
    exact pow_ne_zero 2 (ne_of_gt (by linarith [hy.1] : 0 < y))
  have hIntD : MeasureTheory.IntegrableOn (deriv f) (Set.Icc 6 x) := by
    refine (hw.neg.integrableOn_compact isCompact_Icc).congr_fun ?_ measurableSet_Icc
    intro y hy
    exact (hd y (by linarith [hy.1])).deriv.symm
  have hmain := sum_mul_eq_sub_sub_integral_mul (c := c) (f := f)
    (by norm_num : (0 : ℝ) ≤ 6) hx
    (fun y hy => (hd y (by linarith [hy.1])).differentiableAt) hIntD
  have hI : (∫ y in Set.Ioc 6 x, deriv f y * ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, c k) =
      -(∫ y in Set.Ioc 6 x, w y * Chebyshev.theta y) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    dsimp only
    rw [(hd y (by linarith [hy.1])).deriv, hct, neg_mul]
  rw [hct, hct, hI, show ⌊(6 : ℝ)⌋₊ = 6 by norm_num] at hmain
  have ht : 6 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hdisj : Disjoint (Finset.Icc 1 6) (Finset.Ioc 6 ⌊x⌋₊) := by
    rw [Finset.disjoint_left]
    intro p ha hb
    exact (not_lt_of_ge (Finset.mem_Icc.mp ha).2) (Finset.mem_Ioc.mp hb).1
  have hsplit : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 6 ∪ Finset.Ioc 6 ⌊x⌋₊ := by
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

/-- LEAF. Abel summation cut off at 6: the prime sum equals the elementary
parts for p = 2, 3 and 5, plus the upper boundary term, minus the cutoff
correction, plus one finite integral of theta over [6, x]. One identity. -/
theorem leaf_theta_integral_six_abel_identity (x : ℝ) (hx : 6 ≤ x) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊x⌋₊), Real.log (p : ℝ) ^ 2 / (p : ℝ)) =
      Real.log 2 ^ 2 / 2 + Real.log 3 ^ 2 / 3 + Real.log 5 ^ 2 / 5 +
        Chebyshev.theta x * (Real.log x / x) -
        (Real.log 2 + Real.log 3 + Real.log 5) * (Real.log 6 / 6) +
        ∫ t in (6 : ℝ)..x, Chebyshev.theta t * (Real.log t - 1) / t ^ 2 := by
  have h := theta_abel_split_six_z9v4q x hx
  have htheta6 : Chebyshev.theta (6 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [Chebyshev.theta_eq_sum_Icc]
    have hset : (Finset.Icc 0 ⌊(6 : ℝ)⌋₊).filter Nat.Prime = {2, 3, 5} := by
      norm_num
      decide
    rw [hset]
    simp [Finset.sum_insert, Finset.sum_singleton]
    ring
  have hsum6 : (∑ p ∈ (Finset.Icc 1 6).filter Nat.Prime,
      Real.log (p : ℝ) ^ 2 / (p : ℝ)) =
      Real.log 2 ^ 2 / 2 + Real.log 3 ^ 2 / 3 + Real.log 5 ^ 2 / 5 := by
    have hset : (Finset.Icc 1 6).filter Nat.Prime = {2, 3, 5} := by decide
    rw [hset]
    simp [Finset.sum_insert, Finset.sum_singleton]
    ring
  rw [← intervalIntegral.integral_of_le hx] at h
  rw [h, hsum6, htheta6]
  have hinter : (∫ y in (6 : ℝ)..x, ((Real.log y - 1) / y ^ 2) * Chebyshev.theta y) =
      (∫ t in (6 : ℝ)..x, Chebyshev.theta t * (Real.log t - 1) / t ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  rw [hinter]
  ring

/-- LEAF. One-sided theta-envelope: for y ≥ 6, under RH, theta y is at most
y plus the explicit square-root term. The analytic input for the upper
endpoint and for the integrand comparison. One inequality. -/
theorem leaf_theta_integral_six_envelope (y : ℝ) (hy : 6 ≤ y) (hRH : RiemannHypothesis) :
    Chebyshev.theta y ≤ y + Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi) := sorry

/-- LEAF. Boundary term at the upper endpoint: multiply the envelope by
log x / x ≥ 0, valid for x ≥ 10 ^ 13. One estimate. -/
theorem leaf_theta_integral_six_boundary (x : ℝ) (hx : 10 ^ 13 ≤ x) (hRH : RiemannHypothesis) :
    Chebyshev.theta x * (Real.log x / x) ≤
      Real.log x + Real.log x ^ 3 / (8 * Real.pi * Real.sqrt x) := sorry

/-- LEAF. Integrand comparison: on [6, x] the factor (log t - 1) / t ^ 2 is
nonnegative, so the theta integrand is dominated by the envelope integrand.
One inequality. -/
theorem leaf_theta_integral_six_integral_le (x : ℝ) (hx : 6 ≤ x) (hRH : RiemannHypothesis) :
    ∫ t in (6 : ℝ)..x, Chebyshev.theta t * (Real.log t - 1) / t ^ 2 ≤
      (∫ t in (6 : ℝ)..x, (Real.log t - 1) / t) +
        ∫ t in (6 : ℝ)..x, Real.sqrt t * Real.log t ^ 2 * (Real.log t - 1) / (8 * Real.pi * t ^ 2) := sorry

/-- Private helper: antiderivative for (log t - 1) / t. -/
private theorem base_integral_aux_z9v4q (x : ℝ) (hx : 6 ≤ x) :
    (∫ t in (6 : ℝ)..x, (Real.log t - 1) / t) =
      (Real.log x ^ 2 - Real.log 6 ^ 2) / 2 - (Real.log x - Real.log 6) := by
  let F : ℝ → ℝ := fun t => Real.log t ^ 2 / 2 - Real.log t
  have hderiv : ∀ t ∈ Set.uIcc (6 : ℝ) x, HasDerivAt F ((Real.log t - 1) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hl := Real.hasDerivAt_log ht0.ne'
    have h := ((hl.pow 2).div_const 2).sub hl
    dsimp [F]
    convert h using 1
    field_simp [ht0.ne']
    ring
  have hcont : ContinuousOn (fun t : ℝ => (Real.log t - 1) / t) (Set.uIcc 6 x) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hl : ContinuousAt Real.log t := Real.continuousAt_log ht0.ne'
    exact ((hl.sub continuousAt_const).div continuousAt_id ht0.ne').continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => (Real.log t - 1) / t)
      MeasureTheory.volume 6 x := hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  ring

/-- LEAF. Elementary antiderivative: (log t - 1) / t integrates on [6, x] to
(log²x - log²6) / 2 - (log x - log 6). One identity. -/
theorem leaf_theta_integral_six_base_integral (x : ℝ) (hx : 6 ≤ x) :
    ∫ t in (6 : ℝ)..x, (Real.log t - 1) / t =
      (Real.log x ^ 2 - Real.log 6 ^ 2) / 2 - (Real.log x - Real.log 6) :=
  base_integral_aux_z9v4q x hx

/-- Private helper: tail antiderivative and its endpoint bound. -/
private theorem tail_aux_z9v4q (x : ℝ) (hx : 6 ≤ x) :
    (∫ t in (6 : ℝ)..x, Real.sqrt t * Real.log t ^ 2 * (Real.log t - 1) / (8 * Real.pi * t ^ 2)) ≤
      3.175 := by
  let E : ℝ → ℝ := fun y =>
    (2 * Real.log y ^ 3 + 10 * Real.log y ^ 2 + 40 * Real.log y + 80) / Real.sqrt y
  let F : ℝ → ℝ := fun y => -E y / (8 * Real.pi)
  let g : ℝ → ℝ := fun t =>
    Real.sqrt t * Real.log t ^ 2 * (Real.log t - 1) / (8 * Real.pi * t ^ 2)
  have hEd : ∀ t : ℝ, 0 < t →
      HasDerivAt E (-((Real.log t - 1) * Real.log t ^ 2 / (t * Real.sqrt t))) t := by
    intro t ht0
    have hl := Real.hasDerivAt_log ht0.ne'
    have hs := Real.hasDerivAt_sqrt ht0.ne'
    have hp := (((hl.pow 3).const_mul 2).add ((hl.pow 2).const_mul 10)).add
      ((hl.const_mul 40).add_const 80)
    have h := hp.div hs (Real.sqrt_ne_zero'.mpr ht0)
    convert h using 1
    · ext y
      simp only [E, Pi.add_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · simp only [Pi.add_apply, Pi.div_apply, Pi.pow_apply,
        Nat.reduceSub, Nat.cast_ofNat, pow_one]
      have hr : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      field_simp
      rw [Real.sq_sqrt ht0.le]
      ring
  have hderiv : ∀ t ∈ Set.uIcc (6 : ℝ) x, HasDerivAt F (g t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hd := (hEd t ht0).neg.div_const (8 * Real.pi)
    dsimp [F]
    convert hd using 1
    dsimp [g]
    have hr : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    field_simp [ht0.ne', hr, Real.pi_ne_zero]
    rw [Real.sq_sqrt ht0.le]
    ring
  have hcont : ContinuousOn g (Set.uIcc 6 x) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hl : ContinuousAt Real.log t := Real.continuousAt_log ht0.ne'
    have hs : ContinuousAt Real.sqrt t := Real.continuous_sqrt.continuousAt
    have hden : ContinuousAt (fun t : ℝ => 8 * Real.pi * t ^ 2) t :=
      continuousAt_const.mul (continuousAt_id.pow 2)
    have hne : (8 * Real.pi * t ^ 2) ≠ 0 := by
      apply mul_ne_zero (by positivity)
      exact pow_ne_zero 2 ht0.ne'
    exact (((hs.mul (hl.pow 2)).mul (hl.sub continuousAt_const)).div hden hne).continuousWithinAt
  have hint : IntervalIntegrable g MeasureTheory.volume 6 x := hcont.intervalIntegrable
  have hInteq : (∫ t in (6 : ℝ)..x, g t) =
      -E x / (8 * Real.pi) - (-E 6 / (8 * Real.pi)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hnonneg : 0 ≤ E x := by
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ 6 by norm_num])
    dsimp [E]
    positivity
  have hE6 : E 6 / (8 * Real.pi) ≤ 3.175 := by
    have h6lo : (1.791 : ℝ) ≤ Real.log 6 := by
      have he6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
    have h6hi : Real.log 6 ≤ (1.793 : ℝ) := by
      have he6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
    have hsq6 := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log 6) h6hi 2
    have hcu6 := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log 6) h6hi 3
    have hq : 2 * Real.log 6 ^ 3 + 10 * Real.log 6 ^ 2 + 40 * Real.log 6 + 80 ≤
        (195.397 : ℝ) := by nlinarith
    have hs : (2.449 : ℝ) ≤ Real.sqrt 6 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hd : (8 * 3.1415 * 2.449 : ℝ) ≤ Real.sqrt 6 * (8 * Real.pi) := by
      have h := mul_le_mul hs Real.pi_gt_d4.le (by norm_num : (0 : ℝ) ≤ 3.1415)
        (Real.sqrt_nonneg 6)
      nlinarith
    dsimp [E]
    rw [div_div]
    apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 6 * (8 * Real.pi))).mpr
    nlinarith
  rw [hInteq]
  have hxterm : -E x / (8 * Real.pi) ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg hnonneg (by positivity))
  have hrew : -E x / (8 * Real.pi) - (-E 6 / (8 * Real.pi)) =
      -E x / (8 * Real.pi) + E 6 / (8 * Real.pi) := by ring
  rw [hrew]
  exact add_le_add hxterm hE6 |>.trans (by norm_num)

/-- LEAF. Improper tail: the envelope integrand over [6, x] is at most the
improper integral over [6, ∞), which evaluates to under 3.175. One estimate. -/
theorem leaf_theta_integral_six_tail (x : ℝ) (hx : 6 ≤ x) :
    ∫ t in (6 : ℝ)..x, Real.sqrt t * Real.log t ^ 2 * (Real.log t - 1) / (8 * Real.pi * t ^ 2) ≤
      3.175 :=
  tail_aux_z9v4q x hx

/-- LEAF. Scalar constant: the cutoff-6 elementary constant together with
3.175 and 1 / 1000 is at most 3.5402. One numerical inequality. -/
theorem leaf_theta_integral_six_scalar :
    Real.log 2 ^ 2 / 2 + Real.log 3 ^ 2 / 3 + Real.log 5 ^ 2 / 5 -
        (Real.log 2 + Real.log 3 + Real.log 5) * (Real.log 6 / 6) + Real.log 6 -
        Real.log 6 ^ 2 / 2 + 3.175 + 1 / 1000 ≤ 3.5402 := by
  have h2lo : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2hi : Real.log 2 ≤ (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  have h3lo : (1.098 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have h3hi : Real.log 3 ≤ (1.099 : ℝ) := by linarith [Real.log_three_lt_d9]
  have he5 : Real.log (5 : ℝ) = 2 * Real.log 2 + Real.log (5 / 4 : ℝ) := by
    rw [show (5 : ℝ) = (2 : ℝ) ^ 2 * (5 / 4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h5lo : (1.586 : ℝ) ≤ Real.log 5 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    norm_num at h
    linarith
  have h5hi : Real.log 5 ≤ (1.638 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    norm_num at h
    linarith
  have he6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h6lo : (1.791 : ℝ) ≤ Real.log 6 := by linarith
  have h6hi : Real.log 6 ≤ (1.793 : ℝ) := by linarith
  have h22 := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log 2) h2hi 2
  have h33 := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log 3) h3hi 2
  have h55 := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log 5) h5hi 2
  have h66 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.791) h6lo 2
  have hm : (1.791 * (0.693 + 1.098 + 1.586) : ℝ) ≤
      Real.log 6 * (Real.log 2 + Real.log 3 + Real.log 5) :=
    mul_le_mul h6lo (by linarith) (by norm_num) (by linarith)
  nlinarith

/-- Private helper: decay of the boundary overshoot beyond 10 ^ 13. -/
private theorem boundary_decay_aux_z9v4q (x : ℝ) (hx : 10 ^ 13 ≤ x) :
    Real.log x ^ 3 / (8 * Real.pi * Real.sqrt x) ≤ 1 / 1000 := by
  have hx0 : 0 < x := by
    have : (0 : ℝ) < 10 ^ 13 := by norm_num
    linarith
  have hx1 : (1 : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ 10 ^ 13 := by norm_num
    linarith
  have hexp13 : Real.exp 6 ≤ (10 : ℝ) ^ 13 := by
    have h1 : Real.exp 6 ≤ (3 : ℝ) ^ 6 := by
      rw [show (6 : ℝ) = ↑(6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc
        Real.exp 1 ^ 6 ≤ (3 : ℝ) ^ 6 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
        _ = _ := rfl
    have h13 : (3 : ℝ) ^ 6 ≤ (10 : ℝ) ^ 13 := by norm_num
    exact h1.trans h13
  have hexp6 : Real.exp 6 ≤ x := hexp13.trans hx
  have hm := Real.log_div_self_rpow_antitoneOn (by norm_num : (0 : ℝ) < 1 / 6)
  have hinv : (1 / 6 : ℝ)⁻¹ = 6 := by norm_num
  have hmem13 : (10 ^ 13 : ℝ) ∈ Set.Ici (Real.exp ((1 / 6 : ℝ)⁻¹)) := by
    show Real.exp ((1 / 6 : ℝ)⁻¹) ≤ 10 ^ 13
    rw [hinv]
    exact hexp13
  have hmemx : x ∈ Set.Ici (Real.exp ((1 / 6 : ℝ)⁻¹)) := by
    show Real.exp ((1 / 6 : ℝ)⁻¹) ≤ x
    rw [hinv]
    exact hexp6
  have hanti := hm hmem13 hmemx hx
  have hpow : ∀ y : ℝ, 1 ≤ y → (Real.log y / y ^ (1 / 6 : ℝ)) ^ 3 =
      Real.log y ^ 3 / Real.sqrt y := by
    intro y hy
    have hh : (y ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ y), Real.sqrt_eq_rpow]
      norm_num
    rw [div_pow, hh]
  have hLx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hmul := pow_le_pow_left₀
    (div_nonneg hLx (Real.rpow_nonneg hx0.le (1 / 6 : ℝ))) hanti 3
  rw [hpow x hx1, hpow (10 ^ 13 : ℝ) (by norm_num)] at hmul
  have hlog : Real.log ((10 : ℝ) ^ 13) ≤ 30 := by
    have h10 : Real.log (10 : ℝ) ≤ 2.304 := by
      rw [Real.log_ten_eq]
      linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    calc
      Real.log ((10 : ℝ) ^ 13) = 13 * Real.log (10 : ℝ) := by
        rw [Real.log_pow]
        norm_num
      _ ≤ 13 * 2.304 := mul_le_mul_of_nonneg_left h10 (by norm_num)
      _ ≤ 30 := by norm_num
  have hcube : Real.log ((10 : ℝ) ^ 13) ^ 3 ≤ 27000 := by
    have hL0 : 0 ≤ Real.log ((10 : ℝ) ^ 13) := Real.log_nonneg (by norm_num)
    calc
      Real.log ((10 : ℝ) ^ 13) ^ 3 ≤ 30 ^ 3 := pow_le_pow_left₀ hL0 hlog 3
      _ = 27000 := by norm_num
  have hsqrt13 : (3 * 10 ^ 6 : ℝ) ≤ Real.sqrt ((10 : ℝ) ^ 13) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hsqrtx : (3 * 10 ^ 6 : ℝ) ≤ Real.sqrt x :=
    hsqrt13.trans (Real.sqrt_le_sqrt hx)
  have hratio : Real.log x ^ 3 / Real.sqrt x ≤ 27000 / (3 * 10 ^ 6) := by
    calc
      Real.log x ^ 3 / Real.sqrt x ≤
          Real.log ((10 : ℝ) ^ 13) ^ 3 / Real.sqrt ((10 : ℝ) ^ 13) := hmul
      _ ≤ 27000 / (3 * 10 ^ 6) := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt ((10 : ℝ) ^ 13))
          (by norm_num : (0 : ℝ) < 3 * 10 ^ 6)]
        have h1 : Real.log ((10 : ℝ) ^ 13) ^ 3 * (3 * 10 ^ 6) ≤
            27000 * (3 * 10 ^ 6) := mul_le_mul_of_nonneg_right hcube (by norm_num)
        have h2 : 27000 * (3 * 10 ^ 6) ≤ 27000 * Real.sqrt ((10 : ℝ) ^ 13) :=
          mul_le_mul_of_nonneg_left hsqrt13 (by norm_num)
        linarith
  have hdenpos : (0 : ℝ) < 8 * Real.pi := by positivity
  have hden8pi : (0 : ℝ) < 8 * Real.pi := hdenpos
  have hfinal : (27000 / (3 * 10 ^ 6) : ℝ) / (8 * Real.pi) ≤ 1 / 1000 := by
    rw [div_le_iff₀ hden8pi]
    have h1 : (27000 / (3 * 10 ^ 6) : ℝ) = 9 / 1000 := by norm_num
    have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    rw [h1]
    nlinarith
  have hrewrite : Real.log x ^ 3 / (8 * Real.pi * Real.sqrt x) =
      (Real.log x ^ 3 / Real.sqrt x) / (8 * Real.pi) := by
    field_simp [(Real.sqrt_pos.mpr hx0).ne', Real.pi_ne_zero]
  rw [hrewrite]
  calc
    (Real.log x ^ 3 / Real.sqrt x) / (8 * Real.pi)
        ≤ (27000 / (3 * 10 ^ 6) : ℝ) / (8 * Real.pi) :=
      div_le_div_of_nonneg_right hratio hden8pi.le
    _ ≤ 1 / 1000 := hfinal

/-- LEAF. Boundary decay: for x ≥ 10 ^ 13 the boundary overshoot
log x ^ 3 / (8 π √x) is at most 1 / 1000. One estimate. -/
theorem leaf_theta_integral_six_boundary_decay (x : ℝ) (hx : 10 ^ 13 ≤ x) :
    Real.log x ^ 3 / (8 * Real.pi * Real.sqrt x) ≤ 1 / 1000 :=
  boundary_decay_aux_z9v4q x hx

/-- Split of the prime-sum bound: proved from the leaves above with no sorry. -/
theorem leaf_theta_integral_split (x : ℝ) (hx : 10 ^ 13 ≤ x) (hRH : RiemannHypothesis) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊x⌋₊), Real.log (p : ℝ) ^ 2 / (p : ℝ)) ≤
      Real.log x ^ 2 / 2 + 3.5402 := by
  have h6x : (6 : ℝ) ≤ x := by linarith
  have h1 := leaf_theta_integral_six_abel_identity x h6x
  have h3 := leaf_theta_integral_six_boundary x hx hRH
  have h4 := leaf_theta_integral_six_integral_le x h6x hRH
  have h5 := leaf_theta_integral_six_base_integral x h6x
  have h6 := leaf_theta_integral_six_tail x h6x
  have h7 := leaf_theta_integral_six_scalar
  have h8 := leaf_theta_integral_six_boundary_decay x hx
  rw [h1]
  linarith [h3, h4, h5, h6, h7, h8]
end LeanLab.ChirreHagen2025.DecompJ611
