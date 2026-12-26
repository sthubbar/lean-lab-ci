/-
Split of the bare multi denominator fourth moment step on the minor arcs.

The bare coefficient is a square, so separating the von Mangoldt weight into its
prime part and the remaining higher prime power part turns the coefficient into a
sum of two pieces. The squared modulus of that sum costs a factor two, which the
assembly pays, and the second moment of the family is then bounded by

  twice the second moment of the prime restricted family, plus
  twice the second moment of the defect where the prime part is removed.

The second piece is smaller by a square root of X, so it fits the second term of
the printed power budget with the fifth logarithm power; that is one leaf. The
prime restricted family is the genuine open obligation and is the other leaf.
Both leaves are open, the assembly is complete, and nothing here is assumed.
-/
import LeanLab.BhowmikGrimmelt2026.Decomp451a
import LeanLab.BhowmikGrimmelt2026.LEAF_feed1122_prime_minor_multi_451
import LeanLab.BhowmikGrimmelt2026.PrimePowerMinor451
import LeanLab.BhowmikGrimmelt2026.Convolution

namespace LeanLab.BhowmikGrimmelt2026

open MeasureTheory ArithmeticFunction

attribute [local instance] Classical.propDecidable

/-! ## The two open pieces -/

/-- LEAF. Prime restricted family on the range where the minor scale is at least two.
For admissible phi and fixed theta strictly between zero and one half, one
nonnegative constant bounds the sum over the cutoff N of the squared modulus of
the minor arc coefficient of the squared prime restricted smoothed sum, by the
constant times the inverse scale budget, X cubed and the fifth power of log X,
for every X at least two with X to the theta at least two. The higher prime
powers are removed from this coefficient, which is what separates this step from
the sealed statement. -/
theorem prime_minor_multi_451 {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → 2 ≤ (X : ℝ) ^ ϑ →
      ∑ N ∈ Finset.Icc 1 X,
        ‖∫ α in (0 : ℝ)..1,
          if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
            (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
              ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2 *
              ee (-(N * α))‖ ^ 2 ≤
        C * (((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) *
          (X : ℝ) ^ 3 * Real.log X ^ 5 :=
  prime_minor_multi_451_from_leaves hϕ ϑ hϑ hϑ'

/-- The phase factor has modulus one. -/
private lemma norm_ee_t12567 (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  rw [Complex.norm_exp]
  simp

/-- The phase factor is continuous in the frequency. -/
private lemma continuous_phase_t12567 (N : ℕ) :
    Continuous (fun α : ℝ => ee (-(N * α))) :=
  ee_contDiff.continuous.comp (continuous_const.mul continuous_id).neg

/-- Once the scale reaches X, every frequency of the unit interval is major. -/
private lemma majorArc_all_of_large_t12567 {X : ℕ} (hX : 2 ≤ X) {R α : ℝ}
    (hR : (X : ℝ) ≤ R) (hα : α ∈ Set.uIcc (0 : ℝ) 1) : MajorArc X R α := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  refine ⟨1, le_rfl, ?_, 0, by simp, ?_⟩
  · have : (2 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  · simp only [Int.cast_zero, Nat.cast_one, zero_div, sub_zero]
    rw [abs_of_nonneg hα.1]
    have : (1 : ℝ) ≤ R / (X : ℝ) := (one_le_div hXpos).mpr hR
    linarith [hα.2]

/-- A scale below one leaves the major arcs empty. -/
private lemma not_majorArc_of_lt_one_t12567 {X : ℕ} {R α : ℝ} (hR : R < 1) :
    ¬ MajorArc X R α := by
  rintro ⟨q, hq, hqR, a, ha, hdist⟩
  have : (1 : ℝ) ≤ q := by exact_mod_cast hq
  linarith

/-- When phi vanishes to the right of one, the prime sum up to X equals the prime
sum up to N. -/
private lemma primeSum_eq_primeSphi451_t12567 {ϕ : ℝ → ℝ}
    (hsupp : ∀ x : ℝ, 1 < x → ϕ x = 0) {X N : ℕ} (hN : N ∈ Finset.Icc 1 X) (α : ℝ) :
    (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
        ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) =
      primeSphi451 ϕ N α := by
  have hN1 := (Finset.mem_Icc.mp hN).1
  have hNX := (Finset.mem_Icc.mp hN).2
  unfold primeSphi451
  rw [Finset.sum_filter]
  have hcongr : (∑ n ∈ Finset.range (X + 1),
      if n.Prime then ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n) else 0) =
      ∑ n ∈ Finset.range (X + 1),
        ((if n.Prime then vonMangoldt n * ϕ (n / N) else 0 : ℝ) : ℂ) * ee (α * n) := by
    apply Finset.sum_congr rfl
    intro n _
    by_cases hp : n.Prime <;> simp [hp]
  rw [hcongr]
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_range] at hn ⊢
    omega
  · intro n hn hn'
    simp only [Finset.mem_range] at hn hn'
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hgt : (1 : ℝ) < (n : ℝ) / N := by
      rw [one_lt_div hNpos]
      exact_mod_cast (by omega : N < n)
    by_cases hp : n.Prime <;> simp [hp, hsupp _ hgt]

/-- The Nth Fourier coefficient of the squared prime sum up to X equals that of
the squared prime sum up to N, since two primes summing to N are both at most N. -/
private lemma prime_sq_integral_eq_t12567 {ϕ : ℝ → ℝ} {N X : ℕ} (hNX : N ≤ X) :
    (∫ α in (0 : ℝ)..1,
      (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
        ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2 *
        ee (-(N * α))) =
    (∫ α in (0 : ℝ)..1, primeSphi451 ϕ N α ^ 2 * ee (-(N * α))) := by
  classical
  let a : ℕ → ℂ := fun n => ((vonMangoldt n * ϕ ((n : ℝ) / N) : ℝ) : ℂ)
  let sX := (Finset.range (X + 1)).filter (fun n => n.Prime)
  let sN := (Finset.range (N + 1)).filter (fun n => n.Prime)
  have hrewX (α : ℝ) :
      (∑ n ∈ sX, ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) =
        ∑ n ∈ sX, a n * ee (n * α) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp [a, mul_comm]
  have hrewN (α : ℝ) :
      primeSphi451 ϕ N α = ∑ n ∈ sN, a n * ee (n * α) := by
    unfold primeSphi451
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · simp [sN, hp, a, mul_comm]
    · simp [sN, hp]
  simp_rw [hrewX, hrewN, pow_two]
  have hconvX := finite_fourier_convolution sX sX a a N
  have hconvN := finite_fourier_convolution sN sN a a N
  rw [hconvX, hconvN]
  have hsub : sN ⊆ sX := by
    intro n hn
    simp only [sN, sX, Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨hn.1.trans_le (Nat.succ_le_succ hNX), hn.2⟩
  have hdropX :
      (∑ n ∈ sX, ∑ k ∈ sX, if n + k = N then a n * a k else 0) =
        ∑ n ∈ sN, ∑ k ∈ sX, if n + k = N then a n * a k else 0 := by
    refine (Finset.sum_subset hsub ?_).symm
    intro n hnX hnN
    apply Finset.sum_eq_zero
    intro k hk
    have hnP : n.Prime := (Finset.mem_filter.mp hnX).2
    have hnXle : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hnX).1)
    have hn_gt : N < n := by
      by_contra hle
      exact hnN (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (le_of_not_gt hle)), hnP⟩)
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2.two_le
    have : n + k ≠ N := by omega
    simp [this]
  have hdropN (n : ℕ) :
      (∑ k ∈ sX, if n + k = N then a n * a k else 0) =
        ∑ k ∈ sN, if n + k = N then a n * a k else 0 := by
    refine (Finset.sum_subset hsub ?_).symm
    intro k hkX hkN
    have hkP : k.Prime := (Finset.mem_filter.mp hkX).2
    have hk_gt : N < k := by
      by_contra hle
      exact hkN (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (le_of_not_gt hle)), hkP⟩)
    have : n + k ≠ N := by omega
    simp [this]
  rw [hdropX]
  apply Finset.sum_congr rfl
  intro n hn
  exact hdropN n

/-- LEAF. Defect where the prime part is removed from the squared smoothing.
For an admissible phi bounded by the nonnegative constant M, every X at least
two and every real theta, the sum over the cutoff N of the squared modulus of the
minor arc coefficient of squared sum minus squared prime restricted sum is at most
one hundred ninety two times the fourth power of M times X to thirteen fifths
times the fifth power of log X. This is the piece removed when the prime and
higher prime power parts are separated; it is smaller than the family budget by a
square root of X. -/
theorem nonprime_defect_log5_451 {ϕ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x, |ϕ x| ≤ M) {X : ℕ} (hX : 2 ≤ X) (ϑ : ℝ) :
    (∑ N ∈ Finset.Icc 1 X,
      ‖∫ α in (0 : ℝ)..1,
        if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
          (Sphi ϕ N α ^ 2 -
            (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
              ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
            ee (-(N * α))‖ ^ 2)
      ≤ 192 * M ^ 4 * (X : ℝ) ^ (13 / 5 : ℝ) * Real.log X ^ 5 := by
  classical
  let R : ℝ := (X : ℝ) ^ ϑ
  have hlog : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hRHS : 0 ≤ 192 * M ^ 4 * (X : ℝ) ^ (13 / 5 : ℝ) * Real.log X ^ 5 := by
    positivity
  -- support to the right of one identifies the two prime cutoffs
  by_cases hsupp : ∀ x : ℝ, 1 < x → ϕ x = 0
  · let W : ℕ → ℝ → ℂ := fun N α =>
      if MajorArc X R α then 0 else ee (-(N * α))
    have hW : ∀ N α, ‖W N α‖ ≤ 1 := by
      intro N α
      simp only [W]
      split_ifs
      · simp
      · rw [norm_ee_t12567]
    refine le_trans (le_of_eq ?_) (prime_power_family_log5_451 hM hbound hX W hW)
    apply Finset.sum_congr rfl
    intro N hN
    congr 2
    apply intervalIntegral.integral_congr
    intro α _
    simp only [W, R]
    rw [primeSum_eq_primeSphi451_t12567 hsupp hN α]
    split_ifs <;> simp
  -- a scale at least X makes every frequency major, so every integral vanishes
  by_cases hlarge : (X : ℝ) ≤ R
  · have hzero : ∀ N : ℕ,
        (∫ α in (0 : ℝ)..1,
          if MajorArc X R α then 0 else
            (Sphi ϕ N α ^ 2 -
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
              ee (-(N * α))) = 0 := by
      intro N
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))]
      · simp
      · intro α hα
        simp [majorArc_all_of_large_t12567 hX hlarge hα]
    simp_rw [show (X : ℝ) ^ ϑ = R from rfl, hzero, norm_zero]
    simpa using hRHS
  -- a scale below one empties the major arcs, and the prime tail misses frequency N
  by_cases hsmall : R < 1
  · let WN : ℕ → ℝ → ℂ := fun N α => ee (-(N * α))
    have hW : ∀ N α, ‖WN N α‖ ≤ 1 := by
      intro N α
      simp [WN, norm_ee_t12567]
    have hfam := prime_power_family_log5_451 hM hbound hX WN hW
    refine le_trans (le_of_eq ?_) hfam
    apply Finset.sum_congr rfl
    intro N hN
    have hNX := (Finset.mem_Icc.mp hN).2
    have hmask :
        (∫ α in (0 : ℝ)..1,
          if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
            (Sphi ϕ N α ^ 2 -
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
              ee (-(N * α))) =
          ∫ α in (0 : ℝ)..1,
            (Sphi ϕ N α ^ 2 -
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
              ee (-(N * α)) := by
      apply intervalIntegral.integral_congr
      intro α hα
      have : ¬ MajorArc X R α := not_majorArc_of_lt_one_t12567 hsmall
      simp [R, this]
    have hcS : Continuous (fun α : ℝ => Sphi ϕ N α ^ 2 * ee (-(N * α))) :=
      ((continuous_Sphi ϕ N).pow 2).mul (continuous_phase_t12567 N)
    have hcX : Continuous (fun α : ℝ =>
        (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
          ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2 *
          ee (-(N * α))) := by
      apply Continuous.mul
      · apply Continuous.pow
        apply continuous_finsetSum
        intro n hn
        exact continuous_const.mul
          (ee_contDiff.continuous.comp (continuous_id.mul continuous_const))
      · exact continuous_phase_t12567 N
    have hcN : Continuous (fun α : ℝ =>
        primeSphi451 ϕ N α ^ 2 * ee (-(N * α))) :=
      ((continuous_prime_parts451 ϕ N).1.pow 2).mul (continuous_phase_t12567 N)
    have hsplitX :
        (∫ α in (0 : ℝ)..1,
          (Sphi ϕ N α ^ 2 -
            (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
              ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
            ee (-(N * α))) =
          (∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * ee (-(N * α))) -
            ∫ α in (0 : ℝ)..1,
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2 *
                ee (-(N * α)) := by
      have hfun :
          (fun α : ℝ =>
            (Sphi ϕ N α ^ 2 -
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
              ee (-(N * α))) =
            fun α =>
              Sphi ϕ N α ^ 2 * ee (-(N * α)) -
                (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                  ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2 *
                  ee (-(N * α)) := by
        funext α; ring
      rw [hfun, intervalIntegral.integral_sub
        (hcS.intervalIntegrable 0 1) (hcX.intervalIntegrable 0 1)]
    have hsplitN :
        (∫ α in (0 : ℝ)..1,
          (Sphi ϕ N α ^ 2 - primeSphi451 ϕ N α ^ 2) * ee (-(N * α))) =
          (∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * ee (-(N * α))) -
            ∫ α in (0 : ℝ)..1, primeSphi451 ϕ N α ^ 2 * ee (-(N * α)) := by
      have hfun :
          (fun α : ℝ => (Sphi ϕ N α ^ 2 - primeSphi451 ϕ N α ^ 2) * ee (-(N * α))) =
            fun α =>
              Sphi ϕ N α ^ 2 * ee (-(N * α)) -
                primeSphi451 ϕ N α ^ 2 * ee (-(N * α)) := by
        funext α; ring
      rw [hfun, intervalIntegral.integral_sub
        (hcS.intervalIntegrable 0 1) (hcN.intervalIntegrable 0 1)]
    have hcoeff := prime_sq_integral_eq_t12567 (ϕ := ϕ) hNX
    have heqint :
        (∫ α in (0 : ℝ)..1,
          (Sphi ϕ N α ^ 2 -
            (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
              ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
            ee (-(N * α))) =
          ∫ α in (0 : ℝ)..1,
            (Sphi ϕ N α ^ 2 - primeSphi451 ϕ N α ^ 2) * WN N α := by
      simp only [WN]
      rw [hsplitX, hsplitN, hcoeff]
    rw [hmask, heqint]
  · sorry

/-! ## Proved helpers -/

/-- A continuous integrand cut off on the minor arcs stays interval integrable. -/
private lemma intervalIntegrable_masked_451 (X : ℕ) (R : ℝ) {g : ℝ → ℂ}
    (hg : Continuous g) :
    IntervalIntegrable (fun α => if MajorArc X R α then 0 else g α) volume 0 1 := by
  have hs : MeasurableSet {α : ℝ | ¬ MajorArc X R α} :=
    (measurableSet_majorArc84 X R).compl
  have hmask : (fun α => if MajorArc X R α then 0 else g α) =
      {α : ℝ | ¬ MajorArc X R α}.indicator g := by
    funext α
    by_cases h : MajorArc X R α <;> simp [Set.indicator_apply, h]
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
  rw [hmask]
  exact hg.integrableOn_Ioc.indicator hs

/-- The prime restricted finite smoothing sum is continuous in the frequency. -/
private lemma continuous_primeSum_451 (ϕ : ℝ → ℝ) (N X : ℕ) :
    Continuous (fun α : ℝ =>
      ∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
        ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) := by
  apply continuous_finsetSum
  intro n hn
  exact continuous_const.mul
    (ee_contDiff.continuous.comp (continuous_id.mul continuous_const))

/-- The phase factor is continuous in the frequency. -/
private lemma continuous_phase_451 (N : ℕ) :
    Continuous (fun α : ℝ => ee (-(N * α))) :=
  ee_contDiff.continuous.comp (continuous_const.mul continuous_id).neg

/-- Sums of squared moduli absorb the split of each term into two pieces. -/
private lemma sum_sq_split_451 {ι : Type*} (s : Finset ι) (c p d : ι → ℂ)
    (h : ∀ i ∈ s, c i = p i + d i) :
    ∑ i ∈ s, ‖c i‖ ^ 2 ≤ 2 * (∑ i ∈ s, ‖p i‖ ^ 2) + 2 * (∑ i ∈ s, ‖d i‖ ^ 2) := by
  have hstep : ∀ i ∈ s, ‖c i‖ ^ 2 ≤ 2 * ‖p i‖ ^ 2 + 2 * ‖d i‖ ^ 2 := by
    intro i hi
    have hpd : ‖c i‖ ≤ ‖p i‖ + ‖d i‖ := by rw [h i hi]; exact norm_add_le _ _
    have h1 : ‖c i‖ ^ 2 ≤ (‖p i‖ + ‖d i‖) ^ 2 := by
      nlinarith [hpd, norm_nonneg (c i), norm_nonneg (p i), norm_nonneg (d i)]
    have h2 : (‖p i‖ + ‖d i‖) ^ 2 ≤ 2 * ‖p i‖ ^ 2 + 2 * ‖d i‖ ^ 2 := by
      nlinarith [sq_nonneg (‖p i‖ - ‖d i‖)]
    linarith
  calc ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ∑ i ∈ s, (2 * ‖p i‖ ^ 2 + 2 * ‖d i‖ ^ 2) :=
        Finset.sum_le_sum hstep
    _ = 2 * (∑ i ∈ s, ‖p i‖ ^ 2) + 2 * (∑ i ∈ s, ‖d i‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-! ## Assembly -/

/-- The bare multi denominator statement, from the prime restricted family and the
higher prime power defect. -/
theorem minor_bare_multi_denominator451_split {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → 2 ≤ (X : ℝ) ^ ϑ →
      ∑ N ∈ Finset.Icc 1 X, ‖minorBare328 ϕ X N ϑ‖ ^ 2 ≤
        C * (((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) *
          (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  classical
  obtain ⟨M₀, hM₀⟩ := hϕ.compact.exists_bound_of_continuous hϕ.smooth.continuous
  set M : ℝ := max M₀ 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have hbound : ∀ x, |ϕ x| ≤ M := by
    intro x
    have h := hM₀ x
    simp only [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  obtain ⟨C₁, hC₁, h₁⟩ := prime_minor_multi_451 hϕ ϑ hϑ hϑ'
  refine ⟨2 * C₁ + 384 * M ^ 4, by positivity, ?_⟩
  intro X hX hR2
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hK : 0 ≤ ((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ) := by positivity
  -- each bare coefficient splits into the prime restricted coefficient and the defect
  have hsplit : ∀ N : ℕ,
      minorBare328 ϕ X N ϑ =
        (∫ α in (0 : ℝ)..1,
          if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
            (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
              ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2 *
              ee (-(N * α))) +
        ∫ α in (0 : ℝ)..1,
          if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
            (Sphi ϕ N α ^ 2 -
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
              ee (-(N * α)) := by
    intro N
    have h₂ : IntervalIntegrable (fun α : ℝ =>
        if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
          (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
            ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2 *
            ee (-(N * α))) volume 0 1 :=
      intervalIntegrable_masked_451 X _
        (((continuous_primeSum_451 ϕ N X).pow 2).mul (continuous_phase_451 N))
    have h₃ : IntervalIntegrable (fun α : ℝ =>
        if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
          (Sphi ϕ N α ^ 2 -
            (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
              ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
            ee (-(N * α))) volume 0 1 :=
      intervalIntegrable_masked_451 X _
        ((((continuous_Sphi ϕ N).pow 2).sub
          ((continuous_primeSum_451 ϕ N X).pow 2)).mul (continuous_phase_451 N))
    unfold minorBare328
    rw [← intervalIntegral.integral_add h₂ h₃]
    apply intervalIntegral.integral_congr
    intro α hα
    by_cases h : MajorArc X ((X : ℝ) ^ ϑ) α <;> simp [h] <;> ring
  have hsum := sum_sq_split_451 (Finset.Icc 1 X)
    (fun N => minorBare328 ϕ X N ϑ)
    (fun N => ∫ α in (0 : ℝ)..1,
      if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
        (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
          ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2 * ee (-(N * α)))
    (fun N => ∫ α in (0 : ℝ)..1,
      if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
        (Sphi ϕ N α ^ 2 -
          (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
            ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) * ee (-(N * α)))
    (fun N _ => hsplit N)
  have hP := h₁ X hX hR2
  have hD := nonprime_defect_log5_451 hM hbound hX ϑ
  have hpow : (X : ℝ) ^ (13 / 5 : ℝ) =
      (X : ℝ) ^ 3 * (X : ℝ) ^ (-(2 / 5) : ℝ) := by
    rw [← Real.rpow_natCast (X : ℝ) 3, ← Real.rpow_add hXpos]
    norm_num
  have hbudget : (X : ℝ) ^ (13 / 5 : ℝ) * Real.log X ^ 5 ≤
      (((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) * (X : ℝ) ^ 3 * Real.log X ^ 5 := by
    rw [hpow]
    have hinv : 0 ≤ ((X : ℝ) ^ ϑ)⁻¹ := by positivity
    have hcomp : (X : ℝ) ^ (-(2 / 5) : ℝ) ≤
        ((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ) := le_add_of_nonneg_left hinv
    have hlog : 0 ≤ Real.log X ^ 5 := by positivity
    calc (X : ℝ) ^ 3 * (X : ℝ) ^ (-(2 / 5) : ℝ) * Real.log X ^ 5
        = (X : ℝ) ^ 3 * ((X : ℝ) ^ (-(2 / 5) : ℝ) * Real.log X ^ 5) := by ring
      _ ≤ (X : ℝ) ^ 3 *
            ((((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) * Real.log X ^ 5) := by
          gcongr
      _ = (((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) * (X : ℝ) ^ 3 * Real.log X ^ 5 := by
          ring
  have hD' : (∑ N ∈ Finset.Icc 1 X,
      ‖∫ α in (0 : ℝ)..1,
        if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
          (Sphi ϕ N α ^ 2 -
            (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
              ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
            ee (-(N * α))‖ ^ 2) ≤
      192 * M ^ 4 *
        ((((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) * (X : ℝ) ^ 3 * Real.log X ^ 5) := by
    have hM4 : 0 ≤ 192 * M ^ 4 := by positivity
    calc _ ≤ 192 * M ^ 4 * (X : ℝ) ^ (13 / 5 : ℝ) * Real.log X ^ 5 := hD
      _ = 192 * M ^ 4 * ((X : ℝ) ^ (13 / 5 : ℝ) * Real.log X ^ 5) := by ring
      _ ≤ 192 * M ^ 4 *
            ((((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) * (X : ℝ) ^ 3 *
              Real.log X ^ 5) := by
          exact mul_le_mul_of_nonneg_left hbudget hM4
  have hP' : (∑ N ∈ Finset.Icc 1 X,
      ‖∫ α in (0 : ℝ)..1,
        if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
          (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
            ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2 *
            ee (-(N * α))‖ ^ 2) ≤
      C₁ * ((((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) * (X : ℝ) ^ 3 *
        Real.log X ^ 5) := by
    have he : C₁ * (((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) *
          (X : ℝ) ^ 3 * Real.log X ^ 5 =
        C₁ * ((((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) * (X : ℝ) ^ 3 *
          Real.log X ^ 5) := by ring
    linarith [hP, he]
  calc ∑ N ∈ Finset.Icc 1 X, ‖minorBare328 ϕ X N ϑ‖ ^ 2
      ≤ 2 * (∑ N ∈ Finset.Icc 1 X,
          ‖∫ α in (0 : ℝ)..1,
            if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2 *
                ee (-(N * α))‖ ^ 2) +
        2 * (∑ N ∈ Finset.Icc 1 X,
          ‖∫ α in (0 : ℝ)..1,
            if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
              (Sphi ϕ N α ^ 2 -
                (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                  ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
                ee (-(N * α))‖ ^ 2) := hsum
    _ ≤ (2 * C₁ + 384 * M ^ 4) *
          ((((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) * (X : ℝ) ^ 3 *
            Real.log X ^ 5) := by
        have h2P : 2 * (∑ N ∈ Finset.Icc 1 X,
            ‖∫ α in (0 : ℝ)..1,
              if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
                (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                  ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2 *
                  ee (-(N * α))‖ ^ 2) ≤
            2 * (C₁ * ((((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) *
              (X : ℝ) ^ 3 * Real.log X ^ 5)) := by linarith [hP']
        have h2D : 2 * (∑ N ∈ Finset.Icc 1 X,
            ‖∫ α in (0 : ℝ)..1,
              if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
                (Sphi ϕ N α ^ 2 -
                  (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                    ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
                  ee (-(N * α))‖ ^ 2) ≤
            2 * (192 * M ^ 4 * ((((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) *
              (X : ℝ) ^ 3 * Real.log X ^ 5)) := by linarith [hD']
        have hid : (2 * C₁ + 384 * M ^ 4) *
            ((((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) * (X : ℝ) ^ 3 *
              Real.log X ^ 5) =
            2 * (C₁ * ((((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) *
              (X : ℝ) ^ 3 * Real.log X ^ 5)) +
            2 * (192 * M ^ 4 * ((((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) *
              (X : ℝ) ^ 3 * Real.log X ^ 5)) := by ring
        linarith [h2P, h2D, hid]
    _ = (2 * C₁ + 384 * M ^ 4) *
          (((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) * (X : ℝ) ^ 3 *
            Real.log X ^ 5 := by ring

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.prime_minor_multi_451
#print axioms LeanLab.BhowmikGrimmelt2026.nonprime_defect_log5_451
#print axioms LeanLab.BhowmikGrimmelt2026.minor_bare_multi_denominator451_split
