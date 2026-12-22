/-
Split of the OPEN HARD leaf `upper_self_scaled_deleted_squarefree_prime_cofactor_bound` of
SPLIT_upper_self_scaled_deleted_squarefree_cofactor into two smaller leaves and three proved lemmas.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53. The prime cofactor part of the
deleted terms of k_m counts m = p1 p2 p3 p4, four distinct primes, m^c1 ≤ p3 < p2 < p1 < m^c4,
p3 < p4, exponent triple in the deleted set E. The paper gives its mass "from the prime number
theorem"; the working is the PNT for the innermost prime p4, partial summation over p1, p2, p3,
and the change of variables u_i = m^(a_i), whose Jacobian turns
du1 du2 du3 dv / (log u1 log u2 log u3 log v) into dm / log m times da db dc / (a b c (1-a-b-c)).

Leaf 1, MEDIUM: the prime number theorem for the count of primes in a real interval, with a
saving of every power of log. The innermost prime input.
Lemma 2, PROVED here: the deleted set E is a measurable subset of R^3.
Leaf 3, HARD: the unweighted prefix count of the prime cofactor terms is d1 times the logarithmic
integral from Y to t, up to C Y (log x)^(-A). CONDITIONAL in form on Leaf 1 and Lemma 2, which it
takes as hypotheses. Partial summation over p1, p2, p3 and the change of variables.
Lemma 4, PROVED here: Abel summation, no primes. A prefix estimate against d times the logarithmic
integral gives the log weighted prefix estimate against d (t - Y).
Lemma 5, PROVED here: the segment of the interval J up to t has t - Y elements up to 1.
Assembly, PROVED here with no open goal of its own: Leaf 3 at exponent A + 1, Lemma 4 to insert
the weight log m, division by log Y, Lemma 5 to replace the count of terms by t - Y, and the
power saving lemma of the grandparent file to absorb the bounded term d1 / log Y.

This file adds no definition and edits no existing file. AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
import LeanLab.BHP1997.SPLIT_upper_self_scaled_deleted_squarefree_cofactor
import LeanLab.BHP1997.SPLIT_prime_count_interval_log_saving
import LeanLab.BHP1997.SPLIT_upper_deleted_prime_cofactor_prefix_count

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- PROVED 2026-11-29 unit S2-19e, by `prime_count_interval_log_saving_proved` of
SPLIT_prime_count_interval_log_saving, from the lab's strong PNT for psi. Formerly a
LEAF: the prime number theorem input for the innermost prime p4, P0069 page 53, "from the
prime number theorem". MEDIUM, for a PNT lane: the number of primes p with u < p ≤ v is the
integral of 1 / log from u to v up to C v (log v)^(-A), for every A, uniformly in 2 ≤ u ≤ v.
It follows from the lab's strong PNT for psi, `LeanLab.PNTPort.psi_explicit_strong`, by passing
from psi to theta and partial summation; that passage is in SPLIT_prime_count_interval_log_saving.
Non-vacuity: u = 2, v = 3 is admissible. -/
theorem prime_count_interval_log_saving :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A) :=
  prime_count_interval_log_saving_proved

/-- PROVED: measurability of the deleted set E of P0069 page 53 in the lab's conservative form.
The set of (a, b, c) with c1 ≤ c ≤ b ≤ a ≤ c4 not covered by the twelve Lemma 33 groupings
is cut out by finitely many non strict linear and absolute value inequalities and their
negations, so it is a Borel set. Needed for Fubini and for the integrability of the d1
integrand. -/
theorem upper_deleted_set_measurable (ε : ℝ) :
    MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2} := by
  have hle : ∀ f g : ℝ × ℝ × ℝ → ℝ, Continuous f → Continuous g →
      MeasurableSet {q | f q ≤ g q} := fun f g hf hg => (isClosed_le hf hg).measurableSet
  have hpair : ∀ f g : ℝ × ℝ × ℝ → ℝ, Continuous f → Continuous g →
      MeasurableSet {q | upperPairRegion ε (f q) (g q)} := by
    intro f g hf hg
    unfold upperPairRegion
    refine (hle _ _ hg hf).inter ((hle _ _ hf continuous_const).inter
      ((hle _ _ continuous_const hg).inter ((hle _ _ hg continuous_const).inter ?_)))
    refine (((hle _ _ (by fun_prop) hf).inter (hle _ _ hf continuous_const)).union
      ((hle _ _ (by fun_prop) continuous_const).union (hle _ _ (by fun_prop) continuous_const)))
  have h1 : Continuous fun q : ℝ × ℝ × ℝ => q.1 := continuous_fst
  have h2 : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
  have h3 : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := by fun_prop
  have hcov : MeasurableSet {q : ℝ × ℝ × ℝ | upperPrimeCovered ε q.1 q.2.1 q.2.2} := by
    unfold upperPrimeCovered
    exact (hpair _ _ h1 h2).union ((hpair _ _ h2 h1).union ((hpair _ _ h1 h3).union
      ((hpair _ _ h3 h1).union ((hpair _ _ h2 h3).union ((hpair _ _ h3 h2).union
      ((hpair _ _ (h1.add h2) h3).union ((hpair _ _ h3 (h1.add h2)).union
      ((hpair _ _ (h1.add h3) h2).union ((hpair _ _ h2 (h1.add h3)).union
      ((hpair _ _ (h2.add h3) h1).union (hpair _ _ h1 (h2.add h3))))))))))))
  exact (hle _ _ continuous_const h3).inter ((hle _ _ h3 h2).inter ((hle _ _ h2 h1).inter
    ((hle _ _ h1 continuous_const).inter hcov.compl)))

/-- LEAF: the unweighted prefix count of the prime cofactor terms, P0069 page 53, partial
summation over p1, p2, p3. HARD, for Codex: the deleted prime cofactor triple sum at the self
scale, over the squarefree m of J up to t, is d1 times the integral of 1 / log from Y to t, up
to C Y (log x)^(-A); d1 is the integral over E of 1 / (a b c (1 - a - b - c)). Route: for fixed
p1, p2, p3 the admissible p4 form boundedly many intervals, counted by `hpnt`; the sums over p3,
p2, p1 become integrals by partial summation; the substitution u_i = m^(a_i) has Jacobian
(log m)^3 and gives d1 dm / log m exactly; `hmeas` supplies Fubini. CONDITIONAL in form on the
PNT input and on measurability of E. No weight log m and no count of terms. -/
theorem upper_self_scaled_deleted_prime_cofactor_prefix_count
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
              ((∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                         (m / p1 / p2 / p3 : ℕ).Prime
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) -
            (∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0) *
              ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  exact upper_self_scaled_deleted_prime_cofactor_prefix_count_of_leaves hpnt hε hε8 hmeas

/-- Statement check: the assembly has exactly the type of the unit declaration. -/
example : type_of% @upper_self_scaled_deleted_prime_cofactor_prefix_count :=
  @upper_self_scaled_deleted_prime_cofactor_prefix_count_of_leaves


/-- PROVED: Abel summation for the weight log m, the "partial summation" of P0069 page 53.
No primes: if the prefix sums of f over the integers of (Y, 2Y] up to t are d times the
integral of 1 / log from Y to t up to E, for every t from Y to 2Y, then the prefix sums of
log m times f m are d (t - Y) up to E (log (2Y) + 1). With F the prefix sum, the weighted sum is
F(t) log t minus the integral of F(u) / u, and the main terms combine by integration by parts
to d (t - Y) exactly. Mathlib's `sum_mul_eq_sub_sub_integral_mul` is the Abel summation used.
Non-vacuity: f = 0, d = 0, E = 0. -/
theorem prefix_log_weight_abel (f : ℕ → ℝ) (d E Y : ℝ) (hY : 2 ≤ Y)
    (h : ∀ t : ℝ, Y ≤ t → t ≤ 2 * Y →
      |∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t), f m -
        d * ∫ u in Y..t, 1 / Real.log u| ≤ E) :
    ∀ t : ℝ, Y ≤ t → t ≤ 2 * Y →
      |∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t),
          Real.log (m : ℝ) * f m - d * (t - Y)| ≤ E * (Real.log (2 * Y) + 1) := by
  intro t hYt ht
  have hY0 : 0 ≤ Y := by linarith
  have ht0 : 0 ≤ t := by linarith
  set c : ℕ → ℝ := fun k => if ⌊Y⌋₊ < k then f k else 0 with hc
  set li : ℝ → ℝ := fun u => ∫ w in Y..u, 1 / Real.log w with hli
  have hF : ∀ u : ℝ, Y ≤ u → u ≤ 2 * Y → ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k =
      ∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ u), f m := by
    intro u hu1 hu2
    have hu0 : 0 ≤ u := by linarith
    rw [hc, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, le_trans h1 (Nat.floor_le_floor hu2)⟩, (Nat.le_floor_iff hu0).mp h1⟩
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨Nat.le_floor h3, h1⟩
  have hset : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t) =
      Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, Nat.le_floor h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 (Nat.floor_le_floor ht)⟩, (Nat.le_floor_iff ht0).mp h2⟩
  have hcont : ∀ u : ℝ, 1 < u → ContinuousAt (fun w : ℝ => 1 / Real.log w) u := by
    intro u hu
    have hl : Real.log u ≠ 0 := (Real.log_pos hu).ne'
    exact continuousAt_const.div (Real.continuousAt_log (by linarith)) hl
  have hii : ∀ u : ℝ, Y ≤ u →
      IntervalIntegrable (fun w : ℝ => 1 / Real.log w) MeasureTheory.volume Y u := by
    intro u hu
    apply ContinuousOn.intervalIntegrable
    intro w hw
    rw [Set.uIcc_of_le hu] at hw
    exact (hcont w (by linarith [hw.1])).continuousWithinAt
  have hmeas : Measurable (fun w : ℝ => 1 / Real.log w) := measurable_const.div Real.measurable_log
  have hdli : ∀ u : ℝ, Y ≤ u → HasDerivAt li (1 / Real.log u) u := fun u hu =>
    intervalIntegral.integral_hasDerivAt_right (hii u hu)
      hmeas.stronglyMeasurable.stronglyMeasurableAtFilter (hcont u (by linarith))
  have hG : ∀ u ∈ Set.uIcc Y t,
      HasDerivAt (fun u => Real.log u * li u - (u - Y)) (u⁻¹ * li u) u := by
    intro u hu
    rw [Set.uIcc_of_le hYt] at hu
    have hu1 : 1 < u := by linarith [hu.1]
    have hl : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
    have h1 := (Real.hasDerivAt_log (ne_of_gt (by linarith))).mul (hdli u hu.1)
    have h2 := h1.sub ((hasDerivAt_id u).sub_const Y)
    exact h2.congr_deriv (by rw [mul_one_div_cancel hl]; ring)
  have hint1 : IntervalIntegrable (fun u => u⁻¹ * li u) MeasureTheory.volume Y t := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu' := hu
    rw [Set.uIcc_of_le hYt] at hu'
    have h0 : u ≠ 0 := ne_of_gt (by linarith [hu'.1])
    exact ((continuousAt_inv₀ h0).mul (hdli u hu'.1).continuousAt).continuousWithinAt
  have hibp : ∫ u in Y..t, u⁻¹ * li u = Real.log t * li t - (t - Y) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint1]
    simp [hli]
  have hdi : MeasureTheory.IntegrableOn (deriv Real.log) (Set.Icc Y t) := by
    rw [Real.deriv_log']
    exact (continuousOn_inv₀.mono
      (fun u hu => ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u))).integrableOn_Icc
  have hab := sum_mul_eq_sub_sub_integral_mul c (f := Real.log) hY0 hYt
    (fun u hu => Real.differentiableAt_log (ne_of_gt (by linarith [hu.1]))) hdi
  have hint2 : IntervalIntegrable (fun u => u⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k)
      MeasureTheory.volume Y t := by
    have h2 := integrableOn_mul_sum_Icc c (m := 0) hY0 hdi
    rw [Real.deriv_log'] at h2
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hYt).mpr h2
  have hzero : ∑ k ∈ Finset.Icc 0 ⌊Y⌋₊, c k = 0 := Finset.sum_eq_zero (fun k hk => by
    have hk' : ¬ ⌊Y⌋₊ < k := not_lt.mpr (Finset.mem_Icc.mp hk).2
    simp [hc, hk'])
  rw [hzero, mul_zero, sub_zero, ← intervalIntegral.integral_of_le hYt] at hab
  simp only [Real.deriv_log] at hab
  have hlhs : ∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t),
      Real.log (m : ℝ) * f m = ∑ k ∈ Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊, Real.log (k : ℝ) * c k := by
    rw [hset]
    exact Finset.sum_congr rfl (fun k hk => by simp [hc, (Finset.mem_Ioc.mp hk).1])
  have hR : ∀ u, Y ≤ u → u ≤ t → |(∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u| ≤ E :=
    fun u h1 h2 => by
      have h3 := h u h1 (le_trans h2 ht)
      rwa [← hF u h1 (le_trans h2 ht)] at h3
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) (hR Y le_rfl hYt)
  have hsplit : ∫ u in Y..t, u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u) =
      (∫ u in Y..t, u⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) -
        d * (Real.log t * li t - (t - Y)) := by
    rw [← hibp, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint2 (hint1.const_mul d)]
    exact intervalIntegral.integral_congr (fun u _ => by ring)
  have hbd : |∫ u in Y..t, u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u)| ≤ E := by
    have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := Y) (b := t) (C := E / Y)
      (f := fun u => u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u)) (fun u hu => by
        rw [Set.uIoc_of_le hYt] at hu
        have hu0 : 0 < u := by linarith [hu.1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hu0)]
        have h1 : u⁻¹ ≤ Y⁻¹ := inv_anti₀ (by linarith) hu.1.le
        calc u⁻¹ * |(∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u| ≤ Y⁻¹ * E :=
              mul_le_mul h1 (hR u hu.1.le hu.2) (abs_nonneg _) (by positivity)
          _ = E / Y := by ring)
    rw [Real.norm_eq_abs] at h5
    refine le_trans h5 ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ t - Y), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : t - Y ≤ Y) hE0]
  rw [hlhs, hab]
  have hfin : Real.log t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
      (∫ u in Y..t, u⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * (t - Y) =
      Real.log t * ((∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - d * li t) +
        -(∫ u in Y..t, u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u)) := by
    rw [hsplit]
    ring
  rw [hfin]
  have hlt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlt2 : Real.log t ≤ Real.log (2 * Y) := Real.log_le_log (by linarith) ht
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_neg, abs_mul, abs_of_nonneg hlt]
  have h6 := mul_le_mul_of_nonneg_left (hR t hYt le_rfl) hlt
  have h7 := mul_le_mul_of_nonneg_right hlt2 hE0
  linarith

/-- PROVED: the count of terms, used silently on P0069 page 53. The integers m with
Y < m ≤ t, for Y ≤ t ≤ 2Y, number t - Y up to 1. -/
theorem prefix_segment_card (Y t : ℝ) (hY : 0 ≤ Y) (hYt : Y ≤ t) (ht : t ≤ 2 * Y) :
    |(((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t)).card : ℝ) - (t - Y)| ≤ 1 := by
  have ht0 : 0 ≤ t := le_trans hY hYt
  have hfl : ⌊Y⌋₊ ≤ ⌊t⌋₊ := Nat.floor_le_floor hYt
  have hfl2 : ⌊t⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_le_floor ht
  have hset : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t) =
      Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, Nat.le_floor h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 hfl2⟩, (Nat.le_floor_iff ht0).mp h2⟩
  rw [hset, Nat.card_Ioc, Nat.cast_sub hfl]
  have a1 := Nat.floor_le ht0
  have a2 := Nat.lt_floor_add_one t
  have a3 := Nat.floor_le hY
  have a4 := Nat.lt_floor_add_one Y
  rw [abs_le]
  constructor <;> linarith

/-- Core of the assembly: from the log weighted prefix estimate and the count of terms to the
centred complex norm, dividing by L ≥ 1. -/
private lemma prime_cofactor_core (S : Finset ℕ) (f : ℕ → ℝ) (d L t Y B : ℝ) (hL : 1 ≤ L)
    (hB : 0 ≤ B)
    (hW : |∑ m ∈ S, Real.log (m : ℝ) * f m - d * (t - Y)| ≤ B * (L + 2))
    (hcard : |(S.card : ℝ) - (t - Y)| ≤ 1) :
    ‖∑ m ∈ S, (((Real.log (m : ℝ) / L * f m : ℝ) : ℂ) - ((d : ℝ) : ℂ) / ((L : ℝ) : ℂ))‖ ≤
      3 * B + |d| := by
  have hL0 : 0 < L := by linarith
  have hcast : (∑ m ∈ S, (((Real.log (m : ℝ) / L * f m : ℝ) : ℂ) - ((d : ℝ) : ℂ) / ((L : ℝ) : ℂ)))
      = ((∑ m ∈ S, (Real.log (m : ℝ) / L * f m - d / L) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hsum : ∑ m ∈ S, Real.log (m : ℝ) / L * f m = (1 / L) * ∑ m ∈ S, Real.log (m : ℝ) * f m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  have e : ∑ m ∈ S, (Real.log (m : ℝ) / L * f m - d / L) =
      (1 / L) * (∑ m ∈ S, Real.log (m : ℝ) * f m - d * (t - Y)) +
        (d / L) * ((t - Y) - (S.card : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, e]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L), abs_div, abs_of_pos hL0]
  have h1 : 1 / L * |∑ m ∈ S, Real.log (m : ℝ) * f m - d * (t - Y)| ≤ 3 * B := by
    calc _ ≤ 1 / L * (B * (L + 2)) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ ≤ 1 / L * (B * (3 * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB) (by positivity)
      _ = 3 * B := by field_simp
  have h2 : |d| / L * |(t - Y) - (S.card : ℝ)| ≤ |d| := by
    have hc : |(t - Y) - (S.card : ℝ)| ≤ 1 := by rw [abs_sub_comm]; exact hcard
    calc _ ≤ |d| / L * 1 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ |d| := by rw [mul_one]; exact div_le_self (abs_nonneg d) hL
  linarith

set_option maxHeartbeats 800000 in
/-- The statement of `upper_self_scaled_deleted_squarefree_prime_cofactor_bound` of the imported
file, verbatim, assembled from the two leaves and the three proved lemmas with no open goal of
its own. -/
theorem upper_self_scaled_deleted_squarefree_prime_cofactor_bound_of_leaves
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                         (m / p1 / p2 / p3 : ℕ).Prime
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            (((∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ := upper_self_scaled_deleted_prime_cofactor_prefix_count
    prime_count_interval_log_saving hε hε8 (upper_deleted_set_measurable ε) (A + 1) (by linarith)
  obtain ⟨C2, hC2⟩ := upper_self_scaled_power_saving hε hε8 A hA
    |∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0|
  refine ⟨max C2 (Real.exp 2) + 3 * |C1| + |C2|, fun x hx t htl htu => ?_⟩
  have hm0 : (0 : ℝ) ≤ max C2 (Real.exp 2) := le_trans (Real.exp_pos 2).le (le_max_right _ _)
  have hxC2 : C2 ≤ x := by
    linarith [le_max_left C2 (Real.exp 2), abs_nonneg C1, abs_nonneg C2]
  have hxe : Real.exp 2 ≤ x := by
    linarith [le_max_right C2 (Real.exp 2), abs_nonneg C1, abs_nonneg C2]
  have hxC1 : C1 ≤ x := by
    linarith [le_abs_self C1, abs_nonneg C1, abs_nonneg C2]
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hlx : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hxe
    rwa [Real.log_exp] at this
  have hL : 1 ≤ Real.log (x ^ (11 / 20 + ε)) := by
    rw [Real.log_rpow hx0]
    nlinarith
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hY2 : 2 ≤ x ^ (11 / 20 + ε) := by
    have h1 := Real.add_one_le_exp (Real.log (x ^ (11 / 20 + ε)))
    rw [Real.exp_log hY0] at h1
    linarith
  have hlA0 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (by linarith) _
  have hlA1 : Real.log x ^ (-(A + 1)) ≤ Real.log x ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlA10 : 0 ≤ Real.log x ^ (-(A + 1)) := Real.rpow_nonneg (by linarith) _
  have hB0 : 0 ≤ |C1| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := by positivity
  have hpre : ∀ s : ℝ, x ^ (11 / 20 + ε) ≤ s → s ≤ 2 * x ^ (11 / 20 + ε) → _ ≤
      |C1| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := fun s hs1 hs2 =>
    le_trans (hC1 x hxC1 s hs1 hs2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) hY0.le) hlA10)
  have hW := prefix_log_weight_abel _ _ _ _ hY2 hpre t htl htu
  have hlog2 : Real.log (2 * x ^ (11 / 20 + ε)) + 1 ≤ Real.log (x ^ (11 / 20 + ε)) + 2 := by
    rw [Real.log_mul (by norm_num) hY0.ne']
    linarith [Real.log_two_lt_d9]
  have hW' := le_trans hW (mul_le_mul_of_nonneg_left hlog2 hB0)
  have hcard := prefix_segment_card (x ^ (11 / 20 + ε)) t hY0.le htl htu
  refine le_trans (prime_cofactor_core _ _ _ _ t (x ^ (11 / 20 + ε)) _ hL hB0 hW' hcard) ?_
  have hc1 : upperC1 ε ≤ 1 := by unfold upperC1; norm_num; linarith
  have hYp : (1 : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hd := hC2 x hxC2
  have hYL : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := mul_nonneg hY0.le hlA0
  have h3 : |C1| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) ≤
      |C1| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlA1 hY0.le) (abs_nonneg _)
  have h4 : ∀ D : ℝ, 0 ≤ D → D * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) ≤
      C2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) → D ≤ C2 * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    fun D hD h => by nlinarith [mul_le_mul_of_nonneg_left hYp hD]
  have h5 := h4 _ (abs_nonneg _) hd
  have h6 : C2 * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ≤
      |C2| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hYL
  have h7 : 0 ≤ max C2 (Real.exp 2) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    mul_nonneg hm0 hYL
  calc _ ≤ 3 * (|C1| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A))) +
        |C2| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by linarith
    _ ≤ (max C2 (Real.exp 2) + 3 * |C1| + |C2|) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
        linarith
    _ = _ := by ring

/-- Statement check: the assembly has exactly the type of the unit declaration. -/
example : type_of% @upper_self_scaled_deleted_squarefree_prime_cofactor_bound :=
  @upper_self_scaled_deleted_squarefree_prime_cofactor_bound_of_leaves

end LeanLab.BHP1997.Upper312Route
