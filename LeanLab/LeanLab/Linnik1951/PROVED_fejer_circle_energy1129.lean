/-
PROVED_fejer_circle_energy1129. AI wrote the Lean code. Binary Goldbach is open.

Proved twin of the LEAF fejer_circle_energy1129 of
SPLIT_arc_test_polynomial_lower1622_fejer1129.lean, the circle energy of the plain Fejer
test polynomial of degree N, for the refutation of the shoulder step of P0093 pages 159
to 161 at modulus 1. That file is not changed.

Steps, all proved here.
1. Orthogonality of the phases over the period from minus one half to one half.
2. The square of the damped prime series of P0093 page 154 is an absolutely convergent
   double series over pairs of primes, and dominated convergence integrates it term by
   term against a trigonometric polynomial.
3. Each term picks the coefficient of the polynomial at the frequency p plus q, so the
   circle integral is a sum of nonnegative real terms.
4. The pairs of primes up to N over 4 each give at least one eighteenth, and the Chebyshev
   lower bound pi_ge of Mathlib counts them.
-/
import LeanLab.Linnik1951.SPLIT_arc_test_polynomial_lower1622_fejer1129

namespace LeanLab.Linnik1951.FALSEshoulder1622

open Filter LeanLab.Linnik1951
open scoped Topology

/-- Orthogonality of the phases over one period: the integral over the period from minus
one half to one half of the phase with integer frequency k is one when k is zero and zero
otherwise. Used for the Parseval step of P0093 page 162 equation 7.4. -/
theorem phase_period_integral1129 (k : ℤ) :
    ∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (((2 * Real.pi * (k : ℝ) * z : ℝ) : ℂ) * Complex.I) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
    norm_num
  · rw [if_neg hk]
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hc : (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hkc) Complex.I_ne_zero
    have hpt : ∀ z : ℝ, Complex.exp (((2 * Real.pi * (k : ℝ) * z : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * (z : ℂ)) := by
      intro z
      congr 1
      push_cast
      ring
    refine (intervalIntegral.integral_congr (fun z _ => hpt z)).trans ?_
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ)) =
        Complex.exp ((2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * ((-(1 / 2) : ℝ) : ℂ)) := by
      have e : (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * ((-(1 / 2) : ℝ) : ℂ) +
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h1, sub_self, zero_div]

/-- Over one period, two prime phases against a trigonometric polynomial pick the
coefficient at the frequency p plus q. Parseval step of P0093 page 162 equation 7.4. -/
theorem phase_pair_coefficient1129 (s : Finset ℤ) (w : ℤ → ℂ) (p q : ℕ) :
    ∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp ((-(2 * Real.pi * z * p) : ℝ) * Complex.I) *
          Complex.exp ((-(2 * Real.pi * z * q) : ℝ) * Complex.I) *
            ∑ n ∈ s, w n * Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I) =
      if ((p + q : ℕ) : ℤ) ∈ s then w ((p + q : ℕ) : ℤ) else 0 := by
  have hpt : ∀ z : ℝ,
      Complex.exp ((-(2 * Real.pi * z * p) : ℝ) * Complex.I) *
          Complex.exp ((-(2 * Real.pi * z * q) : ℝ) * Complex.I) *
            ∑ n ∈ s, w n * Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I) =
        ∑ n ∈ s, w n * Complex.exp
          (((2 * Real.pi * (((n - ((p + q : ℕ) : ℤ) : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) := by
    intro z
    rw [← Complex.exp_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  refine (intervalIntegral.integral_congr (fun z _ => hpt z)).trans ?_
  rw [intervalIntegral.integral_finsetSum
    (fun n _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, phase_period_integral1129, sub_eq_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

/-- Term by term integration of the squared damped prime series of P0093 page 154 against
a bounded continuous function over one period, by dominated convergence. The value of
each term is passed as c. -/
theorem prime_square_termwise1129 (N : ℕ) (hN : 1 ≤ N) (F : ℝ → ℂ) (hFc : Continuous F)
    (B : ℝ) (hB : ∀ z, ‖F z‖ ≤ B) (c : Nat.Primes × Nat.Primes → ℂ)
    (hc : ∀ pq : Nat.Primes × Nat.Primes,
      ∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((Real.exp (-((pq.1 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.1 : ℕ)) : ℝ) * Complex.I)) *
          ((Real.exp (-((pq.2 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.2 : ℕ)) : ℝ) * Complex.I)) * F z = c pq) :
    HasSum c (∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ), primeFourier111 N z ^ 2 * F z) := by
  have hsa : Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N)) :=
    (damping_summable111 N hN).comp_injective Nat.Primes.coe_nat_injective
  have hnorm : ∀ (p : Nat.Primes) (z : ℝ),
      ‖(Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) *
        Complex.exp ((-(2 * Real.pi * z * (p : ℕ)) : ℝ) * Complex.I)‖ =
          Real.exp (-((p : ℕ) : ℝ) / N) := by
    intro p z
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hsn : ∀ z : ℝ, Summable (fun p : Nat.Primes =>
      ‖(Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) *
        Complex.exp ((-(2 * Real.pi * z * (p : ℕ)) : ℝ) * Complex.I)‖) := by
    intro z
    simp only [hnorm]
    exact hsa
  have hsq : ∀ z : ℝ, primeFourier111 N z ^ 2 =
      ∑' pq : Nat.Primes × Nat.Primes,
        ((Real.exp (-((pq.1 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.1 : ℕ)) : ℝ) * Complex.I)) *
          ((Real.exp (-((pq.2 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.2 : ℕ)) : ℝ) * Complex.I)) := by
    intro z
    rw [sq]
    unfold primeFourier111
    exact tsum_mul_tsum_of_summable_norm (hsn z) (hsn z)
  have hprod : Summable (fun pq : Nat.Primes × Nat.Primes =>
      Real.exp (-((pq.1 : ℕ) : ℝ) / N) * Real.exp (-((pq.2 : ℕ) : ℝ) / N)) :=
    hsa.mul_of_nonneg hsa (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hcf : c = fun pq : Nat.Primes × Nat.Primes =>
      ∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((Real.exp (-((pq.1 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.1 : ℕ)) : ℝ) * Complex.I)) *
          ((Real.exp (-((pq.2 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.2 : ℕ)) : ℝ) * Complex.I)) * F z :=
    funext fun pq => (hc pq).symm
  rw [hcf]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun pq _ => Real.exp (-((pq.1 : ℕ) : ℝ) / N) * Real.exp (-((pq.2 : ℕ) : ℝ) / N) * B)
    (fun pq => ?_) (fun pq => ?_) ?_ ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine Filter.Eventually.of_forall fun z _ => ?_
    rw [norm_mul, norm_mul, hnorm, hnorm]
    exact mul_le_mul_of_nonneg_left (hB z)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  · exact Filter.Eventually.of_forall fun z _ => hprod.mul_right B
  · exact continuous_const.intervalIntegrable _ _
  · refine Filter.Eventually.of_forall fun z _ => ?_
    rw [hsq z]
    exact ((summable_mul_of_summable_norm (hsn z) (hsn z)).hasSum).mul_right (F z)

/-- The circle energy as a series. Over one period the squared damped prime series of
P0093 page 154 against a trigonometric polynomial is the damped sum over ordered pairs of
primes of the coefficient at the frequency p plus q. Parseval step of P0093 page 162
equation 7.4. -/
theorem circle_energy_hasSum1129 (N : ℕ) (hN : 1 ≤ N) (s : Finset ℤ) (w : ℤ → ℂ) :
    HasSum (fun pq : Nat.Primes × Nat.Primes =>
        (Real.exp (-((pq.1 : ℕ) : ℝ) / N) : ℂ) * (Real.exp (-((pq.2 : ℕ) : ℝ) / N) : ℂ) *
          (if (((pq.1 : ℕ) + (pq.2 : ℕ) : ℕ) : ℤ) ∈ s
            then w (((pq.1 : ℕ) + (pq.2 : ℕ) : ℕ) : ℤ) else 0))
      (∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ), primeFourier111 N z ^ 2 *
        ∑ n ∈ s, w n * Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)) := by
  have hFc : Continuous (fun z : ℝ =>
      ∑ n ∈ s, w n * Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)) :=
    continuous_finsetSum _ (fun n _ => continuous_const.mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)))
  have hB : ∀ z : ℝ,
      ‖∑ n ∈ s, w n * Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤
        ∑ n ∈ s, ‖w n‖ := by
    intro z
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine prime_square_termwise1129 N hN _ hFc _ hB _ ?_
  intro pq
  rw [← phase_pair_coefficient1129 s w pq.1 pq.2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z _ => ?_
  ring

/-- A series of real terms cast to the complex numbers, with nonnegative terms, has every
finite partial sum at most the norm of its sum. -/
theorem partial_sum_le_norm1129 {ι : Type*} (c : ι → ℂ) (r : ι → ℝ)
    (hcr : ∀ i, c i = ((r i : ℝ) : ℂ)) (I : ℂ) (h : HasSum c I) (hr : ∀ i, 0 ≤ r i)
    (s : Finset ι) : ∑ i ∈ s, r i ≤ ‖I‖ := by
  have hc : c = fun i => ((r i : ℝ) : ℂ) := funext hcr
  rw [hc] at h
  have h1 : HasSum (fun i => (((r i : ℝ) : ℂ)).re) I.re := ((Complex.hasSum_iff _ _).mp h).1
  simp only [Complex.ofReal_re] at h1
  exact (sum_le_hasSum s (fun i _ => hr i) h1).trans (Complex.re_le_norm I)

/-- Proved twin of the LEAF fejer_circle_energy1129, the circle energy of the plain Fejer
test polynomial, with the constant 1 over 4608. Refutation route for the shoulder step of
P0093 pages 159 to 161 at modulus 1; Chebyshev lower bound from Mathlib. -/
theorem fejer_circle_energy_proved1129 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      κ * (N : ℝ) ^ 2 / Real.log N ^ 2 ≤
        ‖∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
          primeFourier111 N z ^ 2 *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ := by
  refine ⟨1 / 4608, by norm_num, ?_⟩
  filter_upwards [fejer1129_eventually 50 (by norm_num), eventually_ge_atTop 8]
    with N hfacts hN8
  obtain ⟨hl1, hbig⟩ := hfacts
  have hN1 : 1 ≤ N := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsum := circle_energy_hasSum1129 N hN1 (Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun n => ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ))
  set T : Finset Nat.Primes := Finset.subtype Nat.Prime (Finset.range (N / 4 + 1)) with hT
  have hpart := partial_sum_le_norm1129 _
    (fun pq : Nat.Primes × Nat.Primes =>
      Real.exp (-((pq.1 : ℕ) : ℝ) / N) * Real.exp (-((pq.2 : ℕ) : ℝ) / N) *
        (if (((pq.1 : ℕ) + (pq.2 : ℕ) : ℕ) : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
          then (1 - |((((pq.1 : ℕ) + (pq.2 : ℕ) : ℕ) : ℤ) : ℝ)| / (N : ℝ)) else 0))
    (by
      intro pq
      split_ifs <;> push_cast <;> ring)
    _ hsum
    (by
      intro pq
      refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_
      split_ifs with h
      · exact (fejer_weight_bounds1129 N hN1 _ h).1
      · exact le_rfl)
    (T ×ˢ T)
  have he3 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hexp : ∀ p : ℕ, 4 * p ≤ N → (1 / 3 : ℝ) ≤ Real.exp (-(p : ℝ) / N) := by
    intro p hp
    refine he3.trans (Real.exp_le_exp.mpr ?_)
    have hpr : (4 : ℝ) * p ≤ N := by exact_mod_cast hp
    rw [le_div_iff₀ hNp]
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hlow : ∀ pq ∈ T ×ˢ T, (1 / 18 : ℝ) ≤
      Real.exp (-((pq.1 : ℕ) : ℝ) / N) * Real.exp (-((pq.2 : ℕ) : ℝ) / N) *
        (if (((pq.1 : ℕ) + (pq.2 : ℕ) : ℕ) : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
          then (1 - |((((pq.1 : ℕ) + (pq.2 : ℕ) : ℕ) : ℤ) : ℝ)| / (N : ℝ)) else 0) := by
    intro pq hpq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpq
    have h1' : (pq.1 : ℕ) < N / 4 + 1 := Finset.mem_range.mp (Finset.mem_subtype.mp h1)
    have h2' : (pq.2 : ℕ) < N / 4 + 1 := Finset.mem_range.mp (Finset.mem_subtype.mp h2)
    have hp4 : 4 * (pq.1 : ℕ) ≤ N := by omega
    have hq4 : 4 * (pq.2 : ℕ) ≤ N := by omega
    have hmem : (((pq.1 : ℕ) + (pq.2 : ℕ) : ℕ) : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      Finset.mem_Icc.mpr ⟨by push_cast; omega, by push_cast; omega⟩
    rw [if_pos hmem]
    have ha := hexp _ hp4
    have hb := hexp _ hq4
    have hcast : ((((pq.1 : ℕ) + (pq.2 : ℕ) : ℕ) : ℤ) : ℝ) =
        ((pq.1 : ℕ) : ℝ) + ((pq.2 : ℕ) : ℝ) := by push_cast; ring
    have hp4r : (4 : ℝ) * ((pq.1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hp4
    have hq4r : (4 : ℝ) * ((pq.2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hq4
    have hp0 : (0 : ℝ) ≤ ((pq.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ ((pq.2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hw : (1 / 2 : ℝ) ≤
        1 - |((((pq.1 : ℕ) + (pq.2 : ℕ) : ℕ) : ℤ) : ℝ)| / (N : ℝ) := by
      rw [hcast, abs_of_nonneg (by linarith)]
      have : (((pq.1 : ℕ) : ℝ) + ((pq.2 : ℕ) : ℝ)) / (N : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hNp]
        linarith
      linarith
    calc (1 / 18 : ℝ) = 1 / 3 * (1 / 3) * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul ha hb (by norm_num) (Real.exp_pos _).le) hw
          (by norm_num) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hcardsum := Finset.card_nsmul_le_sum (T ×ˢ T) _ (1 / 18 : ℝ) hlow
  have hcardT : (T.card : ℝ) = (Nat.primeCounting (N / 4) : ℝ) := by
    have h2 : Nat.primeCounting (N / 4) =
        ((Finset.range (N / 4 + 1)).filter Nat.Prime).card := by
      simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have h3 : T.card = ((Finset.range (N / 4 + 1)).filter Nat.Prime).card :=
      Finset.card_subtype Nat.Prime _
    rw [h2, h3]
  rw [nsmul_eq_mul, Finset.card_product, Nat.cast_mul, hcardT] at hcardsum
  -- Chebyshev at M = N / 4
  set M : ℕ := N / 4 with hM
  set ℓ : ℝ := Real.log (N : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hM8 : (N : ℝ) ≤ 8 * (M : ℝ) := by
    have : N ≤ 8 * M := by omega
    exact_mod_cast this
  have hM1 : (M : ℝ) + 1 ≤ N := by
    have : M + 1 ≤ N := by omega
    exact_mod_cast this
  have hM2 : (2 : ℝ) ≤ M := by
    have : 2 ≤ M := by omega
    exact_mod_cast this
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hlogMle : Real.log (M : ℝ) ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
  have hlogM1 : Real.log ((M : ℝ) + 1) ≤ ℓ := Real.log_le_log (by linarith) hM1
  have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hℓsq : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hnum : (M : ℝ) / 2 ≤ (M : ℝ) * Real.log 2 - Real.log ((M : ℝ) + 1) := by
    have h1 : (M : ℝ) * 0.69 ≤ (M : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2 (by linarith)
    linarith
  have hpi : (N : ℝ) / (16 * ℓ) ≤ (Nat.primeCounting M : ℝ) := by
    calc (N : ℝ) / (16 * ℓ) ≤ ((M : ℝ) / 2) / ℓ := by
          rw [div_le_div_iff₀ (by positivity) hℓ0]
          have := mul_le_mul_of_nonneg_right hM8 hℓ0.le
          nlinarith
      _ ≤ ((M : ℝ) / 2) / Real.log (M : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogM hlogMle
      _ ≤ ((M : ℝ) * Real.log 2 - Real.log ((M : ℝ) + 1)) / Real.log (M : ℝ) := by
          rw [div_le_div_iff₀ hlogM hlogM]
          exact mul_le_mul_of_nonneg_right hnum hlogM.le
      _ ≤ (Nat.primeCounting M : ℝ) := Chebyshev.pi_ge M
  have hY0 : 0 ≤ (N : ℝ) / (16 * ℓ) := by positivity
  have hYP := pow_le_pow_left₀ hY0 hpi 2
  have e : 1 / 4608 * (N : ℝ) ^ 2 / ℓ ^ 2 = ((N : ℝ) / (16 * ℓ)) ^ 2 * (1 / 18) := by
    field_simp
    norm_num
  rw [e]
  have h3 : ((N : ℝ) / (16 * ℓ)) ^ 2 * (1 / 18) ≤
      (Nat.primeCounting M : ℝ) * (Nat.primeCounting M : ℝ) * (1 / 18) := by
    nlinarith
  exact h3.trans (hcardsum.trans hpart)

/-- The proved twin has the type of the LEAF fejer_circle_energy1129, checked by the
kernel. -/
theorem fejer_circle_energy_twin1129 : type_of% fejer_circle_energy1129 :=
  fejer_circle_energy_proved1129

end LeanLab.Linnik1951.FALSEshoulder1622

#print axioms LeanLab.Linnik1951.FALSEshoulder1622.phase_period_integral1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.phase_pair_coefficient1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.prime_square_termwise1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.circle_energy_hasSum1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.fejer_circle_energy_proved1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.fejer_circle_energy_twin1129
