/-
FALSE_local_arc_shoulder1622_arc_mean_value. AI wrote the Lean code. Binary Goldbach is open.

Split of a refutation. The leaf local_arc_shoulder1622_arc_mean_value of
SPLIT_local_arc_shoulder1622.lean is suspected false, and this file reduces its refutation
to one averaged lower bound, a LEAF below. The leaf file is not imported; its conclusion is
copied verbatim as a negated Prop. Unit S7-05 of route burst 20261124.

Why it fails. At modulus 1 the arc integral localArc1622 N 1 n is the modulus 1 piece of
the binary main term, of size about N over log squared N for n near N; an FFT evaluation
gave about 0.4 N over log squared N at N equal to 10^4, 10^5 and 10^6. The leaf allows only
about N^{13/14} log^13 N, which is smaller once log N is beyond about 1500.

Refutation route, unconditional and elementary, for the LEAF arc_average_lower1622:
1. Pairing. For weights h supported on n at most N, the sum of h n times localArc1622 N 1 n
   is the arc integral of S squared times H, with S the damped prime series and H the
   trigonometric polynomial with coefficients h.
2. Choice of H. H is the conjugate square of A, the damped prime series cut at N over 2
   minus M, times the Fejer kernel of degree M equal to about the square root of N; all
   frequencies are at most N and all coefficients are nonnegative, with sum about M N^2.
3. Circle energy. Over the whole circle the pairing has only nonnegative terms and is at
   least the fourth moment of A against the Fejer kernel, which on the window of half width
   1 over 8 N is at least a constant times M N^3 over log^4 N, by Chebyshev's lower bound.
4. Off arc. Off the arc of half width N^{-1/7} the Fejer kernel is at most N^{2/7} over 4 M,
   and Parseval bounds the rest by N^3 over log N times that, which is smaller.
Dividing by the coefficient sum gives the leaf with a constant over log^4 N.
-/
import LeanLab.Linnik1951.Data491
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LeanLab.Linnik1951.FALSEshoulder1622

open Filter Asymptotics LeanLab.Linnik1951
open scoped Topology

private theorem fejer1129_eventually (K : ℝ) (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) ∧ K * Real.log (N : ℝ) ^ 2 < (N : ℝ) := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h0 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1
  have hlo := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1)
  have hb := hlo.bound (show 0 < 1 / (K + 1) by positivity)
  filter_upwards [hcast.eventually hb, h0] with N hN hl1
  have hne : (N : ℝ) ≠ 0 := by
    intro h
    rw [h, Real.log_zero] at hl1
    linarith
  have hNpos : (0 : ℝ) < N := lt_of_le_of_ne (Nat.cast_nonneg N) (Ne.symm hne)
  have hl2 : 0 < Real.log (N : ℝ) ^ 2 := pow_pos (by linarith) 2
  have hpow : Real.log (N : ℝ) ^ (2 : ℝ) = Real.log (N : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 2
  rw [hpow, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hNpos,
    abs_of_pos hl2] at hN
  refine ⟨hl1, ?_⟩
  have hd : 0 < K + 1 := by positivity
  have h6 : (K + 1) * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd] at hN
    linarith
  nlinarith

private theorem fejer_weight_bounds1129 (N : ℕ) (hN : 1 ≤ N) (n : ℤ)
    (hn : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    0 ≤ 1 - |(n : ℝ)| / (N : ℝ) ∧ 1 - |(n : ℝ)| / (N : ℝ) ≤ 1 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  have h1' : -(N : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
  have habs : |(n : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨h1', h2'⟩
  have hd : |(n : ℝ)| / (N : ℝ) ≤ 1 := (div_le_one hNp).mpr habs
  have hd0 : 0 ≤ |(n : ℝ)| / (N : ℝ) := div_nonneg (abs_nonneg _) hNp.le
  constructor <;> linarith

private theorem fejer_weight_sum1129 (N : ℕ) (hN : 1 ≤ N) :
    0 < ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - |(n : ℝ)| / (N : ℝ)) ∧
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - |(n : ℝ)| / (N : ℝ)) ≤ 3 * (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · refine Finset.sum_pos' (fun n hn => (fejer_weight_bounds1129 N hN n hn).1) ⟨0, ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg N), Int.natCast_nonneg N⟩
    · simp
  · have h := Finset.sum_le_card_nsmul (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun n : ℤ => 1 - |(n : ℝ)| / (N : ℝ)) 1
      (fun n hn => (fejer_weight_bounds1129 N hN n hn).2)
    have hcard : (((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by
      rw [Int.card_Icc]
      have h2 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [h2]
      push_cast
      ring
    rw [nsmul_eq_mul, mul_one, hcard] at h
    linarith

private theorem phase_period_integral1129 (k : ℤ) :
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

private theorem phase_pair_coefficient1129 (s : Finset ℤ) (w : ℤ → ℂ) (p q : ℕ) :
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

private theorem prime_square_termwise1129 (N : ℕ) (hN : 1 ≤ N) (F : ℝ → ℂ) (hFc : Continuous F)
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

private theorem circle_energy_hasSum1129 (N : ℕ) (hN : 1 ≤ N) (s : Finset ℤ) (w : ℤ → ℂ) :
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

private theorem partial_sum_le_norm1129 {ι : Type*} (c : ι → ℂ) (r : ι → ℝ)
    (hcr : ∀ i, c i = ((r i : ℝ) : ℂ)) (I : ℂ) (h : HasSum c I) (hr : ∀ i, 0 ≤ r i)
    (s : Finset ι) : ∑ i ∈ s, r i ≤ ‖I‖ := by
  have hc : c = fun i => ((r i : ℝ) : ℂ) := funext hcr
  rw [hc] at h
  have h1 : HasSum (fun i => (((r i : ℝ) : ℂ)).re) I.re := ((Complex.hasSum_iff _ _).mp h).1
  simp only [Complex.ofReal_re] at h1
  exact (sum_le_hasSum s (fun i _ => hr i) h1).trans (Complex.re_le_norm I)

private theorem fejer_circle_energy_proved1129 :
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

private theorem sum_Icc_symm1129 (N : ℕ) (f : ℤ → ℂ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n =
      f 0 + ∑ k ∈ Finset.range N, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N : ℤ) + 1) (insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have h1 : (-((N : ℤ) + 1)) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have h2 : ((N : ℤ) + 1) ∉ insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert h2, Finset.sum_insert h1, ih, Finset.sum_range_succ]
    ring

private theorem fejer_half_sum1129 (x : ℂ) (N : ℕ) :
    (x - 1) ^ 2 * ∑ k ∈ Finset.range N, ((N : ℂ) - ((k : ℂ) + 1)) * x ^ (k + 1) =
      x ^ (N + 1) - (N : ℂ) * x ^ 2 + ((N : ℂ) - 1) * x := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : ∑ k ∈ Finset.range (N + 1), (((N + 1 : ℕ) : ℂ) - ((k : ℂ) + 1)) * x ^ (k + 1) =
        ∑ k ∈ Finset.range N, ((N : ℂ) - ((k : ℂ) + 1)) * x ^ (k + 1) +
          x * ∑ k ∈ Finset.range N, x ^ k := by
      rw [Finset.sum_range_succ]
      have h0 : (((N + 1 : ℕ) : ℂ) - ((N : ℂ) + 1)) = 0 := by push_cast; ring
      rw [h0, zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    have hg : (∑ k ∈ Finset.range N, x ^ k) * (x - 1) = x ^ N - 1 := geom_sum_mul x N
    rw [hsplit]
    push_cast
    linear_combination ih + x * (x - 1) * hg

private theorem fejer_identity1129 (x y : ℂ) (hxy : x * y = 1) (N : ℕ) :
    (x - 1) * (y - 1) * ((N : ℂ) +
        ∑ k ∈ Finset.range N, ((N : ℂ) - ((k : ℂ) + 1)) * (x ^ (k + 1) + y ^ (k + 1))) =
      2 - x ^ N - y ^ N := by
  have hx := fejer_half_sum1129 x N
  have hy := fejer_half_sum1129 y N
  have e1 : y * x ^ (N + 1) = x ^ N := by
    rw [pow_succ]
    linear_combination x ^ N * hxy
  have e2 : x * y ^ (N + 1) = y ^ N := by
    rw [pow_succ]
    linear_combination y ^ N * hxy
  have hsum : ∑ k ∈ Finset.range N, ((N : ℂ) - ((k : ℂ) + 1)) * (x ^ (k + 1) + y ^ (k + 1)) =
      ∑ k ∈ Finset.range N, ((N : ℂ) - ((k : ℂ) + 1)) * x ^ (k + 1) +
        ∑ k ∈ Finset.range N, ((N : ℂ) - ((k : ℂ) + 1)) * y ^ (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum]
  generalize ∑ k ∈ Finset.range N, ((N : ℂ) - ((k : ℂ) + 1)) * x ^ (k + 1) = Hx at hx ⊢
  generalize ∑ k ∈ Finset.range N, ((N : ℂ) - ((k : ℂ) + 1)) * y ^ (k + 1) = Hy at hy ⊢
  linear_combination (-y) * hx + (-x) * hy - e1 - e2 +
    ((x - 1) * Hx + (y - 1) * Hy + (N : ℂ) * x + (N : ℂ) * y - (N : ℂ) + 2) * hxy

private theorem fejer_fold1129 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    (N : ℂ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I) =
      (N : ℂ) + ∑ k ∈ Finset.range N, ((N : ℂ) - ((k : ℂ) + 1)) *
        (Complex.exp (((2 * Real.pi * z : ℝ) : ℂ) * Complex.I) ^ (k + 1) +
          Complex.exp (((-(2 * Real.pi * z) : ℝ) : ℂ) * Complex.I) ^ (k + 1)) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [sum_Icc_symm1129, mul_add, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have a1 : |((((k : ℤ) + 1 : ℤ)) : ℝ)| = (k : ℝ) + 1 := by
      push_cast
      exact abs_of_nonneg hk0
    have a2 : |(((-((k : ℤ) + 1) : ℤ)) : ℝ)| = (k : ℝ) + 1 := by
      push_cast
      rw [abs_neg]
      exact abs_of_nonneg hk0
    have e1 : Complex.exp (((2 * Real.pi * ((((k : ℤ) + 1 : ℤ)) : ℝ) * z : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * z : ℝ) : ℂ) * Complex.I) ^ (k + 1) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have e2 : Complex.exp (((2 * Real.pi * (((-((k : ℤ) + 1) : ℤ)) : ℝ) * z : ℝ) : ℂ) *
          Complex.I) =
        Complex.exp (((-(2 * Real.pi * z) : ℝ) : ℂ) * Complex.I) ^ (k + 1) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have w : (N : ℂ) * ((1 - ((k : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) = (N : ℂ) - ((k : ℂ) + 1) := by
      push_cast
      field_simp
    rw [a1, a2, e1, e2]
    linear_combination
      (Complex.exp (((2 * Real.pi * z : ℝ) : ℂ) * Complex.I) ^ (k + 1) +
        Complex.exp (((-(2 * Real.pi * z) : ℝ) : ℂ) * Complex.I) ^ (k + 1)) * w

private theorem fejer_pointwise_bound1129 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) (hz : |z| ≤ 1 / 2)
    (hz0 : z ≠ 0) :
    ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤
      1 / (4 * (N : ℝ) * z ^ 2) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hfold := fejer_fold1129 N hN z
  set F : ℂ := ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I) with hF
  set X : ℂ := Complex.exp (((2 * Real.pi * z : ℝ) : ℂ) * Complex.I) with hX
  set Y : ℂ := Complex.exp (((-(2 * Real.pi * z) : ℝ) : ℂ) * Complex.I) with hY
  have hXY : X * Y = 1 := by
    rw [hX, hY, ← Complex.exp_add]
    have : ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I +
        ((-(2 * Real.pi * z) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [this, Complex.exp_zero]
  have hXn : ‖X‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hYn : ‖Y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hid := fejer_identity1129 X Y hXY N
  rw [← hfold] at hid
  have hX1 : ‖X - 1‖ = 2 * |Real.sin (Real.pi * z)| := by
    have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * z)
    rw [mul_comm Complex.I] at h
    rw [hX, h, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 2
    ring
  have hsin : 2 * |z| ≤ |Real.sin (Real.pi * z)| := by
    have hpz : |Real.pi * z| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have h := Real.mul_abs_le_abs_sin hpz
    rw [abs_mul, abs_of_pos Real.pi_pos] at h
    have e : 2 / Real.pi * (Real.pi * |z|) = 2 * |z| := by
      field_simp
    linarith
  have hY1 : ‖Y - 1‖ = ‖X - 1‖ := by
    have e : Y - 1 = -(X - 1) * Y := by linear_combination hXY
    rw [e, norm_mul, norm_neg, hYn, mul_one]
  have hnorm : ‖X - 1‖ * ‖X - 1‖ * ((N : ℝ) * ‖F‖) ≤ 4 := by
    have h := congrArg norm hid
    rw [norm_mul, norm_mul, norm_mul, hY1, Complex.norm_natCast] at h
    rw [h]
    calc ‖2 - X ^ N - Y ^ N‖ ≤ ‖(2 : ℂ) - X ^ N‖ + ‖Y ^ N‖ := norm_sub_le _ _
      _ ≤ ‖(2 : ℂ)‖ + ‖X ^ N‖ + ‖Y ^ N‖ := by
          have := norm_sub_le (2 : ℂ) (X ^ N)
          linarith
      _ = 4 := by
          have h2 : ‖(2 : ℂ)‖ = 2 := by simp
          simp only [norm_pow, hXn, hYn, one_pow, h2]
          norm_num
  have hz2 : 0 < z ^ 2 := by positivity
  have hF0 : 0 ≤ ‖F‖ := norm_nonneg _
  have hXlow : 4 * |z| ≤ ‖X - 1‖ := by rw [hX1]; linarith
  have h16 : 16 * z ^ 2 ≤ ‖X - 1‖ * ‖X - 1‖ := by
    have h0 : 0 ≤ 4 * |z| := by positivity
    have := mul_le_mul hXlow hXlow h0 (h0.trans hXlow)
    have e : 4 * |z| * (4 * |z|) = 16 * z ^ 2 := by
      rw [← sq_abs z]
      ring
    linarith
  have hmain : 16 * z ^ 2 * ((N : ℝ) * ‖F‖) ≤ 4 :=
    (mul_le_mul_of_nonneg_right h16 (by positivity)).trans hnorm
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private theorem prime_normsq_hasSum1129 (N : ℕ) (hN : 1 ≤ N) :
    HasSum (fun pq : Nat.Primes × Nat.Primes =>
        Real.exp (-((pq.1 : ℕ) : ℝ) / N) * Real.exp (-((pq.2 : ℕ) : ℝ) / N) *
          (if (((pq.2 : ℕ) : ℤ) - ((pq.1 : ℕ) : ℤ)) = 0 then (1 : ℝ) else 0))
      (∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ), ‖primeFourier111 N z‖ ^ 2) := by
  have hsa : Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N)) :=
    (damping_summable111 N hN).comp_injective Nat.Primes.coe_nat_injective
  have hnorm : ∀ (p : Nat.Primes) (z : ℝ),
      ‖(Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) *
        Complex.exp ((-(2 * Real.pi * z * (p : ℕ)) : ℝ) * Complex.I)‖ =
          Real.exp (-((p : ℕ) : ℝ) / N) := by
    intro p z
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hnormc : ∀ (p : Nat.Primes) (z : ℝ),
      ‖(starRingEnd ℂ) ((Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) *
        Complex.exp ((-(2 * Real.pi * z * (p : ℕ)) : ℝ) * Complex.I))‖ =
          Real.exp (-((p : ℕ) : ℝ) / N) := by
    intro p z
    rw [RCLike.norm_conj]
    exact hnorm p z
  have hsn : ∀ z : ℝ, Summable (fun p : Nat.Primes =>
      ‖(Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) *
        Complex.exp ((-(2 * Real.pi * z * (p : ℕ)) : ℝ) * Complex.I)‖) := by
    intro z
    simp only [hnorm]
    exact hsa
  have hsnc : ∀ z : ℝ, Summable (fun p : Nat.Primes =>
      ‖(starRingEnd ℂ) ((Real.exp (-((p : ℕ) : ℝ) / N) : ℂ) *
        Complex.exp ((-(2 * Real.pi * z * (p : ℕ)) : ℝ) * Complex.I))‖) := by
    intro z
    simp only [hnormc]
    exact hsa
  have hsq : ∀ z : ℝ, primeFourier111 N z * (starRingEnd ℂ) (primeFourier111 N z) =
      ∑' pq : Nat.Primes × Nat.Primes,
        ((Real.exp (-((pq.1 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.1 : ℕ)) : ℝ) * Complex.I)) *
          (starRingEnd ℂ) ((Real.exp (-((pq.2 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.2 : ℕ)) : ℝ) * Complex.I)) := by
    intro z
    unfold primeFourier111
    rw [Complex.conj_tsum]
    exact tsum_mul_tsum_of_summable_norm (hsn z) (hsnc z)
  have hprod : Summable (fun pq : Nat.Primes × Nat.Primes =>
      Real.exp (-((pq.1 : ℕ) : ℝ) / N) * Real.exp (-((pq.2 : ℕ) : ℝ) / N)) :=
    hsa.mul_of_nonneg hsa (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hdom : HasSum (fun pq : Nat.Primes × Nat.Primes =>
      ∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((Real.exp (-((pq.1 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.1 : ℕ)) : ℝ) * Complex.I)) *
          (starRingEnd ℂ) ((Real.exp (-((pq.2 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.2 : ℕ)) : ℝ) * Complex.I)))
      (∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
        primeFourier111 N z * (starRingEnd ℂ) (primeFourier111 N z)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun pq _ => Real.exp (-((pq.1 : ℕ) : ℝ) / N) * Real.exp (-((pq.2 : ℕ) : ℝ) / N))
      (fun pq => ?_) (fun pq => ?_) ?_ ?_ ?_
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine Filter.Eventually.of_forall fun z _ => ?_
      rw [norm_mul, hnorm, hnormc]
    · exact Filter.Eventually.of_forall fun z _ => hprod
    · exact continuous_const.intervalIntegrable _ _
    · refine Filter.Eventually.of_forall fun z _ => ?_
      rw [hsq z]
      exact (summable_mul_of_summable_norm (hsn z) (hsnc z)).hasSum
  have hterm : ∀ pq : Nat.Primes × Nat.Primes,
      ∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((Real.exp (-((pq.1 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.1 : ℕ)) : ℝ) * Complex.I)) *
          (starRingEnd ℂ) ((Real.exp (-((pq.2 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.2 : ℕ)) : ℝ) * Complex.I)) =
        ((Real.exp (-((pq.1 : ℕ) : ℝ) / N) * Real.exp (-((pq.2 : ℕ) : ℝ) / N) *
          (if (((pq.2 : ℕ) : ℤ) - ((pq.1 : ℕ) : ℤ)) = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    intro pq
    have hpt : ∀ z : ℝ,
        ((Real.exp (-((pq.1 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.1 : ℕ)) : ℝ) * Complex.I)) *
          (starRingEnd ℂ) ((Real.exp (-((pq.2 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.2 : ℕ)) : ℝ) * Complex.I)) =
        ((Real.exp (-((pq.1 : ℕ) : ℝ) / N) : ℂ) * (Real.exp (-((pq.2 : ℕ) : ℝ) / N) : ℂ)) *
          Complex.exp (((2 * Real.pi * (((((pq.2 : ℕ) : ℤ) - ((pq.1 : ℕ) : ℤ) : ℤ)) : ℝ) * z : ℝ) : ℂ) *
            Complex.I) := by
      intro z
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    refine (intervalIntegral.integral_congr (fun z _ => hpt z)).trans ?_
    rw [intervalIntegral.integral_const_mul, phase_period_integral1129]
    split_ifs <;> push_cast <;> ring
  have hfun : (fun pq : Nat.Primes × Nat.Primes =>
      ∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
        ((Real.exp (-((pq.1 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.1 : ℕ)) : ℝ) * Complex.I)) *
          (starRingEnd ℂ) ((Real.exp (-((pq.2 : ℕ) : ℝ) / N) : ℂ) *
            Complex.exp ((-(2 * Real.pi * z * (pq.2 : ℕ)) : ℝ) * Complex.I))) =
      fun pq : Nat.Primes × Nat.Primes =>
        ((Real.exp (-((pq.1 : ℕ) : ℝ) / N) * Real.exp (-((pq.2 : ℕ) : ℝ) / N) *
          (if (((pq.2 : ℕ) : ℤ) - ((pq.1 : ℕ) : ℤ)) = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) :=
    funext hterm
  rw [hfun] at hdom
  have hint : (∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
      primeFourier111 N z * (starRingEnd ℂ) (primeFourier111 N z)) =
      ((∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ), ‖primeFourier111 N z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hint] at hdom
  exact Complex.hasSum_ofReal.mp hdom

private theorem prime_mean_square_le1129 (N : ℕ) (hN : 1 ≤ N) :
    (∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ), ‖primeFourier111 N z‖ ^ 2) ≤ (N : ℝ) + 1 := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsa : Summable (fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N)) :=
    (damping_summable111 N hN).comp_injective Nat.Primes.coe_nat_injective
  have ha0 : ∀ p : Nat.Primes, 0 ≤ Real.exp (-((p : ℕ) : ℝ) / N) := fun _ => (Real.exp_pos _).le
  have ha1 : ∀ p : Nat.Primes, Real.exp (-((p : ℕ) : ℝ) / N) ≤ 1 := by
    intro p
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  -- the geometric series
  have hr0 : 0 ≤ Real.exp (-1 / (N : ℝ)) := (Real.exp_pos _).le
  have hrle : Real.exp (-1 / (N : ℝ)) ≤ (N : ℝ) / ((N : ℝ) + 1) := by
    rw [show -1 / (N : ℝ) = -(1 / (N : ℝ)) by ring, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    have h := Real.add_one_le_exp (1 / (N : ℝ))
    have e : ((N : ℝ) / ((N : ℝ) + 1))⁻¹ = 1 / (N : ℝ) + 1 := by
      field_simp
      ring
    rw [e]
    exact h
  have hfrac : (N : ℝ) / ((N : ℝ) + 1) = 1 - ((N : ℝ) + 1)⁻¹ := by
    field_simp
    ring
  have hinvpos : 0 < ((N : ℝ) + 1)⁻¹ := by positivity
  have hr1 : Real.exp (-1 / (N : ℝ)) < 1 := by linarith
  have hgeo := hasSum_geometric_of_lt_one hr0 hr1
  have hgeo' : HasSum (fun n : ℕ => Real.exp (-(n : ℝ) / N)) (1 - Real.exp (-1 / (N : ℝ)))⁻¹ := by
    have e : (fun n : ℕ => Real.exp (-(n : ℝ) / N)) =
        fun n : ℕ => Real.exp (-1 / (N : ℝ)) ^ n := by
      funext n
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [e]
    exact hgeo
  have hgeole : (1 - Real.exp (-1 / (N : ℝ)))⁻¹ ≤ (N : ℝ) + 1 := by
    rw [inv_le_comm₀ (by linarith) (by positivity)]
    linarith
  have hPsum : ∀ P : Finset Nat.Primes,
      ∑ p ∈ P, Real.exp (-((p : ℕ) : ℝ) / N) ≤ (N : ℝ) + 1 := by
    intro P
    have h1 : ∑ p ∈ P, Real.exp (-((p : ℕ) : ℝ) / N) =
        ∑ n ∈ P.image (fun p : Nat.Primes => (p : ℕ)), Real.exp (-(n : ℝ) / N) := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Nat.Primes.coe_nat_injective hab
    rw [h1]
    exact (sum_le_hasSum _ (fun n _ => (Real.exp_pos _).le) hgeo').trans hgeole
  refine hasSum_le_of_sum_le (prime_normsq_hasSum1129 N hN) ?_
  intro s
  have hsub : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) := by
    intro pq hpq
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hpq, Finset.mem_image_of_mem _ hpq⟩
  have hterm0 : ∀ pq : Nat.Primes × Nat.Primes, 0 ≤
      Real.exp (-((pq.1 : ℕ) : ℝ) / N) * Real.exp (-((pq.2 : ℕ) : ℝ) / N) *
        (if (((pq.2 : ℕ) : ℤ) - ((pq.1 : ℕ) : ℤ)) = 0 then (1 : ℝ) else 0) := by
    intro pq
    refine mul_nonneg (mul_nonneg (ha0 _) (ha0 _)) ?_
    split_ifs <;> norm_num
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun pq _ _ => hterm0 pq)).trans ?_
  rw [Finset.sum_product]
  refine (Finset.sum_le_sum (g := fun p : Nat.Primes => Real.exp (-((p : ℕ) : ℝ) / N))
    ?_).trans (hPsum _)
  intro p _
  have hcond : ∀ q : Nat.Primes, ((((q : ℕ) : ℤ) - ((p : ℕ) : ℤ)) = 0) ↔ q = p := by
    intro q
    rw [sub_eq_zero, Nat.cast_inj]
    exact Nat.Primes.coe_nat_inj q p
  simp only [hcond, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs
  · have := ha0 p
    have := ha1 p
    nlinarith
  · exact ha0 p

private theorem fejer_off_arc_tail_proved1129 :
    ∀ᶠ N : ℕ in atTop,
      ‖∫ z in -(1 / 2 : ℝ)..-(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          primeFourier111 N z ^ 2 *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ +
        ‖∫ z in (1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / 2 : ℝ),
          primeFourier111 N z ^ 2 *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤ (N : ℝ) := by
  filter_upwards [eventually_ge_atTop 128] with N hN128
  have hN1 : 1 ≤ N := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set t : ℝ := (N : ℝ) ^ (1 / 7 : ℝ) with ht
  have ht7 : t ^ 7 = (N : ℝ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hNp.le]
    norm_num
  have ht0 : 0 < t := Real.rpow_pos_of_pos hNp _
  have ht2 : 2 ≤ t := by
    by_contra hlt
    rw [not_le] at hlt
    have h := pow_lt_pow_left₀ hlt ht0.le (by norm_num : (7 : ℕ) ≠ 0)
    rw [ht7] at h
    have h128 : (128 : ℝ) ≤ N := by exact_mod_cast hN128
    norm_num at h
    linarith
  have htN : t ^ 2 ≤ (N : ℝ) := by
    rw [← ht7]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  set δ : ℝ := 1 / (((1 : ℕ) : ℝ) * t) with hδ
  have hδe : δ = 1 / t := by rw [hδ]; norm_num
  have hδ0 : 0 < δ := by rw [hδe]; positivity
  have hδhalf : δ ≤ 1 / 2 := by
    rw [hδe]
    exact one_div_le_one_div_of_le (by norm_num) ht2
  have hδN : 1 ≤ (N : ℝ) * δ ^ 2 := by
    rw [hδe, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have hS := continuous_prime_fourier111 N hN1
  have hSn : Continuous (fun z : ℝ => ‖primeFourier111 N z‖ ^ 2) := (hS.norm).pow 2
  have hg : Continuous (fun z : ℝ => 1 / 4 * ‖primeFourier111 N z‖ ^ 2) :=
    continuous_const.mul hSn
  -- pointwise bound off the arc
  have hpt : ∀ z : ℝ, δ ≤ |z| → |z| ≤ 1 / 2 →
      ‖primeFourier111 N z ^ 2 *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤
        1 / 4 * ‖primeFourier111 N z‖ ^ 2 := by
    intro z hz1 hz2
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, abs_zero] at hz1
      linarith
    have hF := fejer_pointwise_bound1129 N hN1 z hz2 hz0
    have hzsq : δ ^ 2 ≤ z ^ 2 := by
      rw [← sq_abs z]
      exact pow_le_pow_left₀ hδ0.le hz1 2
    have hNz : 1 ≤ (N : ℝ) * z ^ 2 := hδN.trans (mul_le_mul_of_nonneg_left hzsq hNp.le)
    have hquarter : 1 / (4 * (N : ℝ) * z ^ 2) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num)
      nlinarith
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hF.trans hquarter) (by positivity)
  have hleft := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun z : ℝ => primeFourier111 N z ^ 2 *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))
    (g := fun z : ℝ => 1 / 4 * ‖primeFourier111 N z‖ ^ 2)
    (a := -(1 / 2 : ℝ)) (b := -δ) (by linarith)
    (Filter.Eventually.of_forall fun z hz => by
      have h1 : |z| = -z := abs_of_nonpos (by linarith [hz.2])
      exact hpt z (by rw [h1]; linarith [hz.2]) (by rw [h1]; linarith [hz.1]))
    (hg.intervalIntegrable _ _)
  have hright := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun z : ℝ => primeFourier111 N z ^ 2 *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))
    (g := fun z : ℝ => 1 / 4 * ‖primeFourier111 N z‖ ^ 2)
    (a := δ) (b := (1 / 2 : ℝ)) hδhalf
    (Filter.Eventually.of_forall fun z hz => by
      have h1 : |z| = z := abs_of_nonneg (by linarith [hz.1])
      exact hpt z (by rw [h1]; linarith [hz.1]) (by rw [h1]; linarith [hz.2]))
    (hg.intervalIntegrable _ _)
  have i1 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / 2 : ℝ)) (-δ))
    (hg.intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ)
  have i2 := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / 2 : ℝ)) δ)
    (hg.intervalIntegrable (μ := MeasureTheory.volume) δ (1 / 2 : ℝ))
  have hmid : 0 ≤ ∫ z in (-δ)..δ, 1 / 4 * ‖primeFourier111 N z‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun z _ => by positivity)
  have hfull : (∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ), 1 / 4 * ‖primeFourier111 N z‖ ^ 2) =
      1 / 4 * ∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ), ‖primeFourier111 N z‖ ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have hms := prime_mean_square_le1129 N hN1
  linarith

private theorem arc_fejer_lower1129 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      κ * (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - |(n : ℝ)| / (N : ℝ))) * (N : ℝ) /
          Real.log N ^ 4 ≤
        ‖∫ z in -(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          primeFourier111 N z ^ 2 *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ := by
  obtain ⟨κ, hκ, hcirc⟩ := fejer_circle_energy_proved1129
  refine ⟨κ / 6, by positivity, ?_⟩
  filter_upwards [hcirc, fejer_off_arc_tail_proved1129, fejer1129_eventually (2 / κ) (by positivity),
    eventually_ge_atTop 1] with N hC hT hfacts hN1
  obtain ⟨hl1, hbig⟩ := hfacts
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hS := continuous_prime_fourier111 N hN1
  have hf : Continuous (fun z : ℝ => primeFourier111 N z ^ 2 *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)) :=
    (hS.pow 2).mul (continuous_finsetSum _ (fun n _ => continuous_const.mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const))))
  set δ : ℝ := 1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) with hδ
  have i1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / 2 : ℝ)) (-δ)) (hf.intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ)
  have i2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / 2 : ℝ)) δ) (hf.intervalIntegrable (μ := MeasureTheory.volume) δ (1 / 2 : ℝ))
  rw [← i2, ← i1] at hC
  have hn3 := norm_add₃_le
    (a := ∫ z in -(1 / 2 : ℝ)..-δ, primeFourier111 N z ^ 2 *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))
    (b := ∫ z in -δ..δ, primeFourier111 N z ^ 2 *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))
    (c := ∫ z in δ..(1 / 2 : ℝ), primeFourier111 N z ^ 2 *
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I))
  obtain ⟨_, hsum3⟩ := fejer_weight_sum1129 N hN1
  set W : ℝ := ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - |(n : ℝ)| / (N : ℝ)) with hW
  set ℓ : ℝ := Real.log (N : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  set X : ℝ := (N : ℝ) ^ 2 / ℓ ^ 2 with hX
  have e0 : κ * (N : ℝ) ^ 2 / ℓ ^ 2 = κ * X := by rw [hX]; ring
  rw [e0] at hC
  have hX4 : (N : ℝ) ^ 2 / ℓ ^ 4 ≤ X :=
    div_le_div_of_nonneg_left (by positivity) hℓ2 (pow_le_pow_right₀ hl1 (by norm_num))
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hNX : (N : ℝ) ≤ κ / 2 * X := by
    have h1 : ℓ ^ 2 ≤ κ / 2 * (N : ℝ) := by
      have h2 : 2 / κ * ℓ ^ 2 ≤ (N : ℝ) := hbig.le
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ κ / 2)
      have e : κ / 2 * (2 / κ * ℓ ^ 2) = ℓ ^ 2 := by field_simp
      linarith
    have h4 : (N : ℝ) * ℓ ^ 2 ≤ κ / 2 * (N : ℝ) ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left h1 hNp.le
      nlinarith
    have e : κ / 2 * X = κ / 2 * (N : ℝ) ^ 2 / ℓ ^ 2 := by rw [hX]; ring
    rw [e, le_div_iff₀ hℓ2]
    exact h4
  have t1 : κ / 6 * W * (N : ℝ) / ℓ ^ 4 ≤ κ / 2 * ((N : ℝ) ^ 2 / ℓ ^ 4) := by
    rw [show κ / 2 * ((N : ℝ) ^ 2 / ℓ ^ 4) = κ / 6 * (3 * (N : ℝ)) * (N : ℝ) / ℓ ^ 4 by ring]
    gcongr
  have t2 : κ / 2 * ((N : ℝ) ^ 2 / ℓ ^ 4) ≤ κ / 2 * X :=
    mul_le_mul_of_nonneg_left hX4 (by positivity)
  -- the tail bound is stated with the literal endpoint; move it to the local `δ`
  have hTδ : ‖∫ z in -(1 / 2 : ℝ)..-δ, primeFourier111 N z ^ 2 *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ +
      ‖∫ z in δ..(1 / 2 : ℝ), primeFourier111 N z ^ 2 *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤ (N : ℝ) := by
    simpa only [hδ] using hT
  -- the goal is stated with the literal endpoint; read it through `δ`
  show κ / 6 * W * (N : ℝ) / ℓ ^ 4 ≤ ‖∫ z in -δ..δ, primeFourier111 N z ^ 2 *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖
  linarith [hC, hn3, hTδ, hNX, t1, t2]

private theorem arc_pairing1622 (N : ℕ) (hN : 1 ≤ N) (s : Finset ℤ) (h : ℤ → ℝ) :
    ∑ n ∈ s, ((h n : ℝ) : ℂ) * localArc1622 N 1 n =
      ∫ z in -(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
        primeFourier111 N z ^ 2 *
          ∑ n ∈ s, ((h n : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I) := by
  have hfilt : (Finset.range 1).filter (fun a => Nat.Coprime a 1) = {0} := by decide
  have hcont : ∀ n : ℤ, Continuous (fun z : ℝ => primeFourier111 N z ^ 2 *
      Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)) := by
    intro n
    exact ((continuous_prime_fourier111 N hN).pow 2).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const))
  unfold localArc1622
  rw [hfilt]
  simp only [Finset.sum_singleton, Nat.cast_zero, zero_div, zero_add]
  have step1 : ∀ n ∈ s, ((h n : ℝ) : ℂ) *
        (∫ z in -(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          primeFourier111 N z ^ 2 *
            Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)) =
      ∫ z in -(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          ((h n : ℝ) : ℂ) * (primeFourier111 N z ^ 2 *
            Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)) := by
    intro n _
    exact (intervalIntegral.integral_const_mul _ _).symm
  rw [Finset.sum_congr rfl step1, ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr ?_
    intro z _
    simp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    ring
  · intro n _
    exact (continuous_const.mul (hcont n)).intervalIntegrable _ _

/-- LEAF: refutation of the shoulder step of pages 159 to 161 at modulus 1, the averaged
singular integral lower bound, steps 1 to 4 of the route in the file header. A nonnegative
average of localArc1622 N 1 n over residuals n at most N has norm at least a constant times
the total weight times N over log^4 N. HARD. -/
theorem arc_average_lower1622 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop, ∃ s : Finset ℤ, ∃ h : ℤ → ℝ,
      (∀ n ∈ s, n ≤ (N : ℤ) ∧ 0 ≤ h n) ∧ 0 < ∑ n ∈ s, h n ∧
        κ * (∑ n ∈ s, h n) * (N : ℝ) / Real.log N ^ 4 ≤
          ‖∑ n ∈ s, ((h n : ℝ) : ℂ) * localArc1622 N 1 n‖ := by
  obtain ⟨κ, hκ, hev⟩ := arc_fejer_lower1129
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  refine ⟨Finset.Icc (-(N : ℤ)) (N : ℤ), fun n : ℤ => 1 - |(n : ℝ)| / (N : ℝ), ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨(Finset.mem_Icc.mp hn).2, (fejer_weight_bounds1129 N hN1 n hn).1⟩
  · exact (fejer_weight_sum1129 N hN1).1
  · rw [arc_pairing1622 N hN1 (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun n : ℤ => 1 - |(n : ℝ)| / (N : ℝ))]
    exact hN

/-- Eventual size facts at the exponent one fourteenth with log to the 17. -/
theorem eventual_facts17 (K : ℝ) (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop,
      K * Real.log N ^ 17 < (N : ℝ) ^ (1 / 14 : ℝ) ∧ (1 : ℝ) ≤ (N : ℝ) ^ (1 / 14 : ℝ) ∧
        (1 : ℝ) < (N : ℝ) := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h3 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ (N : ℝ) ^ (1 / 14 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 14)).comp hcast).eventually_ge_atTop 1
  have h4 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) < (N : ℝ) := hcast.eventually (eventually_gt_atTop 1)
  have h1 : ∀ᶠ N : ℕ in atTop, K * Real.log N ^ 17 < (N : ℝ) ^ (1 / 14 : ℝ) := by
    have hlo := isLittleO_log_rpow_rpow_atTop (17 : ℝ) (by norm_num : (0 : ℝ) < 1 / 14)
    have hb := hlo.bound (show 0 < 1 / (K + 1) by positivity)
    filter_upwards [hcast.eventually hb, hcast.eventually (eventually_gt_atTop (1 : ℝ))]
      with N hN hN1
    have hl : 0 < Real.log N := Real.log_pos hN1
    have hp : 0 < (N : ℝ) ^ (1 / 14 : ℝ) := by positivity
    have hpow : Real.log N ^ (17 : ℝ) = Real.log N ^ (17 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log N) 17
    rw [hpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp,
      abs_of_pos (by positivity : 0 < Real.log N ^ 17)] at hN
    have hd : 0 < K + 1 := by positivity
    have h6 : (K + 1) * Real.log N ^ 17 ≤ (N : ℝ) ^ (1 / 14 : ℝ) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd] at hN
      linarith
    have : 0 < Real.log N ^ 17 := by positivity
    nlinarith
  exact h1.and (h3.and h4) |>.mono fun N h => ⟨h.1, h.2.1, h.2.2⟩

/-- The bound of the leaf at modulus 1 is at most 2 c N log^13 N over N^{1/14}. -/
theorem shoulder_bound_q1_le (c : ℝ) (hc : 0 < c) (N : ℕ) (hN : (1 : ℝ) < N) :
    c * (N : ℝ) * Real.log N ^ 13 *
        (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) ≤
      2 * c * (N : ℝ) * Real.log N ^ 13 / (N : ℝ) ^ (1 / 14 : ℝ) := by
  set σ := (N : ℝ) ^ (1 / 14 : ℝ) with hσ
  have hNr : (0 : ℝ) < N := by linarith
  have hσ1 : 1 ≤ σ := Real.one_le_rpow hN.le (by norm_num)
  have hσpos : 0 < σ := by linarith
  have h7 : (N : ℝ) ^ (1 / 7 : ℝ) = σ ^ 2 := by
    rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
    norm_num
  rw [h7]
  have hsq : Real.sqrt (((1 : ℕ) : ℝ) * σ ^ 2) = σ := by
    rw [Nat.cast_one, one_mul, Real.sqrt_sq hσpos.le]
  rw [hsq]
  have hs1 : 1 / σ ^ 2 ≤ 1 / σ := one_div_le_one_div_of_le hσpos (by nlinarith)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN.le
  have hcoef : 0 ≤ c * (N : ℝ) * Real.log N ^ 13 := by positivity
  calc c * (N : ℝ) * Real.log N ^ 13 * (1 / σ ^ 2 + 1 / σ)
      ≤ c * (N : ℝ) * Real.log N ^ 13 * (1 / σ + 1 / σ) :=
        mul_le_mul_of_nonneg_left (by linarith) hcoef
    _ = 2 * c * (N : ℝ) * Real.log N ^ 13 / σ := by ring

/-- FALSE leaf refuted from the LEAF arc_average_lower1622. The conclusion of
local_arc_shoulder1622_arc_mean_value, copied verbatim, fails: at modulus 1 the averaged arc
integral is at least of order N over log^4 N, while the leaf bound is of order N^{13/14}
times log^13 N. The leaf file is not imported. -/
theorem not_local_arc_shoulder1622_arc_mean_value : ¬ (
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) → ∀ n : ℤ,
        n ≤ N →
        ‖localArc1622 N q n‖ ≤
          c * (N : ℝ) * Real.log N ^ 13 * (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))) := by
  rintro ⟨c, hc, N0, hb⟩
  obtain ⟨κ, hκ, hev⟩ := arc_average_lower1622
  obtain ⟨N, ⟨hlow, hN0⟩, hfin, hσ1, hN1⟩ :=
    ((hev.and (eventually_gt_atTop N0)).and
      (eventual_facts17 (2 * c / κ) (by positivity))).exists
  obtain ⟨s, h, hs, hpos, hge⟩ := hlow
  set ℓ := Real.log N with hℓ
  set σ := (N : ℝ) ^ (1 / 14 : ℝ) with hσ
  have hNr : (0 : ℝ) < N := by linarith
  have hℓ0 : 0 < ℓ := Real.log_pos hN1
  have hσpos : 0 < σ := by linarith
  have hq : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    rw [Nat.cast_one]; exact Real.one_le_rpow hN1.le (by norm_num)
  set B := c * (N : ℝ) * Real.log N ^ 13 *
        (1 / (N : ℝ) ^ (1 / 7 : ℝ) + 1 / Real.sqrt (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))
    with hB
  have hterm : ∀ n ∈ s, ‖((h n : ℝ) : ℂ) * localArc1622 N 1 n‖ ≤ h n * B := by
    intro n hn
    obtain ⟨hnN, hh⟩ := hs n hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (hb N hN0 1 le_rfl hq n hnN) hh
  have hup : ‖∑ n ∈ s, ((h n : ℝ) : ℂ) * localArc1622 N 1 n‖ ≤ (∑ n ∈ s, h n) * B := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_mul]
  have hB2 : B ≤ 2 * c * (N : ℝ) * ℓ ^ 13 / σ := shoulder_bound_q1_le c hc N hN1
  have hchain : κ * (∑ n ∈ s, h n) * (N : ℝ) / ℓ ^ 4 ≤
      (∑ n ∈ s, h n) * (2 * c * (N : ℝ) * ℓ ^ 13 / σ) :=
    hge.trans (hup.trans (mul_le_mul_of_nonneg_left hB2 hpos.le))
  have hℓ4 : 0 < ℓ ^ 4 := by positivity
  rw [div_le_iff₀ hℓ4] at hchain
  have hkey : κ * σ ≤ 2 * c * ℓ ^ 17 := by
    have e1 : (∑ n ∈ s, h n) * (2 * c * (N : ℝ) * ℓ ^ 13 / σ) * ℓ ^ 4 =
        ((∑ n ∈ s, h n) * (N : ℝ)) * (2 * c * ℓ ^ 17) / σ := by
      field_simp
    rw [e1, le_div_iff₀ hσpos] at hchain
    have hSN : 0 < (∑ n ∈ s, h n) * (N : ℝ) := mul_pos hpos hNr
    have e2 : κ * (∑ n ∈ s, h n) * (N : ℝ) * σ = ((∑ n ∈ s, h n) * (N : ℝ)) * (κ * σ) := by
      ring
    rw [e2] at hchain
    exact le_of_mul_le_mul_left hchain hSN
  have hfin' : 2 * c / κ * ℓ ^ 17 < σ := hfin
  rw [div_mul_eq_mul_div, div_lt_iff₀ hκ] at hfin'
  linarith

/-- LEAF: step 1, the circle energy of the plain Fejer test polynomial of degree N, for the
refutation of the shoulder step of P0093 pages 159 to 161 at modulus 1, route step 3 in
the header of FALSE_local_arc_shoulder1622_arc_mean_value.lean. Over the whole circle the
integral of the squared damped prime series against the Fejer polynomial is the Fejer
weighted damped count of ordered prime pairs, at least a constant times N squared over
log squared N by the Chebyshev lower bound. Needs term by term integration of the double
series and Chebyshev.pi_ge. HARD. -/
theorem fejer_circle_energy1129 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      κ * (N : ℝ) ^ 2 / Real.log N ^ 2 ≤
        ‖∫ z in -(1 / 2 : ℝ)..(1 / 2 : ℝ),
          primeFourier111 N z ^ 2 *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ := by
  exact fejer_circle_energy_proved1129

/-- LEAF: step 2, the off arc tails of the plain Fejer test polynomial of degree N, for the
refutation of the shoulder step of P0093 pages 159 to 161 at modulus 1, route step 4 in
the header of FALSE_local_arc_shoulder1622_arc_mean_value.lean. Between the arc of half
width N to the minus one seventh and the ends of the circle the Fejer kernel is at most
N to the two sevenths over 4 N, and the square mean of the damped prime series over the
circle is at most N by Parseval, so the two tail integrals together are at most N.
MEDIUM. -/
theorem fejer_off_arc_tail1129 :
    ∀ᶠ N : ℕ in atTop,
      ‖∫ z in -(1 / 2 : ℝ)..-(1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
          primeFourier111 N z ^ 2 *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ +
        ‖∫ z in (1 / (((1 : ℕ) : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..(1 / 2 : ℝ),
          primeFourier111 N z ^ 2 *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 - |(n : ℝ)| / (N : ℝ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * (n : ℝ) * z : ℝ) : ℂ) * Complex.I)‖ ≤ (N : ℝ) := by
  exact fejer_off_arc_tail_proved1129

end LeanLab.Linnik1951.FALSEshoulder1622

#print axioms LeanLab.Linnik1951.FALSEshoulder1622.eventual_facts17
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.shoulder_bound_q1_le
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.arc_average_lower1622
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.not_local_arc_shoulder1622_arc_mean_value
