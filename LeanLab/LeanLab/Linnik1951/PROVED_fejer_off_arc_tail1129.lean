/-
PROVED_fejer_off_arc_tail1129. AI wrote the Lean code. Binary Goldbach is open.

Proved twin of the LEAF fejer_off_arc_tail1129 of
SPLIT_arc_test_polynomial_lower1622_fejer1129.lean, the off arc tails of the plain Fejer
test polynomial of degree N, for the refutation of the shoulder step of P0093 pages 159
to 161 at modulus 1. That file is not changed.

Steps, all proved here.
1. The Fejer identity in polynomial form. With x times y equal to 1, the product of
   x minus 1, y minus 1 and N times the Fejer polynomial is 2 minus x^N minus y^N.
2. Hence the Fejer polynomial of degree N has norm at most 1 over 4 N z squared for z
   nonzero between minus one half and one half, by the Jordan bound for the sine.
3. Parseval for the damped prime series of P0093 page 154 over one period, by dominated
   convergence and orthogonality, gives a square mean of at most N plus 1.
4. Off the arc of half width N to the minus one seventh the Fejer polynomial is at most
   one quarter, so the two tails together are at most N plus 1 over 4, at most N.
-/
import LeanLab.Linnik1951.PROVED_fejer_circle_energy1129

namespace LeanLab.Linnik1951.FALSEshoulder1622

open Filter LeanLab.Linnik1951
open scoped Topology

/-- A sum over the integers from minus N to N, folded onto the naturals. -/
theorem sum_Icc_symm1129 (N : ℕ) (f : ℤ → ℂ) :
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

/-- The weighted geometric sum behind the Fejer kernel, in polynomial form. -/
theorem fejer_half_sum1129 (x : ℂ) (N : ℕ) :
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

/-- The Fejer identity in polynomial form: with x y equal to 1, the product of x minus 1,
y minus 1 and N times the Fejer polynomial is 2 minus x^N minus y^N. -/
theorem fejer_identity1129 (x y : ℂ) (hxy : x * y = 1) (N : ℕ) :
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

/-- N times the Fejer polynomial of degree N, folded onto the naturals in powers of the
two unit phases. -/
theorem fejer_fold1129 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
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

/-- The Fejer kernel bound: for z nonzero of absolute value at most one half the Fejer
polynomial of degree N has norm at most 1 over 4 N z squared. Refutation route step 4 for
the shoulder step of P0093 pages 159 to 161. -/
theorem fejer_pointwise_bound1129 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) (hz : |z| ≤ 1 / 2)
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

/-- Parseval for the damped prime series of P0093 page 154 over one period, as a series
over ordered pairs of primes supported on the diagonal. P0093 page 162 equation 7.4. -/
theorem prime_normsq_hasSum1129 (N : ℕ) (hN : 1 ≤ N) :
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

/-- The square mean of the damped prime series of P0093 page 154 over one period is at
most N plus 1. P0093 page 162 equation 7.4, with the trivial count of the diagonal. -/
theorem prime_mean_square_le1129 (N : ℕ) (hN : 1 ≤ N) :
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

/-- Proved twin of the LEAF fejer_off_arc_tail1129, the off arc tails of the plain Fejer
test polynomial. Refutation route step 4 for the shoulder step of P0093 pages 159 to 161
at modulus 1. -/
theorem fejer_off_arc_tail_proved1129 :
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

/-- The proved twin has the type of the LEAF fejer_off_arc_tail1129, checked by the
kernel. -/
theorem fejer_off_arc_tail_twin1129 : type_of% fejer_off_arc_tail1129 :=
  fejer_off_arc_tail_proved1129

end LeanLab.Linnik1951.FALSEshoulder1622

#print axioms LeanLab.Linnik1951.FALSEshoulder1622.sum_Icc_symm1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.fejer_half_sum1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.fejer_identity1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.fejer_fold1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.fejer_pointwise_bound1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.prime_normsq_hasSum1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.prime_mean_square_le1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.fejer_off_arc_tail_proved1129
#print axioms LeanLab.Linnik1951.FALSEshoulder1622.fejer_off_arc_tail_twin1129
