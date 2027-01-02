/- P0069 pages 22 and 43 to 49. Lemma 30 estimates used in Lemma 34.
AI wrote the Lean code. Goldbach is open. -/
import LeanLab.BHP1997.Lemma30Bounds988
import LeanLab.BHP1997.CriticalLine605
import LeanLab.BHP1997.HybridWindow605
import LeanLab.BHP1997.EnergyLogC165

namespace LeanLab.BHP1997.Lemma30

open Complex MeasureTheory Decomp513a Gallagher605 EnergyLogC165

/-- Page 44. Multiplying the grouped Möbius polynomial by the unweighted
cofactor prefix gives the polynomial with convolved coefficients. -/
theorem dirichlet_prefix_product {q M N : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (a b : ℕ → ℂ) (ha : ∀ n, M < n → a n = 0) (hb : ∀ n, N < n → b n = 0) :
    (∑ n ∈ Finset.Icc 1 M, a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t) *
      (∑ n ∈ Finset.Icc 1 N, b n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t) =
        ∑ m ∈ Finset.Icc 1 (M * N), (∑ n ∈ m.divisors, a n * b (m / n)) *
          χ (m : ZMod q) / (m : ℂ) ^ Thm4.half t := by
  let w : ℕ →* ℂ :=
    { toFun := fun n => χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t
      map_one' := by simp
      map_mul' := by
        intro n m
        simp only [Nat.cast_mul, map_mul, Complex.natCast_mul_natCast_cpow]
        exact mul_div_mul_comm _ _ _ _ }
  simpa only [w, mul_div_assoc, MonoidHom.coe_mk, OneHom.coe_mk] using
    finite_product_dirichlet_convolution a b M N ha hb w

/-- Pages 11 and 45. A finite critical-line Dirichlet polynomial is continuous
in the height. -/
theorem dirichlet_prefix_continuous {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ → ℂ)
    (M : ℕ) :
    Continuous (fun t : ℝ => ∑ n ∈ Finset.Icc 1 M,
      a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t) := by
  apply continuous_finsetSum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
  have he : Continuous Thm4.half := by unfold Thm4.half; fun_prop
  refine continuous_const.div (he.const_cpow (Or.inl hn0)) (fun v => ?_)
  rw [Ne, Complex.cpow_eq_zero_iff]
  tauto

/-- Pages 11, 12 and 45, displays 3.3 and 5.6. The fourth moment of a
divisor-bounded prefix is bounded by the hybrid mean square of its
convolution square and the harmonic divisor moment. -/
theorem dirichlet_prefix_fourth_moment (q M B : ℕ) [NeZero q] (a : ℕ → ℂ)
    {T C : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hcut : ∀ n, M < n → a n = 0) :
    (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
      ‖∑ n ∈ Finset.Icc 1 M, a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t‖ ^ 4) ≤
      (2 * Real.pi ^ 3) * ((q : ℝ) * T + M ^ 2) * C ^ 4 *
        (1 + Real.log (M ^ 2 : ℕ)) ^ (2 ^ (2 * (2 * B + 1)) : ℕ) := by
  let d (n : ℕ) := ∑ k ∈ n.divisors, a k * a (n / k)
  let c (n : ℕ) := d n / (n : ℂ) ^ (1 / 2 : ℂ)
  have hprod (χ : DirichletCharacter ℂ q) (t : ℝ) :
      (∑ n ∈ Finset.Icc 1 M, a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t) ^ 2 =
        ∑ n ∈ Finset.Icc 1 (M ^ 2), d n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t := by
    simpa only [pow_two, d] using dirichlet_prefix_product χ t a a hcut hcut
  have hpoly (χ : DirichletCharacter ℂ q) (t : ℝ) :
      characterPolynomial χ c (M ^ 2) t =
        ∑ n ∈ Finset.Icc 1 (M ^ 2), d n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t := by
    unfold characterPolynomial
    apply Finset.sum_congr rfl
    intro n hn
    exact critical_line_term n (by exact_mod_cast (Finset.mem_Icc.mp hn).1) (d n) (χ n) t
  have hpow (χ : DirichletCharacter ℂ q) (t : ℝ) :
      ‖∑ n ∈ Finset.Icc 1 M, a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t‖ ^ 4 =
        ‖characterPolynomial χ c (M ^ 2) t‖ ^ 2 := by
    rw [hpoly, ← hprod, norm_pow, ← pow_mul]
  have hd (n : ℕ) (hn : n ≠ 0) : ‖d n‖ ≤ C ^ 2 * ((n.divisors.card : ℕ) : ℝ) ^ (2 * B + 1) := by
    have hb (k : ℕ) (hk : k ∣ n) : ‖a k‖ ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B := by
      have hh : ((k.divisors.card : ℕ) : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn hk)
      exact (ha k).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hh _) hC)
    calc
      ‖d n‖ ≤ ∑ k ∈ n.divisors, ‖a k * a (n / k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ n.divisors, (C * ((n.divisors.card : ℕ) : ℝ) ^ B) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := (Nat.mem_divisors.mp hk).1
        rw [norm_mul, pow_two]
        exact mul_le_mul (hb k hk') (hb (n / k) (Nat.div_dvd_of_dvd hk'))
          (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_add, pow_one, mul_pow, ← pow_mul,
          mul_comm B 2]
        ring
  have hE :
      (∑ n ∈ Finset.Icc 1 (M ^ 2), ((q : ℝ) * T + n) * ‖c n‖ ^ 2) ≤
        ((q : ℝ) * T + M ^ 2) * C ^ 4 * harmonicDivisorMoment (2 * (2 * B + 1)) (M ^ 2) := by
    unfold harmonicDivisorMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnM : (n : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hce : ‖c n‖ ^ 2 = ‖d n‖ ^ 2 / (n : ℝ) :=
      critical_line_coefficient_norm_sq n hn0 (d n)
    have hds := pow_le_pow_left₀ (norm_nonneg _) (hd n (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)) 2
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * B + 1) 2] at hds
    rw [hce]
    calc
      _ ≤ ((q : ℝ) * T + (M : ℝ) ^ 2) *
          ((C ^ 4 * ((n.divisors.card : ℕ) : ℝ) ^ (2 * (2 * B + 1))) / (n : ℝ)) := by
        gcongr
      _ = _ := by ring
  simp_rw [hpow]
  refine (fixed_modulus_hybrid_mean_value q (M ^ 2) c hT).trans ?_
  calc
    _ ≤ (2 * Real.pi ^ 3) * (((q : ℝ) * T + M ^ 2) * C ^ 4 *
        harmonicDivisorMoment (2 * (2 * B + 1)) (M ^ 2)) := by gcongr
    _ ≤ _ := by
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (harmonicDivisorMoment_le _ _) (by positivity)

/-- Pages 12 and 45. For a prefix below the ambient parameter the
fourth moment loses at most a fixed power of the ambient logarithm. -/
theorem dirichlet_prefix_fourth_moment_log (q M B : ℕ) [NeZero q] (a : ℕ → ℂ)
    {x T C : ℝ} (hx : Real.exp 1 ≤ x) (hM : (M : ℝ) ≤ x) (hT : 1 ≤ T) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hcut : ∀ n, M < n → a n = 0) :
    (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..T,
      ‖∑ n ∈ Finset.Icc 1 M, a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t‖ ^ 4) ≤
      (2 * Real.pi ^ 3 * C ^ 4 * (3 * Real.log x) ^ (2 ^ (2 * (2 * B + 1)) : ℕ)) *
        ((q : ℝ) * T + M ^ 2) := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hl1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hl : 1 + Real.log (M ^ 2 : ℕ) ≤ 3 * Real.log x := by
    by_cases h : M = 0
    · subst M
      simp
      linarith
    · rw [Nat.cast_pow, Real.log_pow]
      have hh : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      norm_num
      linarith [Real.log_le_log hh hM]
  have hl0 : 0 ≤ 1 + Real.log (M ^ 2 : ℕ) := by
    by_cases h : M = 0
    · simp [h]
    have hh : (1 : ℝ) ≤ ((M ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (Nat.pos_of_ne_zero h)
    linarith [Real.log_nonneg hh]
  refine (dirichlet_prefix_fourth_moment q M B a hT hC ha hcut).trans ?_
  calc
    _ ≤ (2 * Real.pi ^ 3) * ((q : ℝ) * T + M ^ 2) * C ^ 4 *
        (3 * Real.log x) ^ (2 ^ (2 * (2 * B + 1)) : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl _) (by positivity)
    _ = _ := by ring

end LeanLab.BHP1997.Lemma30
