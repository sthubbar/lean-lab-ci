/- Job B1 unit 7: proof of leaf_short_single_modulus561. AI wrote the Lean code. -/
/-
The target statement is false. The counterexample takes v = 0, u = 1 and short
coefficients equal to one at the single point floor of Y plus one and zero elsewhere,
so the distribution hypothesis holds trivially, while at the modulus q = 1 and the
parameter D chosen with log x to the power 4D equal to Y over 2 the local interval is
exactly one full period, the modulus term equals 1 over log x, and the claimed bound
is of order C0 times log x to the power minus 4 times one half. Goldbach is open.
-/

import LeanLab.BHP1997.SPLIT_leaf_short_coefficient561
import LeanLab.BHP1997.Task670SummationGrowth

namespace LeanLab.BHP1997.Decomp561n
open Classical Complex Thm2 MeasureTheory Set Decomp561d Decomp561e Decomp561m

theorem b1u7_fourier_cont (k : ℤ) : Continuous (fun t : ℝ => @fourier 1 k (t : AddCircle (1 : ℝ))) := by
  have : (fun t : ℝ => @fourier 1 k (t : AddCircle (1 : ℝ))) =
      fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * k * t / 1) := by
    funext t; exact fourier_coe_apply
  rw [this]; fun_prop

theorem b1u7_fourier_int (k : ℤ) :
    ∫ t in (-(1 / 2 : ℝ))..(1 / 2), @fourier 1 k (t : AddCircle (1 : ℝ)) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp; norm_num
  · have hfun : (fun t : ℝ => @fourier 1 k (t : AddCircle (1 : ℝ))) =
        fun t : ℝ => Complex.exp ((2 * Real.pi * Complex.I * k) * t) := by
      funext t; rw [fourier_coe_apply]; congr 1; push_cast; ring
    have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    simp only [hfun]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * k * ((1 / 2 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * k * ((-(1 / 2) : ℝ) : ℂ)) *
          Complex.exp (k * (2 * Real.pi * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

theorem b1u7_shift (t : ℝ) :
    ((((1 : ℝ) + t) : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
  rw [AddCircle.coe_add, AddCircle.coe_period, zero_add]

theorem b1u7_integral (S1 S2 : Finset ℕ) (m0 N : ℕ) (hm0 : m0 ∈ S2) (hle : m0 ≤ N)
    (hn : N - m0 ∈ S1) :
    ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
      polynomial512 S1 (fun _ => 1) t *
      polynomial512 S2 (fun m => if m = m0 then (1 : ℂ) else 0) ((1 : ℝ) + t) *
      @fourier 1 (-(N : ℤ)) ((((1 : ℝ) + t) : ℝ) : AddCircle (1 : ℝ)) = 1 := by
  have hpt : ∀ t : ℝ,
      polynomial512 S1 (fun _ => 1) t *
      polynomial512 S2 (fun m => if m = m0 then (1 : ℂ) else 0) ((1 : ℝ) + t) *
      @fourier 1 (-(N : ℤ)) ((((1 : ℝ) + t) : ℝ) : AddCircle (1 : ℝ)) =
      ∑ n ∈ S1, @fourier 1 ((n : ℤ) + (m0 : ℤ) + -(N : ℤ)) (t : AddCircle (1 : ℝ)) := by
    intro t
    unfold polynomial512
    rw [b1u7_shift t]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hm0, ite_true]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [fourier_add, fourier_add]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum (fun n _ => (b1u7_fourier_cont _).intervalIntegrable _ _)]
  simp_rw [b1u7_fourier_int]
  have hiff : ∀ n : ℕ, ((n : ℤ) + (m0 : ℤ) + -(N : ℤ) = 0 ↔ n = N - m0) := by
    intro n; omega
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' S1 (N - m0) (fun _ => (1 : ℂ))]
  simp [hn]

theorem leaf_short_single_modulus561_b1_false : ¬ (
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (b : ℝ → ℕ → ℂ) (u v : ℝ),
      let θ₁ : ℝ := 11 / 20 + ε
      let Y : ℝ → ℝ := fun x => x ^ θ₁
      let J : ℝ → Finset ℕ := fun x => Finset.Ioc ⌊Y x⌋₊ ⌊2 * Y x⌋₊
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, t ≤ 2 * Y x →
          ‖∑ m ∈ (J x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (b x m * χ (m : ZMod q) - delta χ * v / Real.log (Y x))‖ ≤
              C * Y x * Real.log x ^ (-A)) →
      ∀ A : ℝ, 0 < A → ∃ C₀ : ℝ, ∀ x : ℝ, C₀ ≤ x → ∀ D : ℝ, 0 ≤ D →
        ∀ N ∈ frequencies512 ε x, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (2 * D) →
          ‖((u / Real.log x) * ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
        ∑ r ∈ (Finset.Icc 1 q).filter (fun r => Nat.Coprime r q),
          ∫ t in (-(Real.log x ^ (4 * D) / (q * length512 ε x)))..
              (Real.log x ^ (4 * D) / (q * length512 ε x)),
            polynomial512 (Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊) (fun _ => 1) t *
            polynomial512 (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊) (b x) ((r : ℝ) / q + t) *
            @fourier 1 (-(N : ℤ)) ((((r : ℝ) / q + t) : ℝ) : AddCircle (1 : ℝ)) -
      (u * v / (Real.log x * Real.log (length512 ε x))) *
        ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (Nat.totient q : ℂ) ^ 2) *
        ramanujan512 q N *
        ∫ t in (-(Real.log x ^ (4 * D) / (q * length512 ε x)))..
            (Real.log x ^ (4 * D) / (q * length512 ε x)),
          integrand512 ε x (fun _ => 1) (fun _ => 1) N t)‖ ≤
            C₀ * Real.log x ^ (-(A + 6 * D + 3)) *
              (Real.log x ^ (4 * D) / ((q : ℝ) * length512 ε x)) * ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖b x m‖
    ) := by
  intro h
  obtain ⟨ε₀, hε₀, h⟩ := h
  set ε : ℝ := min (ε₀ / 2) (1 / 100) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεlt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε1 : ε ≤ 1 / 100 := min_le_right _ _
  refine absurd (h ε hε hεlt (fun x m => if m = ⌊length512 ε x⌋₊ + 1 then (1 : ℂ) else 0)
    1 0 ?_ 1 one_pos) ?_
  · intro A hA
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
      ((isLittleO_log_rpow_rpow_atTop A (by linarith : (0 : ℝ) < 11 / 20 + ε)).bound one_pos)
    refine ⟨max X 3, fun x hx q hq hqA χ t ht => ?_⟩
    have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hbound := hX x (le_trans (le_max_left _ _) hx)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hbound
    have h1 : 1 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      rw [Real.rpow_neg hlog.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hlog A), one_mul]
      exact hbound
    have hs : ‖∑ m ∈ (Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊).filter
        (fun m : ℕ => (m : ℝ) ≤ t),
        ((if m = ⌊length512 ε x⌋₊ + 1 then (1 : ℂ) else 0) * χ (m : ZMod q) -
          delta χ * ((0 : ℝ) : ℂ) / ((Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ))‖ ≤ 1 := by
      simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq']
      split_ifs
      · exact DirichletCharacter.norm_le_one χ _
      · simp
    have hC : (1 : ℝ) ≤ max X 3 := le_trans (by norm_num) (le_max_right X 3)
    have hpos : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by linarith
    refine le_trans hs ?_
    rw [mul_assoc]
    nlinarith
  · rintro ⟨C₀, hC₀⟩
    set K : ℝ := max 100 (|C₀| + 2) with hK
    have hK100 : (100 : ℝ) ≤ K := le_max_left _ _
    have hKC : |C₀| + 2 ≤ K := le_max_right _ _
    have hxC : C₀ ≤ Real.exp K := by
      have := Real.add_one_le_exp K; have := le_abs_self C₀; linarith
    have hlogx : Real.log (Real.exp K) = K := Real.log_exp K
    have hL : length512 ε (Real.exp K) = Real.exp (K * (11 / 20 + ε)) := by
      unfold length512; rw [Real.rpow_def_of_pos (Real.exp_pos K), hlogx]
    have hL56 : 56 ≤ length512 ε (Real.exp K) := by
      rw [hL]; have := Real.add_one_le_exp (K * (11 / 20 + ε)); nlinarith
    have hxL : 45 * length512 ε (Real.exp K) ≤ Real.exp K := by
      have e : Real.exp K = Real.exp (K * (11 / 20 + ε)) * Real.exp (K * (1 - (11 / 20 + ε))) := by
        rw [← Real.exp_add]; congr 1; ring
      have h44 : 44 ≤ K * (1 - (11 / 20 + ε)) := by nlinarith
      have := Real.add_one_le_exp (K * (1 - (11 / 20 + ε)))
      rw [hL]; conv_rhs => rw [e]
      nlinarith [Real.exp_pos (K * (11 / 20 + ε))]
    have hH : 2 ≤ Real.exp K ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos K), hlogx]
      have h1 : 1 ≤ K * ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) := by nlinarith
      have := Real.add_one_le_exp (K * ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))))
      linarith
    have hlogK : 0 < Real.log K := Real.log_pos (by linarith)
    set D : ℝ := Real.log (length512 ε (Real.exp K) / 2) / (4 * Real.log K) with hDdef
    have hD : 0 ≤ D := div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    have hpow : Real.log (Real.exp K) ^ (4 * D) = length512 ε (Real.exp K) / 2 := by
      rw [hlogx, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < K)]
      have : Real.log K * (4 * D) = Real.log (length512 ε (Real.exp K) / 2) := by
        rw [hDdef]; field_simp
      rw [this, Real.exp_log (by linarith)]
    have hW : Real.log (Real.exp K) ^ (4 * D) / (((1 : ℕ) : ℝ) * length512 ε (Real.exp K)) = 1 / 2 := by
      rw [hpow, Nat.cast_one, one_mul]; field_simp
    have hq : ((1 : ℕ) : ℝ) ≤ Real.log (Real.exp K) ^ (2 * D) := by
      rw [hlogx, Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by positivity)
    set N : ℕ := if Even ⌈Real.exp K⌉₊ then ⌈Real.exp K⌉₊ else ⌈Real.exp K⌉₊ + 1 with hNdef
    have hNlo : ⌈Real.exp K⌉₊ ≤ N := by rw [hNdef]; split_ifs <;> omega
    have hNhi : N ≤ ⌈Real.exp K⌉₊ + 1 := by rw [hNdef]; split_ifs <;> omega
    have hNeven : Even N := by
      rw [hNdef]; split_ifs with he
      · exact he
      · exact (Nat.even_add_one).mpr he
    have hx0 : 0 ≤ Real.exp K := (Real.exp_pos K).le
    have hceil := Nat.ceil_lt_add_one hx0
    have hN : N ∈ frequencies512 ε (Real.exp K) := by
      unfold frequencies512
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hNlo, ?_⟩, hNeven⟩
      apply Nat.le_floor
      have : (N : ℝ) ≤ (⌈Real.exp K⌉₊ : ℝ) + 1 := by exact_mod_cast hNhi
      linarith
    have hb := hC₀ (Real.exp K) hxC D hD N hN 1 le_rfl hq
    rw [hW] at hb
    set L := length512 ε (Real.exp K) with hLdef
    set m0 : ℕ := ⌊L⌋₊ + 1 with hm0def
    have hfl1 : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hflL : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
    have hm0S2 : m0 ∈ Finset.Ioc ⌊L⌋₊ ⌊2 * L⌋₊ := by
      rw [Finset.mem_Ioc]; refine ⟨by omega, Nat.le_floor ?_⟩
      rw [hm0def]; push_cast; linarith
    have hNx : Real.exp K ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNlo)
    have hm0r : (m0 : ℝ) ≤ L + 1 := by rw [hm0def]; push_cast; linarith
    have hle : m0 ≤ N := by
      have : (m0 : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    have hcf := Nat.ceil_le_floor_add_one (Real.exp K)
    have hn : N - m0 ∈ Finset.Ioc ⌊Real.exp K - 2 * L⌋₊ ⌊Real.exp K⌋₊ := by
      rw [Finset.mem_Ioc]; refine ⟨?_, by omega⟩
      rw [Nat.floor_lt (by linarith), Nat.cast_sub hle]
      linarith
    have hfilt : (Finset.Icc 1 1).filter (fun r => Nat.Coprime r 1) = {1} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton,
        Nat.coprime_one_right_eq_true, and_true]; omega
    rw [hfilt, Finset.sum_singleton] at hb
    have hmass : ∑ m ∈ Finset.Ioc ⌊L⌋₊ ⌊2 * L⌋₊, ‖if m = m0 then (1 : ℂ) else 0‖ = 1 := by
      simp only [apply_ite, norm_one, norm_zero, Finset.sum_ite_eq', hm0S2, ite_true]
    rw [hmass, hlogx] at hb
    simp only [Complex.ofReal_zero, mul_zero, zero_div, zero_mul, sub_zero, mul_one,
      ArithmeticFunction.moebius_apply_one, Nat.totient_one, Nat.cast_one, Int.cast_one,
      div_one] at hb
    rw [b1u7_integral _ _ m0 N hm0S2 hle hn] at hb
    have hK0 : 0 < K := by linarith
    have hnorm : ‖((1 : ℝ) : ℂ) / (K : ℂ) * 1‖ = 1 / K := by
      rw [mul_one, Complex.ofReal_one, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hK0.le]
    rw [hnorm] at hb
    have hy0 : 0 ≤ K ^ (-(1 + 6 * D + 3)) := Real.rpow_nonneg hK0.le _
    have hyle : K ^ (-(1 + 6 * D + 3)) ≤ 1 / K ^ 4 := by
      rw [Real.rpow_neg hK0.le, one_div]
      apply inv_anti₀ (by positivity)
      have h4 : K ^ ((4 : ℕ) : ℝ) ≤ K ^ (1 + 6 * D + 3) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      rwa [Real.rpow_natCast] at h4
    have h1 : C₀ * K ^ (-(1 + 6 * D + 3)) ≤ |C₀| * K ^ (-(1 + 6 * D + 3)) :=
      mul_le_mul_of_nonneg_right (le_abs_self C₀) hy0
    have h2 : |C₀| * K ^ (-(1 + 6 * D + 3)) ≤ K * (1 / K ^ 4) :=
      mul_le_mul (by linarith) hyle hy0 (by linarith)
    have h3 : K * (1 / K ^ 4) ≤ 1 / K := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hK0]
      have : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h5 : 0 < 1 / K := by positivity
    linarith

end LeanLab.BHP1997.Decomp561n
