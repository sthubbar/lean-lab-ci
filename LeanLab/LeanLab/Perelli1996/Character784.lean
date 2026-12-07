import LeanLab.Perelli1996.ArcModel320
import LeanLab.Perelli1996.Totient
import LeanLab.PNTPort.Vinogradov.Final

/-!
Perelli 1996, pages 483 to 485, equations 15 and 25.
Large moduli in the character remainder estimate.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.Character784

open Real Finset MeasureTheory Polynomial
open Decomp88

/-- Pages 483 to 485, equations 15 and 25. The proved Vaughan bound gives
an explicit remainder estimate when the modulus is close to the square root
of the cutoff. -/
theorem character_remainder_large_modulus (M q : ℕ) (Q : ℝ) (a : ℤ)
    (hM : 1 ≤ M) (hq : 0 < q) (hqQ : (q : ℝ) ≤ Q)
    (hlo : (M : ℝ) ^ (7 / 20 : ℝ) ≤ q) (hhi : (q : ℝ) ≤ (M : ℝ) ^ (13 / 20 : ℝ))
    (hcop : Nat.Coprime a.natAbs q) :
    (∫ η in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)),
      ‖characterRemainder M q a η‖ ^ 2) ≤
      2 * 904 ^ 2 * (M : ℝ) ^ (19 / 20 : ℝ) * (1 + Real.log M) ^ 8 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ0 := hq0.trans_le hqQ
  have hqM : q ≤ M := by
    have hp : (M : ℝ) ^ (13 / 20 : ℝ) ≤ M := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (13 / 20 : ℝ) ≤ 1)
    exact_mod_cast hhi.trans hp
  let A := (M : ℝ) ^ (33 / 40 : ℝ)
  let L := 1 + Real.log M
  let r := 1 / ((q : ℝ) * Q)
  have hA : 0 < A := Real.rpow_pos_of_pos hM0 _
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hM1]
  have hr : 0 < r := by dsimp [r]; positivity
  have hsqrt : (M : ℝ) ^ (7 / 40 : ℝ) ≤ Real.sqrt q := by
    calc (M : ℝ) ^ (7 / 40 : ℝ) = Real.sqrt ((M : ℝ) ^ (7 / 20 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM0.le]
          norm_num
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt hlo
  have hfirst : (M : ℝ) / Real.sqrt q ≤ A := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hq0)).2
    calc (M : ℝ) = A * (M : ℝ) ^ (7 / 40 : ℝ) := by
            dsimp [A]
            rw [← Real.rpow_add hM0, show (33 / 40 + 7 / 40 : ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ A * Real.sqrt q := mul_le_mul_of_nonneg_left hsqrt hA.le
  have hthird : Real.sqrt ((M : ℝ) * q) ≤ A := by
    calc Real.sqrt ((M : ℝ) * q) ≤ Real.sqrt ((M : ℝ) * (M : ℝ) ^ (13 / 20 : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hhi hM0.le)
      _ = Real.sqrt ((M : ℝ) ^ (1 + 13 / 20 : ℝ)) := by
        rw [Real.rpow_add hM0, Real.rpow_one]
      _ = A := by
        dsimp [A]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM0.le]
        norm_num
  have hφ0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hφ : Real.sqrt q ≤ 2 * q.totient := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · have hh : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
        exact_mod_cast Totient.le_two_totient_sq q
      nlinarith [sq_nonneg (q.totient : ℝ)]
  have hweight : ‖((ArithmeticFunction.moebius q : ℝ) / q.totient : ℂ)‖ ≤
      1 / (q.totient : ℝ) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ hφ0.le
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  have hmodel : ((M : ℝ) + 1) / q.totient ≤ 4 * A := by
    apply (div_le_iff₀ hφ0).2
    have hc := (div_le_iff₀ (Real.sqrt_pos.2 hq0)).1 hfirst
    have hφ' := mul_le_mul_of_nonneg_left hφ hA.le
    linarith
  have hnorm (η : ℝ) (hη : η ∈ Set.Icc (-r) r) :
      ‖characterRemainder M q a η‖ ≤ 904 * A * L ^ 4 := by
    have hap : |(a : ℝ) / q + η - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
      rw [add_sub_cancel_left]
      refine (abs_le.2 hη).trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hqQ hq0.le
    have hcop' := (ArcModel320.coprime_iff_isCoprime a q).mp hcop
    have hv := LeanLab.PNTPort.Vinogradov.vinogradov_minor hq hcop' hap hqM
    rw [← ArcModel320.primeSum_eq_S] at hv
    have hVpow : (M : ℝ) ^ (4 / 5 : ℝ) ≤ A :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have hS : ‖primeSum M ((a : ℝ) / q + η)‖ ≤ 900 * A * L ^ 4 :=
      hv.trans (by
        calc 300 * ((M : ℝ) / Real.sqrt q + (M : ℝ) ^ (4 / 5 : ℝ) +
              Real.sqrt ((M : ℝ) * q)) * L ^ 4 ≤ 300 * (3 * A) * L ^ 4 := by
                gcongr
                linarith
          _ = _ := by ring)
    have hT : ‖((ArithmeticFunction.moebius q : ℝ) / q.totient : ℂ) *
        Kernel.T 0 (M + 1) η‖ ≤ 4 * A := by
      rw [norm_mul]
      refine le_trans (mul_le_mul hweight (Kernel.norm_T_le 0 (M + 1) η) (norm_nonneg _) (by positivity)) ?_
      push_cast
      simpa [div_eq_mul_inv, mul_comm] using hmodel
    have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
    have hAp := le_mul_of_one_le_right (show 0 ≤ 4 * A by positivity) hL4
    unfold characterRemainder
    exact (norm_sub_le _ _).trans (by linarith)
  have hcont : Continuous (fun η => ‖characterRemainder M q a η‖ ^ 2) := by
    unfold characterRemainder primeSum Kernel.T Kernel.e
    fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := -r) (b := r)
    (f := fun η => ‖characterRemainder M q a η‖ ^ 2)
    (g := fun _ => (904 * A * L ^ 4) ^ 2)
    (by linarith : -r ≤ r) (hcont.intervalIntegrable _ _) intervalIntegrable_const
    (fun η hη => pow_le_pow_left₀ (norm_nonneg _) (hnorm η hη) 2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  let P := (M : ℝ) ^ (7 / 10 : ℝ)
  have hPq : P ≤ (q : ℝ) * Q := calc
    P = ((M : ℝ) ^ (7 / 20 : ℝ)) ^ 2 := by
      dsimp [P]
      rw [← Real.rpow_mul_natCast hM0.le]
      norm_num
    _ ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    _ ≤ (q : ℝ) * Q := by rw [pow_two]; gcongr
  have hrP : r * P ≤ 1 := by
    dsimp [r]
    rw [one_div_mul_eq_div]
    exact (div_le_one (by positivity)).2 hPq
  refine hmono.trans ?_
  have hA₂ : A ^ 2 = P * (M : ℝ) ^ (19 / 20 : ℝ) := by
    dsimp [A, P]
    rw [← Real.rpow_mul_natCast hM0.le, ← Real.rpow_add hM0]
    norm_num
  change (r - -r) * (904 * A * L ^ 4) ^ 2 ≤ 2 * 904 ^ 2 * (M : ℝ) ^ (19 / 20 : ℝ) * L ^ 8
  calc (r - -r) * (904 * A * L ^ 4) ^ 2 =
      (r * P) * (2 * 904 ^ 2 * (M : ℝ) ^ (19 / 20 : ℝ) * L ^ 8) := by
        calc (r - -r) * (904 * A * L ^ 4) ^ 2 = 2 * 904 ^ 2 * r * A ^ 2 * L ^ 8 := by ring
          _ = _ := by rw [hA₂]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hrP

example :
    (∫ η in (-(1 / ((1 : ℝ) * 1)))..(1 / ((1 : ℝ) * 1)),
      ‖characterRemainder 1 1 1 η‖ ^ 2) ≤ 2 * 904 ^ 2 := by
  simpa using character_remainder_large_modulus 1 1 1 1 (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide)



/-- Page 480, the Section 2 Farey order at the upper endpoint of the window. -/
theorem farey_order_at_upper_window (F : ℤ[X]) (hF : Admissible F) {N : ℝ}
    (hN : 1 ≤ N) (B : ℝ) :
    fareyOrder F N (N ^ (1 / (F.natDegree : ℝ))) B =
      N ^ (1 / 2 : ℝ) * Real.log N ^ (-B / 8) / 2 := by
  have hN0 : 0 ≤ N := by linarith
  have hk : (F.natDegree : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_one.trans_le hF.1))
  have hpow : (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree = N := by
    rw [← Real.rpow_mul_natCast hN0, one_div_mul_cancel hk, Real.rpow_one]
  unfold fareyOrder
  rw [hpow, Real.sqrt_mul hN0, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Real.log_nonneg hN)]
  rw [show (-B / 4) * (1 / 2 : ℝ) = -B / 8 by ring]

example :
    fareyOrder (Polynomial.X : ℤ[X]) 1 1 0 = (1 / 2 : ℝ) := by
  norm_num [fareyOrder]

example := farey_order_at_upper_window (Polynomial.X : ℤ[X])
  (by simp [Admissible]) (N := 1) (by norm_num) 0


/-- Pages 480 and 485, the upper window limit and equation 25.
The estimate holds whenever q is at least the cutoff to the seven twentieths. -/
theorem character_large_moduli (F : ℤ[X]) (hF : Admissible F) (c : ℝ)
    (hc : 0 < c) (B : ℝ) (hB : 0 < B) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N → 0 ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) → ∀ q : ℕ,
      (⌊c * N⌋₊ : ℝ) ^ (7 / 20 : ℝ) ≤ q →
      (q : ℝ) ≤ fareyOrder F N H B →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
        (1 / ((q : ℝ) * fareyOrder F N H B)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-B) := by
  let K := 2 + |Real.log c|
  have hK : 0 < K := by dsimp [K]; positivity
  have h₂ := (isLittleO_log_rpow_rpow_atTop 0 (by norm_num : (0 : ℝ) < 3 / 13)).bound
    (show 0 < c / 2 by positivity)
  have h₃ := (isLittleO_log_rpow_rpow_atTop (B + 8) (by norm_num : (0 : ℝ) < 1 / 20)).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₂, h₂N⟩ := Filter.eventually_atTop.mp h₂
  obtain ⟨N₃, h₃N⟩ := Filter.eventually_atTop.mp h₃
  let C := 2 * 904 ^ 2 * c ^ (19 / 20 : ℝ) * K ^ 8
  refine ⟨C, max 3 (max (Real.exp 1) (max (2 / c) (max N₂ N₃))), by
    dsimp [C]
    positivity, le_max_left _ _, ?_⟩
  intro N H hN hH hHu q hlow hhigh a hcop
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hRest := (le_max_right _ _).trans hN
  have heN : Real.exp 1 ≤ N := (le_max_left _ _).trans hRest
  have hRest := (le_max_right _ _).trans hRest
  have h2cN : 2 / c ≤ N := (le_max_left _ _).trans hRest
  have hRest := (le_max_right _ _).trans hRest
  have hL1 : 1 ≤ Real.log N := by
    simpa using Real.log_le_log (Real.exp_pos 1) heN
  have hL0 : 0 < Real.log N := by linarith
  have hcap₂ := h₂N N ((le_max_left _ _).trans hRest)
  have hcap₃ := h₃N N ((le_max_right _ _).trans hRest)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _),
    abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at hcap₂ hcap₃
  rw [Real.rpow_zero] at hcap₂
  let M := ⌊c * N⌋₊
  have hcN : 2 ≤ c * N := by
    have h := (div_le_iff₀ hc).1 h2cN
    linarith
  have hMlo : c * N / 2 ≤ (M : ℝ) :=
    LeanLab.PNTPort.Vinogradov.floor_ge_half (by linarith)
  have hMhi : (M : ℝ) ≤ c * N := Nat.floor_le (by positivity)
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hq0 : (0 : ℝ) < q := (Real.rpow_pos_of_pos hM0 _).trans_le hlow
  have hupp : (q : ℝ) ≤ (M : ℝ) ^ (13 / 20 : ℝ) := by
    have hNtoM : N ^ (10 / 13 : ℝ) ≤ (M : ℝ) := by
      have hd : 1 ≤ c / 2 * N ^ (3 / 13 : ℝ) := hcap₂
      have hsplit : N ^ (3 / 13 : ℝ) * N ^ (10 / 13 : ℝ) = N := by
        rw [← Real.rpow_add hN0]
        norm_num
      refine le_trans ?_ hMlo
      calc N ^ (10 / 13 : ℝ) ≤ (c / 2 * N ^ (3 / 13 : ℝ)) * N ^ (10 / 13 : ℝ) :=
            le_mul_of_one_le_left (by positivity) hd
        _ = c * N / 2 := by rw [mul_assoc, hsplit]; ring
    have h₁ : (Real.log N) ^ (-B / 8) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL1
        (show -B / 8 ≤ 0 by linarith)
    have hFaro : fareyOrder F N H B ≤ fareyOrder F N (N ^ (1 / (F.natDegree : ℝ))) B := by
      unfold fareyOrder
      gcongr
    calc (q : ℝ) ≤ fareyOrder F N (N ^ (1 / (F.natDegree : ℝ))) B := hhigh.trans hFaro
      _ = N ^ (1 / 2 : ℝ) * Real.log N ^ (-B / 8) / 2 :=
            farey_order_at_upper_window F hF hN1 B
      _ ≤ N ^ (1 / 2 : ℝ) := by
        have h := mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hN0.le (1 / 2 : ℝ))
        linarith [Real.rpow_nonneg hN0.le (1 / 2 : ℝ)]
      _ = (N ^ (10 / 13 : ℝ)) ^ (13 / 20 : ℝ) := by
        rw [← Real.rpow_mul hN0.le]
        norm_num
      _ ≤ (M : ℝ) ^ (13 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) hNtoM (by norm_num)
  have hbound := character_remainder_large_modulus M q (fareyOrder F N H B) a
    (by exact_mod_cast hM1) (by exact_mod_cast hq0) hhigh hlow hupp hcop
  have hL' : 1 + Real.log M ≤ K * Real.log N := by
    have hlog := Real.log_le_log hM0 hMhi
    rw [Real.log_mul hc.ne' hN0.ne'] at hlog
    have h : 1 + |Real.log c| ≤ (1 + |Real.log c|) * Real.log N :=
      le_mul_of_one_le_right (by positivity) hL1
    dsimp [K]
    linarith [le_abs_self (Real.log c)]
  have hexp : N ^ (19 / 20 : ℝ) * (Real.log N) ^ (8 : ℕ) ≤ N * Real.log N ^ (-B) := by
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)).2
    rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hL0,
      show (↑(8 : ℕ) + B : ℝ) = B + 8 by ring]
    calc N ^ (19 / 20 : ℝ) * Real.log N ^ (B + 8) ≤ N ^ (19 / 20 : ℝ) * N ^ (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left (by simpa using hcap₃) (Real.rpow_nonneg hN0.le _)
      _ = N := by rw [← Real.rpow_add hN0]; norm_num
  refine hbound.trans ?_
  calc 2 * 904 ^ 2 * (M : ℝ) ^ (19 / 20 : ℝ) * (1 + Real.log M) ^ 8
      ≤ 2 * 904 ^ 2 * (c * N) ^ (19 / 20 : ℝ) * (K * Real.log N) ^ 8 := by
        have hpow := Real.rpow_le_rpow hM0.le hMhi (by norm_num : (0 : ℝ) ≤ 19 / 20)
        have hlog0 : 0 ≤ 1 + Real.log M := by linarith [Real.log_nonneg hM1]
        gcongr
    _ = C * (N ^ (19 / 20 : ℝ) * Real.log N ^ (8 : ℕ)) := by
      rw [Real.mul_rpow hc.le hN0.le, mul_pow]
      dsimp [C]
      ring
    _ ≤ C * N * Real.log N ^ (-B) := by
      rw [mul_assoc C]
      exact mul_le_mul_of_nonneg_left hexp (show 0 ≤ C by dsimp [C]; positivity)


example := character_large_moduli (Polynomial.X : ℤ[X])
  (by simp [Admissible]) 1 (by norm_num) 1 (by norm_num)


/-- Page 480, the largest Farey order for any fixed logarithmic exponent.
It eventually reaches the seven twentieths power of the prime cutoff. -/
theorem cutoff_pow_le_upper_farey_order (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (D : ℝ) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      (⌊c * N⌋₊ : ℝ) ^ (7 / 20 : ℝ) ≤
        fareyOrder F N (N ^ (1 / (F.natDegree : ℝ))) D := by
  have h := (isLittleO_log_rpow_rpow_atTop (D / 8) (by norm_num : (0 : ℝ) < 3 / 20)).bound
    (show 0 < 1 / (2 * c ^ (7 / 20 : ℝ)) by positivity)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h
  refine ⟨max 3 N₁, le_max_left _ _, ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hL0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hcap := hN₁ N ((le_max_right _ _).trans hN)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le _),
    abs_of_nonneg (Real.rpow_nonneg hN0.le _)] at hcap
  have hlog : 2 * c ^ (7 / 20 : ℝ) * Real.log N ^ (D / 8) ≤ N ^ (3 / 20 : ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ (show 0 < 2 * c ^ (7 / 20 : ℝ) by positivity)).mp (by
      simpa only [one_div_mul_eq_div] using hcap)
  have hsplit : N ^ (3 / 20 : ℝ) * N ^ (7 / 20 : ℝ) = N ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hN0]
    norm_num
  rw [farey_order_at_upper_window F hF hN1, show -D / 8 = -(D / 8) by ring,
    Real.rpow_neg hL0.le]
  calc (⌊c * N⌋₊ : ℝ) ^ (7 / 20 : ℝ) ≤ (c * N) ^ (7 / 20 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (Nat.floor_le (by positivity)) (by norm_num)
    _ = c ^ (7 / 20 : ℝ) * N ^ (7 / 20 : ℝ) := Real.mul_rpow hc.le hN0.le
    _ ≤ N ^ (1 / 2 : ℝ) * (Real.log N ^ (D / 8))⁻¹ / 2 := by
      rw [← div_eq_mul_inv, div_div]
      apply (le_div_iff₀ (by positivity)).2
      rw [← hsplit]
      convert mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hN0.le _) using 1
      ring

example := cutoff_pow_le_upper_farey_order (Polynomial.X : ℤ[X])
  (by simp [Admissible]) 1 (by norm_num) 1



/-- Page 480, the Farey order with a larger logarithmic exponent.
Increasing the window can preserve the old order up to the new upper limit. -/
theorem farey_order_for_larger_log_exponent (F : ℤ[X]) {N H B D : ℝ}
    (hL : 1 ≤ Real.log N) (hH : 0 ≤ H) (hBD : B ≤ D)
    (hHu : H ≤ N ^ (1 / (F.natDegree : ℝ))) :
    ∃ H' ∈ Set.Icc H (N ^ (1 / (F.natDegree : ℝ))),
      fareyOrder F N H' D =
        min (fareyOrder F N H B) (fareyOrder F N (N ^ (1 / (F.natDegree : ℝ))) D) := by
  let U := N ^ (1 / (F.natDegree : ℝ))
  let Q := fareyOrder F N H B
  have hlow : fareyOrder F N H D ≤ Q := by
    have hlog := Real.rpow_le_rpow_of_exponent_le hL (show -D / 4 ≤ -B / 4 by linarith)
    dsimp [Q, fareyOrder]
    gcongr
  by_cases hcap : Q ≤ fareyOrder F N U D
  · have hcont : Continuous (fun h : ℝ => fareyOrder F N h D) := by
      unfold fareyOrder
      fun_prop
    obtain ⟨H', hmem, heq⟩ := intermediate_value_Icc hHu hcont.continuousOn
      (show Q ∈ Set.Icc (fareyOrder F N H D) (fareyOrder F N U D) from ⟨hlow, hcap⟩)
    exact ⟨H', hmem, heq.trans (min_eq_left hcap).symm⟩
  · exact ⟨U, ⟨hHu, le_rfl⟩, (min_eq_right (le_of_not_ge hcap)).symm⟩

example :
    ∃ H' ∈ Set.Icc (1 : ℝ) 1,
      fareyOrder (1 : ℤ[X]) (Real.exp 1) H' 1 =
        min (fareyOrder (1 : ℤ[X]) (Real.exp 1) 1 1)
          (fareyOrder (1 : ℤ[X]) (Real.exp 1) 1 1) := by
  exact ⟨1, by simp, by simp⟩


/-- Page 485 equation 25 for exponent B, CONDITIONAL ON that estimate at one
larger exponent D. Choose the smaller of the original order and the maximum
order for D. For moduli above the new maximum use the large modulus estimate. -/
theorem character_of_larger_log_exponent (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (ε B D : ℝ) (hB : 0 < B) (hBD : B ≤ D)
    (hD : ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ)) + ε) ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ fareyOrder F N H D →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H D)))..
        (1 / ((q : ℝ) * fareyOrder F N H D)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-D)) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ)) + ε) ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ fareyOrder F N H B →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
        (1 / ((q : ℝ) * fareyOrder F N H B)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-B) := by
  obtain ⟨CD, ND, hCD, hND, hsave⟩ := hD
  obtain ⟨CL, NL, hCL, _, hlarge⟩ := character_large_moduli F hF c hc B hB
  obtain ⟨Ncap, _, hcutoff⟩ := cutoff_pow_le_upper_farey_order F hF c hc D
  refine ⟨CD + CL, max ND (max NL (max Ncap (Real.exp 1))), by positivity,
    hND.trans (le_max_left _ _), ?_⟩
  intro N H hN hHl hHu q hq hqQ a hcop
  have hN0 : 0 < N := by linarith [hND.trans ((le_max_left ND _).trans hN)]
  have hL : 1 ≤ Real.log N := by
    have he := (le_max_right Ncap (Real.exp 1)).trans
      ((le_max_right NL _).trans ((le_max_right ND _).trans hN))
    simpa using Real.log_le_log (Real.exp_pos 1) he
  have hH : 0 ≤ H := (Real.rpow_nonneg hN0.le _).trans hHl
  let U := N ^ (1 / (F.natDegree : ℝ))
  let Q := fareyOrder F N H B
  have hfactor : 0 ≤ N * Real.log N ^ (-B) := mul_nonneg hN0.le
    (Real.rpow_nonneg (zero_le_one.trans hL) _)
  rcases le_or_gt (q : ℝ) (fareyOrder F N U D) with hcap | hcap
  · obtain ⟨H', hHH', heq⟩ := farey_order_for_larger_log_exponent F hL hH hBD hHu
    let Q' := fareyOrder F N H' D
    have hqQ' : (q : ℝ) ≤ Q' := by
      dsimp [Q']
      rw [heq]
      exact le_min hqQ hcap
    have hQQ' : Q' ≤ Q := by
      dsimp [Q', Q]
      rw [heq]
      exact min_le_left _ _
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hrad : 1 / ((q : ℝ) * Q) ≤ 1 / ((q : ℝ) * Q') := by
      apply one_div_le_one_div_of_le (mul_pos hq0 (hq0.trans_le hqQ'))
      exact mul_le_mul_of_nonneg_left hQQ' hq0.le
    have hcont : Continuous (fun η => ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) := by
      unfold characterRemainder primeSum Kernel.T Kernel.e
      fun_prop
    have hle := intervalIntegral.integral_mono_interval (μ := volume)
      (f := fun η => ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2)
      (neg_le_neg hrad) (neg_le_self (show 0 ≤ 1 / ((q : ℝ) * Q) by
        exact one_div_nonneg.mpr (mul_nonneg hq0.le (hq0.le.trans hqQ)))) hrad
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hcont.intervalIntegrable _ _)
    have hlog := Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hBD)
    refine hle.trans ((hsave N H' ((le_max_left _ _).trans hN)
      (hHl.trans hHH'.1) hHH'.2 q hq hqQ' a hcop).trans ?_)
    rw [mul_assoc CD, mul_assoc (CD + CL)]
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hlog hN0.le)
      (mul_nonneg hN0.le (Real.rpow_nonneg (zero_le_one.trans hL) _)) (by positivity)
  · have hNc := (le_max_left Ncap (Real.exp 1)).trans
      ((le_max_right NL _).trans ((le_max_right ND _).trans hN))
    have hqlo := (hcutoff N hNc).trans hcap.le
    refine (hlarge N H ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
      hH hHu q hqlo hqQ a hcop).trans ?_
    rw [mul_assoc CL, mul_assoc (CD + CL)]
    exact mul_le_mul_of_nonneg_right (by linarith) hfactor

example := character_of_larger_log_exponent (Polynomial.X : ℤ[X])
  (by simp [Admissible]) 1 (by norm_num) 1 1 2 (by norm_num) (by norm_num) (by
    refine ⟨1, 3, by norm_num, le_rfl, ?_⟩
    intro N H hN hH hHu
    simp only [Polynomial.natDegree_X, Nat.cast_one, div_one, Real.rpow_one] at hH hHu
    have hlt : N < N ^ (1 / (3 * (1 : ℝ)) + 1) := by
      conv_lhs => rw [← Real.rpow_one N]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    exact ((hlt.trans_le hH).not_ge hHu).elim)



/-- Perelli 1996 page 485, equations 21 and 25, and Ramachandra 1973 page 170,
Remark 1 with delta one. Below the three eighths cutoff, every height at or
above the critical scale satisfies the fixed modulus restriction. -/
theorem modulus_le_cube_at_critical_height {X q Q K T : ℝ}
    (hX : 0 < X) (hq : 0 < q) (hQ : 0 < Q)
    (hqX : q ≤ X ^ (3 / 8 : ℝ)) (hQX : Q ≤ K * X ^ (1 / 2 : ℝ))
    (hT : K * X / (q * Q) ≤ T) :
    q ≤ T ^ 3 := by
  have hqpow : q ^ (1 / 3 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
    calc q ^ (1 / 3 : ℝ) ≤ (X ^ (3 / 8 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hq.le hqX (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hX.le]; norm_num
  have hK : 0 < K := pos_of_mul_pos_left (hQ.trans_le hQX) (by positivity)
  have hprod : q ^ (1 / 3 : ℝ) * (q * Q) ≤ K * X := by
    calc q ^ (1 / 3 : ℝ) * (q * Q)
        ≤ X ^ (1 / 8 : ℝ) * (X ^ (3 / 8 : ℝ) * (K * X ^ (1 / 2 : ℝ))) := by
          gcongr
      _ = K * (X ^ (1 / 8 : ℝ) * X ^ (3 / 8 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
      _ = K * X := by
        rw [← Real.rpow_add hX, ← Real.rpow_add hX]
        norm_num
  have hroot : q ^ (1 / 3 : ℝ) ≤ T :=
    ((le_div_iff₀ (mul_pos hq hQ)).2 hprod).trans hT
  calc q = (q ^ (1 / 3 : ℝ)) ^ 3 := by
        rw [← Real.rpow_mul_natCast hq.le]
        norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hroot 3

example : (8 : ℝ) ≤ 2 ^ 3 := by
  apply modulus_le_cube_at_critical_height (X := 2 ^ 8) (Q := 16) (K := 1)
  · norm_num
  · norm_num
  · norm_num
  · rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_natCast]
  · rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_natCast]
  · norm_num


/-- Page 485 equations 21 and 22. At the model scales q = N^(1/6) and T = N,
the direct density majorant grows faster than the printed logarithmic power.
This compares numerical majorants for the bad character count. -/
theorem equation22_majorant_exceeds_printed_power (B ε d C : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hd : 0 ≤ d) :
    ∀ᶠ N : ℝ in Filter.atTop, C * Real.log N ^ (25 * B / ε) <
      (N ^ (1 / 6 : ℝ) * N) ^ (12 * (1 - (1 - 10 * (B / ε) *
        Real.log (Real.log N) / Real.log N)) / 5) * Real.log (N ^ (1 / 6 : ℝ) * N) ^ d := by
  let gap := 3 * B / ε + d
  let K := (7 / 6 : ℝ) ^ d
  have hgap : 0 < gap := by dsimp [gap]; positivity
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have hgrow := (tendsto_rpow_atTop hgap).comp Real.tendsto_log_atTop
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), hgrow.eventually_gt_atTop (C / K)] with N hN hlarge
  have hN0 := zero_lt_one.trans hN
  have hL := Real.log_pos hN
  have hpow : N ^ (1 / 6 : ℝ) * N = N ^ (7 / 6 : ℝ) := by
    nth_rw 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN0]
    norm_num
  have hmajor : (N ^ (7 / 6 : ℝ)) ^ (12 * (1 - (1 - 10 * (B / ε) *
      Real.log (Real.log N) / Real.log N)) / 5) = Real.log N ^ (28 * B / ε) := by
    rw [← Real.rpow_mul hN0.le, Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hL]
    congr 1
    field_simp
    ring
  rw [hpow, Real.log_rpow hN0, Real.mul_rpow (by norm_num) hL.le, hmajor]
  change C * Real.log N ^ (25 * B / ε) < Real.log N ^ (28 * B / ε) * (K * Real.log N ^ d)
  have hsplit : (28 * B / ε + d) = (25 * B / ε) + gap := by dsimp [gap]; ring
  rw [← mul_left_comm K, ← Real.rpow_add hL, hsplit, Real.rpow_add hL]
  have hgt : C < K * Real.log N ^ gap := by
    have hx := (div_lt_iff₀ hK).mp hlarge
    rwa [mul_comm] at hx
  calc C * Real.log N ^ (25 * B / ε) < (K * Real.log N ^ gap) * Real.log N ^ (25 * B / ε) :=
        mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hL _)
    _ = _ := by ring

example := equation22_majorant_exceeds_printed_power 1 1 0 1
  (by norm_num) (by norm_num) (by norm_num)


/-- Perelli page 485 equations 21 and 25 and Ramachandra page 170 Remark 1.
Below the seven twentieths modulus cutoff the restricted density theorem
applies from the critical height even on dyadic blocks below the full scale. -/
theorem modulus_le_cube_on_dyadic_range {N X q Q K T : ℝ}
    (hN : 0 < N) (hq : 0 < q) (hQ : 0 < Q)
    (hqN : q ≤ N ^ (7 / 20 : ℝ)) (hQN : Q ≤ K * N ^ (1 / 2 : ℝ))
    (hX : N ^ (29 / 30 : ℝ) ≤ X) (hT : K * X / (q * Q) ≤ T) : q ≤ T ^ 3 := by
  have hK : 0 < K := pos_of_mul_pos_left (hQ.trans_le hQN) (by positivity)
  have hqroot : q ^ (1 / 3 : ℝ) ≤ N ^ (7 / 60 : ℝ) := by
    calc q ^ (1 / 3 : ℝ) ≤ (N ^ (7 / 20 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hq.le hqN (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hN.le]; norm_num
  have hprod : q ^ (1 / 3 : ℝ) * (q * Q) ≤ K * X := by
    calc q ^ (1 / 3 : ℝ) * (q * Q) ≤
        N ^ (7 / 60 : ℝ) * (N ^ (7 / 20 : ℝ) * (K * N ^ (1 / 2 : ℝ))) := by gcongr
      _ = K * (N ^ (7 / 60 : ℝ) * N ^ (7 / 20 : ℝ) * N ^ (1 / 2 : ℝ)) := by ring
      _ = K * N ^ (29 / 30 : ℝ) := by rw [← Real.rpow_add hN, ← Real.rpow_add hN]; norm_num
      _ ≤ K * X := mul_le_mul_of_nonneg_left hX hK.le
  have hroot := ((le_div_iff₀ (mul_pos hq hQ)).2 hprod).trans hT
  calc q = (q ^ (1 / 3 : ℝ)) ^ 3 := by rw [← Real.rpow_mul_natCast hq.le]; norm_num
    _ ≤ T ^ 3 := pow_le_pow_left₀ (by positivity) hroot 3

example := modulus_le_cube_on_dyadic_range (N := 1) (X := 1) (q := 1) (Q := 1) (K := 1) (T := 1)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/-- Perelli page 485 equations 21 and 25 and Ramachandra page 170 Remark 1.
Enlarging the critical height to the cube root of q enforces the fixed
modulus restriction and keeps the density scale at most N to power p. -/
theorem enlarge_critical_height_for_density {N q U p : ℝ} (hN : 1 ≤ N) (hq : 0 < q)
    (hqN : q ≤ N ^ (1 / 2 : ℝ)) (hp : 2 / 3 ≤ p) (hcrit : q * U ≤ N ^ p) :
    q ≤ (max U (q ^ (1 / 3 : ℝ))) ^ 3 ∧ q * max U (q ^ (1 / 3 : ℝ)) ≤ N ^ p := by
  have hqroot : 0 ≤ q ^ (1 / 3 : ℝ) := Real.rpow_nonneg hq.le _
  have hpow : q = (q ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [← Real.rpow_mul_natCast hq.le]
    norm_num
  constructor
  · exact hpow.trans_le (pow_le_pow_left₀ hqroot (le_max_right _ _) 3)
  · rw [mul_max_of_nonneg _ _ hq.le]
    apply max_le hcrit
    calc q * q ^ (1 / 3 : ℝ) = q ^ (4 / 3 : ℝ) := by
            nth_rw 1 [← Real.rpow_one q]
            rw [← Real.rpow_add hq]
            norm_num
      _ ≤ (N ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow hq.le hqN (by norm_num)
      _ = N ^ (2 / 3 : ℝ) := by rw [← Real.rpow_mul (zero_le_one.trans hN)]; norm_num
      _ ≤ N ^ p := Real.rpow_le_rpow_of_exponent_le hN hp

example := enlarge_critical_height_for_density (N := 1) (q := 1) (U := 1) (p := 2 / 3)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end LeanLab.Perelli1996.Character784
