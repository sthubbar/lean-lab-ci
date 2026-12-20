/-
Split of the logarithmic-window character-remainder estimate into a
large-modulus estimate and a small-modulus estimate, separated at the
seven-twentieths power of the prime cutoff.
-/
import LeanLab.Perelli1996.SPLIT_leaf_logarithmic_minor_estimate

namespace LeanLab.Perelli1996.LogarithmicWindows

open Finset Real Polynomial
open LeanLab.Perelli1996.Section3
open scoped Classical
open MeasureTheory LeanLab.Perelli1996.Decomp88 LeanLab.Perelli1996.Decomp103

/-- Page 480 prime sum identification, local to this split. -/
private theorem lcr_primeSum_eq_S (M : ℕ) (α : ℝ) :
    primeSum M α = LeanLab.PNTPort.Vinogradov.S M α := by
  unfold primeSum LeanLab.PNTPort.Vinogradov.S
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    simp only [Finset.mem_range]
    omega
  · intro x hx hx'
    simp only [Finset.mem_Icc, Finset.mem_range] at hx hx'
    have : x = 0 := by omega
    subst this
    simp

/-- Coprimality of an integer numerator with a natural modulus, local to this split. -/
private theorem lcr_coprime_iff_isCoprime (a : ℤ) (q : ℕ) :
    Nat.Coprime a.natAbs q ↔ IsCoprime a (q : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  rfl

private theorem lcr_character_remainder_large_modulus (M q : ℕ) (Q : ℝ) (a : ℤ)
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
    have hcop' := (lcr_coprime_iff_isCoprime a q).mp hcop
    have hv := LeanLab.PNTPort.Vinogradov.vinogradov_minor hq hcop' hap hqM
    rw [← lcr_primeSum_eq_S] at hv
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

private theorem lcr_farey_order_at_upper_window (F : ℤ[X]) (hF : Admissible F) {N : ℝ}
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

private theorem lcr_character_large_moduli (F : ℤ[X]) (hF : Admissible F) (c : ℝ)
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
            lcr_farey_order_at_upper_window F hF hN1 B
      _ ≤ N ^ (1 / 2 : ℝ) := by
        have h := mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hN0.le (1 / 2 : ℝ))
        linarith [Real.rpow_nonneg hN0.le (1 / 2 : ℝ)]
      _ = (N ^ (10 / 13 : ℝ)) ^ (13 / 20 : ℝ) := by
        rw [← Real.rpow_mul hN0.le]
        norm_num
      _ ≤ (M : ℝ) ^ (13 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) hNtoM (by norm_num)
  have hbound := lcr_character_remainder_large_modulus M q (fareyOrder F N H B) a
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



/-- LEAF: the large-modulus range of the character-remainder square-integral
estimate on the logarithmic window, where the modulus is at least the
seven-twentieths power of the prime cutoff. -/
theorem leaf_lcr_large_modulus (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (B : ℝ) (hB : 0 < B) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N → 0 ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ q : ℕ, 0 < q →
      (⌊c * N⌋₊ : ℝ) ^ (7 / 20 : ℝ) ≤ (q : ℝ) →
      (q : ℝ) ≤ fareyOrder F N H B →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
        (1 / ((q : ℝ) * fareyOrder F N H B)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-B) := by
  obtain ⟨C, N₀, hC, hN₀, h⟩ := lcr_character_large_moduli F hF c hc B hB
  exact ⟨C, N₀, hC, hN₀, fun N H hN hH0 hH q _ hqge hqQ a hcop =>
    h N H hN hH0 hH q hqge hqQ a hcop⟩

/-- Pointwise Vinogradov bound for the character remainder on a reduced arc:
the minor-arc resolvent estimate and the trivial kernel bound. -/
private theorem lcr_characterRemainder_vinogradov_bound (M q : ℕ) (a : ℤ) (η : ℝ)
    (hq : 1 ≤ q) (hqM : q ≤ M) (hcop : Nat.Coprime a.natAbs q)
    (hη : |η| ≤ 1 / (q : ℝ) ^ 2) :
    ‖characterRemainder M q a η‖ ≤
      300 * ((M : ℝ) / Real.sqrt (q : ℝ) + (M : ℝ) ^ ((4 : ℝ) / 5) +
          Real.sqrt ((M : ℝ) * (q : ℝ))) * (1 + Real.log M) ^ 4 +
        ((M : ℝ) + 1) / (q.totient : ℝ) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hS : ‖primeSum M ((a : ℝ) / q + η)‖ ≤
      300 * ((M : ℝ) / Real.sqrt (q : ℝ) + (M : ℝ) ^ ((4 : ℝ) / 5) +
          Real.sqrt ((M : ℝ) * (q : ℝ))) * (1 + Real.log M) ^ 4 := by
    rw [lcr_primeSum_eq_S]
    have hcop' : IsCoprime a (q : ℤ) := (lcr_coprime_iff_isCoprime a q).mp hcop
    have ha : |(a : ℝ) / (q : ℝ) + η - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
      simpa only [add_sub_cancel_left] using hη
    exact LeanLab.PNTPort.Vinogradov.vinogradov_minor hq hcop' ha hqM
  have hT : ‖((ArithmeticFunction.moebius q : ℝ) / q.totient : ℂ) *
      Kernel.T 0 (M + 1) η‖ ≤ ((M : ℝ) + 1) / (q.totient : ℝ) := by
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hweight : ‖((ArithmeticFunction.moebius q : ℝ) / q.totient : ℂ)‖ ≤
        1 / (q.totient : ℝ) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ hφ.le
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    have hTK : ‖Kernel.T 0 (M + 1) η‖ ≤ (M : ℝ) + 1 := by
      simpa using Kernel.norm_T_le 0 (M + 1) η
    calc ‖((ArithmeticFunction.moebius q : ℝ) / q.totient : ℂ) *
            Kernel.T 0 (M + 1) η‖
        = ‖((ArithmeticFunction.moebius q : ℝ) / q.totient : ℂ)‖ *
            ‖Kernel.T 0 (M + 1) η‖ := norm_mul _ _
      _ ≤ (1 / (q.totient : ℝ)) * ((M : ℝ) + 1) :=
          mul_le_mul hweight hTK (norm_nonneg _) (by positivity)
      _ = ((M : ℝ) + 1) / (q.totient : ℝ) := by ring
  unfold characterRemainder
  exact (norm_sub_le _ _).trans (add_le_add hS hT)

/-- A pointwise bound on the character remainder integrates to the arc estimate. -/
private theorem lcr_arc_integral_le_of_pointwise (M q : ℕ) (a : ℤ) (r C : ℝ)
    (hr : 0 ≤ r)
    (hbound : ∀ η ∈ Set.Icc (-r) r, ‖characterRemainder M q a η‖ ≤ C) :
    (∫ η in (-r)..r, ‖characterRemainder M q a η‖ ^ 2) ≤ 2 * r * C ^ 2 := by
  have hcont : Continuous (fun η : ℝ => ‖characterRemainder M q a η‖ ^ 2) := by
    unfold characterRemainder primeSum Kernel.T Kernel.e
    fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := -r) (b := r)
    (f := fun η => ‖characterRemainder M q a η‖ ^ 2)
    (g := fun _ => C ^ 2)
    (by linarith) (hcont.intervalIntegrable _ _) intervalIntegrable_const
    (fun η hη => pow_le_pow_left₀ (norm_nonneg _) (hbound η hη) 2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have heq : (r - -r) * C ^ 2 = 2 * r * C ^ 2 := by ring
  linarith

/-- LEAF: the small-modulus range of the character-remainder square-integral
estimate on the logarithmic window, where the modulus is at most the
seven-twentieths power of the prime cutoff. -/
theorem leaf_lcr_small_modulus (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (D B : ℝ) (hD : 0 < D) (hB : 0 < B) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (⌊c * N⌋₊ : ℝ) ^ (7 / 20 : ℝ) →
      (q : ℝ) ≤ fareyOrder F N H B →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
        (1 / ((q : ℝ) * fareyOrder F N H B)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-B) := by
  sorry

/-- Assembly of the logarithmic-window character-remainder estimate from the
large-modulus and small-modulus leaves, with a final case split on the size of
the modulus relative to the seven-twentieths power of the prime cutoff. -/
theorem leaf_logarithmic_character_remainder_split (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (D B : ℝ) (hD : 0 < D) (hB : 0 < B) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ fareyOrder F N H B →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
        (1 / ((q : ℝ) * fareyOrder F N H B)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-B) := by
  obtain ⟨C1, N1, hC1, hN1, hlarge⟩ :=
    leaf_lcr_large_modulus F hF c hc B hB
  obtain ⟨C2, N2, hC2, hN2, hsmall⟩ :=
    leaf_lcr_small_modulus F hF c hc D B hD hB
  refine ⟨C1 + C2, max N1 N2, add_pos hC1 hC2,
    le_trans hN1 (le_max_left N1 N2), ?_⟩
  intro N H hN hHlo hHhi q hq hqQ a hcop
  have hN1' : N1 ≤ N := (le_max_left N1 N2).trans hN
  have hN2' : N2 ≤ N := (le_max_right N1 N2).trans hN
  have hN3 : 3 ≤ N := hN1.trans hN1'
  have hN0 : 0 < N := by linarith
  have hlog0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hH0 : 0 ≤ H := by
    have hp : 0 < N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D :=
      mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hlog0 _)
    exact hp.le.trans hHlo
  have hC1le : C1 * N ≤ (C1 + C2) * N :=
    mul_le_mul_of_nonneg_right (by linarith [hC2]) hN0.le
  have hC2le : C2 * N ≤ (C1 + C2) * N :=
    mul_le_mul_of_nonneg_right (by linarith [hC1]) hN0.le
  have hlogpow : 0 ≤ Real.log N ^ (-B) := Real.rpow_nonneg hlog0.le _
  rcases le_or_gt ((⌊c * N⌋₊ : ℝ) ^ (7 / 20 : ℝ)) (q : ℝ) with hqge | hqlt
  · exact (hlarge N H hN1' hH0 hHhi q hq hqge hqQ a hcop).trans
      (mul_le_mul_of_nonneg_right hC1le hlogpow)
  · have hqle : (q : ℝ) ≤ (⌊c * N⌋₊ : ℝ) ^ (7 / 20 : ℝ) := hqlt.le
    exact (hsmall N H hN2' hHlo hHhi q hq hqle hqQ a hcop).trans
      (mul_le_mul_of_nonneg_right hC2le hlogpow)

end LeanLab.Perelli1996.LogarithmicWindows
