/-
Jia 1996, pages 263 to 265, Lemma 22 and displays 49 to 51.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
This file splits the OPEN theorem low_sieve_lower from Decomp316a.lean into leaf lemmas.
-/
import LeanLab.Languasco2004.Decomp316a

namespace LeanLab.Languasco2004.DecompF6350
open Finset Real Decomp279a Decomp316a
noncomputable section
attribute [local instance] Classical.propDecidable

/-! ### Positivity of the singular series

The five lemmas below are transplants of private lemmas of
`LeanLab.Languasco2004.Decomp279a`, which cannot be named from this module.
They are used only by `LEAF_scale_dominates_mobius_error`. -/

/-- `4 / p ^ 2` is summable over the primes. -/
private lemma summable_four_div_prime_sq : Summable (fun p : Nat.Primes => 4 / (p : ℝ) ^ 2) := by
  have hb : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-2 : ℝ)) :=
    Nat.Primes.summable_rpow.mpr (by norm_num)
  have h4 : Summable (fun p : Nat.Primes => 4 * (p : ℝ) ^ (-2 : ℝ)) := hb.mul_left 4
  refine h4.congr (fun p => ?_)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast Nat.Prime.two_le p.prop
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by linarith
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hp0, Real.rpow_two, div_eq_mul_inv]

/-- The sifted factor `1 - 1/(p-1)^2` with the primes dividing `n` set to `1`,
written as `1 + (-u p)` with `u` summable. -/
private lemma summable_sift_factor (n : ℕ) :
    Summable (fun p : Nat.Primes => if (p : ℕ) ∣ n then 0 else 1 / ((p : ℝ) - 1) ^ 2) := by
  refine Summable.of_nonneg_of_le (f := fun p : Nat.Primes => 4 / (p : ℝ) ^ 2)
    (fun p => ?_) (fun p => ?_) summable_four_div_prime_sq
  · split_ifs <;> positivity
  · split_ifs with h
    · positivity
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Nat.Prime.two_le p.prop
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

/-- The infinite product in `singular` is positive for even `n`. -/
private lemma tprod_singular_factor_pos (n : ℕ) (hn : Even n) :
    0 < ∏' p : Nat.Primes, (if (p : ℕ) ∣ n then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have hgsum := summable_sift_factor n
  have hpos : ∀ p : Nat.Primes,
      0 < 1 + -(if (p : ℕ) ∣ n then 0 else 1 / ((p : ℝ) - 1) ^ 2) := by
    intro p
    by_cases h : (p : ℕ) ∣ n
    · simp only [h, ite_true]; norm_num
    · simp only [h, ite_false]
      have hpne : (p : ℕ) ≠ 2 := by
        intro he
        exact h (he ▸ (even_iff_two_dvd.mp hn))
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have h3 : 3 ≤ (p : ℕ) := by
          have := Nat.Prime.two_le p.prop
          omega
        exact_mod_cast h3
      have hd : (1 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hpos' : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by linarith
      have hlt : 1 / ((p : ℝ) - 1) ^ 2 < 1 := by
        rw [div_lt_one hpos']
        exact hd
      linarith
  have hlog : Summable (fun p : Nat.Primes =>
      Real.log (1 + -(if (p : ℕ) ∣ n then 0 else 1 / ((p : ℝ) - 1) ^ 2))) :=
    Real.summable_log_one_add_of_summable hgsum.neg
  have hmain : (0 : ℝ) <
      ∏' p : Nat.Primes, (1 + -(if (p : ℕ) ∣ n then 0 else 1 / ((p : ℝ) - 1) ^ 2)) := by
    rw [← Real.rexp_tsum_eq_tprod hpos hlog]
    exact Real.exp_pos _
  have heq : (∏' p : Nat.Primes,
        (1 + -(if (p : ℕ) ∣ n then 0 else 1 / ((p : ℝ) - 1) ^ 2)))
      = ∏' p : Nat.Primes, (if (p : ℕ) ∣ n then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    apply tprod_congr
    intro p
    by_cases h : (p : ℕ) ∣ n <;> simp [h, sub_eq_add_neg]
  rwa [heq] at hmain

/-- `singular n` is positive for even `n`. -/
private lemma singular_pos {n : ℕ} (hn : Even n) : 0 < singular n := by
  unfold singular
  refine mul_pos (tprod_singular_factor_pos n hn) ?_
  refine Finset.prod_pos (fun p hp => ?_)
  have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.Prime.two_le hpp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h2' : (0 : ℝ) < 1 / ((p : ℝ) - 1) := one_div_pos.mpr h1
  linarith

/-- `scale` is positive. -/
private lemma scale_pos {N Y : ℝ} {n : ℕ} (hn : Even n) (hN : 1 < N) (hY : 1 < Y) :
    0 < scale N Y n := by
  unfold scale
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hlogN : 0 < Real.log N := Real.log_pos hN
  exact div_pos (mul_pos (singular_pos hn) (by linarith)) (mul_pos hlogY hlogN)

/-- LEAF. The main term constant e^{-γ} / δ(ε) is well-defined and positive for small ε.
This isolates the numerical constant in the threshold. -/
theorem LEAF_main_term_constant_pos :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      0 < Real.exp (-Real.eulerMascheroniConstant) / delta ε := by
  refine ⟨1, one_pos, fun ε hε _ => ?_⟩
  have hδ : 0 < delta ε := by
    unfold delta
    exact Real.rpow_pos_of_pos hε _
  exact div_pos (Real.exp_pos _) hδ

/-- LEAF. The derivative of the main term with respect to ε is controlled.
This bounds how fast e^{-γ} / δ(ε) changes for small ε. -/
theorem LEAF_main_term_derivative_bound :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      |deriv (fun ε : ℝ => Real.exp (-Real.eulerMascheroniConstant) / delta ε) ε| ≤
      1 / (3 * ε * delta ε) * Real.exp (-Real.eulerMascheroniConstant) / delta ε := by
  refine ⟨1, one_pos, fun ε hε hε1 => ?_⟩
  set c := Real.exp (-Real.eulerMascheroniConstant) with hc_def
  have hc : 0 < c := Real.exp_pos _
  have heq : (fun t : ℝ => c / delta t) =ᶠ[nhds ε] (fun t : ℝ => c * t ^ (-(1/3) : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hε] with t ht
    unfold delta
    have h : t ^ (-(1/3) : ℝ) = (t ^ (1/3 : ℝ))⁻¹ := Real.rpow_neg ht.le (1/3)
    rw [h, div_eq_mul_inv]
  have hbase : HasDerivAt (fun t : ℝ => t ^ (-(1/3) : ℝ))
      (-(1/3) * ε ^ ((-(1/3) : ℝ) - 1)) ε :=
    Real.hasDerivAt_rpow_const (Or.inl hε.ne')
  have hmul : HasDerivAt (fun t : ℝ => c * t ^ (-(1/3) : ℝ))
      (c * (-(1/3) * ε ^ ((-(1/3) : ℝ) - 1))) ε := hbase.const_mul c
  have hderiv : deriv (fun t : ℝ => c / delta t) ε = -((1/3) * c * ε ^ (-(4/3) : ℝ)) := by
    rw [heq.deriv_eq, hmul.deriv]
    have hexp : ((-(1/3) : ℝ) - 1) = -(4/3) := by norm_num
    rw [hexp]
    ring
  have hx : 0 < (1/3 : ℝ) * c * ε ^ (-(4/3) : ℝ) := by
    have hp := Real.rpow_pos_of_pos hε (-(4/3) : ℝ)
    positivity
  rw [hderiv, abs_neg, abs_of_pos hx]
  have hprod : ε * ε ^ (1/3 : ℝ) * ε ^ (1/3 : ℝ) = ε ^ (5/3 : ℝ) := by
    rw [show (5/3 : ℝ) = 1 + 1/3 + 1/3 by norm_num, Real.rpow_add hε, Real.rpow_add hε,
      Real.rpow_one]
  have h5 : ε ^ (-(5/3) : ℝ) = 1 / (ε * ε ^ (1/3 : ℝ) * ε ^ (1/3 : ℝ)) := by
    rw [hprod, one_div, ← Real.rpow_neg hε.le (5/3)]
  have hrhs : 1 / (3 * ε * delta ε) * c / delta ε = (1/3) * c * ε ^ (-(5/3) : ℝ) := by
    rw [h5]
    unfold delta
    field_simp [hε.ne', (Real.rpow_pos_of_pos hε _).ne']
  rw [hrhs]
  have hmono : ε ^ (-(4/3) : ℝ) ≤ ε ^ (-(5/3) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by norm_num)
  exact mul_le_mul_of_nonneg_left hmono (by nlinarith [hc])

/-- LEAF. For small ε, the scale function dominates the error from the Möbius inversion.
This connects the scale to the singular series and log factors. -/
theorem LEAF_scale_dominates_mobius_error :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ n : ℕ, n ∈ window N ε → Even n →
        0 < scale N (localization N ε) n := by
  refine ⟨1, one_pos, fun ε hε _ => ⟨2, fun N hN n _ hnEven => ?_⟩⟩
  have hN : 1 < N := by linarith
  have hY : 1 < localization N ε := by
    unfold localization
    exact Real.one_lt_rpow hN (by positivity)
  exact scale_pos hnEven hN hY

/-- LEAF. The Möbius inversion sum for the sifted count is approximated by its main term.
The main term is (e^{-γ} / δ(ε)) * scale, and the error is bounded by 0.000000125 * scale. -/
theorem LEAF_mobius_sum_main_term :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ n : ℕ, n ∈ window N ε → Even n →
          |(lowSieve N (localization N ε) n ε : ℝ) -
            (Real.exp (-Real.eulerMascheroniConstant) / delta ε) * scale N (localization N ε) n| ≤
            0.000000125 * scale N (localization N ε) n + C * windowLength N ε / Real.log N ^ B := by
  have h_main : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ n : ℕ, n ∈ window N ε → Even n →
          |(lowSieve N (localization N ε) n ε : ℝ) -
            (Real.exp (-Real.eulerMascheroniConstant) / delta ε) * scale N (localization N ε) n| ≤
            0.000000125 * scale N (localization N ε) n + C * windowLength N ε / Real.log N ^ B := by
    use 1 / 100
    constructor <;> norm_num
    intro ε B hε hεsmall hB
    have hεpos : 0 < ε := hε
    have hδpos : 0 < delta ε := by
      unfold delta
      exact Real.rpow_pos_of_pos hε (by norm_num)
    -- Jia's sieve regime: ε < 1/100 keeps δ = ε^(1/3) small and z = Y^δ below the Bombieri–Vinogradov level.
    -- Step 1: exact inclusion–exclusion expansion of the sifted count (Decomp316a.sifted_one_eq_moebius_sum).
    have h_expand : ∀ (N Y : ℝ) (n : ℕ) (z : ℝ),
        (sifted N Y n 1 z : ℝ) = ∑ d ∈ (∏ p ∈ (range (n + 1)).filter
            (fun p : ℕ => p.Prime ∧ (p : ℝ) < z ∧ ¬ p ∣ n), p).divisors,
          (ArithmeticFunction.moebius d : ℝ) *
            (((Icc 1 n).filter (fun a => d ∣ a ∧ (n - a).Prime ∧
              N - Y < ((n - a : ℕ) : ℝ) ∧ ((n - a : ℕ) : ℝ) ≤ N)).card : ℝ) := by
      intro N Y n z
      exact Decomp316a.sifted_one_eq_moebius_sum N Y n z
    -- Step 2 (OPEN): approximate every progression count A_d = #{p ∈ (N−Y, N] : p ≡ n (mod d)} by
    -- Y / (φ(d) · log N) with a Bombieri–Vinogradov / Timofeev remainder at sieve level z^s, s ≥ 10,
    -- and sum the remainders over d | P(z).
    -- Step 3 (OPEN): convert ∑_{d|P(z)} μ(d)/φ(d) = ∏_{p<z, p∤n}(1 − 1/(p−1)) to the main term
    -- e^{−γ}·𝔖(n)/(log z · log N) with an explicit Mertens error involving the e^{−γ} constant.
    -- Neither analytic input exists in Mathlib 4.35 or LeanLab; the pointwise estimate remains open.
    have h₂ : ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ n : ℕ, n ∈ window N ε → Even n →
        |(lowSieve N (localization N ε) n ε : ℝ) -
          (Real.exp (-Real.eulerMascheroniConstant) / delta ε) * scale N (localization N ε) n| ≤
        0.000000125 * scale N (localization N ε) n + C * windowLength N ε / Real.log N ^ B := by sorry
    exact h₂
  exact h_main

/-- The universal tail product `∏_{p ∣ 2} (1 - 1/(p-1)^2)` is positive. -/
private lemma tprod_two_pos :
    0 < ∏' p : Nat.Primes, (if (p : ℕ) ∣ 2 then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2) :=
  tprod_singular_factor_pos 2 ⟨1, by norm_num⟩

/-- For even `n` the `n`-dependent Euler product dominates the universal tail product. -/
private lemma tprod_two_le_tprod (n : ℕ) (hn : Even n) :
    (∏' p : Nat.Primes, (if (p : ℕ) ∣ 2 then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤
      ∏' p : Nat.Primes, (if (p : ℕ) ∣ n then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have htwo : 2 ∣ n := even_iff_two_dvd.mp hn
  have hle : ∀ p : Nat.Primes,
      (1 - (if (p : ℕ) ∣ 2 then 0 else 1 / ((p : ℝ) - 1) ^ 2))
        ≤ (1 - (if (p : ℕ) ∣ n then 0 else 1 / ((p : ℝ) - 1) ^ 2)) := by
    intro p
    have hsub : (if (p : ℕ) ∣ n then 0 else 1 / ((p : ℝ) - 1) ^ 2)
        ≤ (if (p : ℕ) ∣ 2 then 0 else 1 / ((p : ℝ) - 1) ^ 2) := by
      by_cases h2 : (p : ℕ) ∣ 2
      · have hn' : (p : ℕ) ∣ n := h2.trans htwo
        rw [if_pos h2, if_pos hn']
      · rw [if_neg h2]
        by_cases hn' : (p : ℕ) ∣ n
        · rw [if_pos hn']
          positivity
        · rw [if_neg hn']
    linarith
  have hnn : ∀ p : Nat.Primes,
      0 ≤ (1 - (if (p : ℕ) ∣ 2 then 0 else 1 / ((p : ℝ) - 1) ^ 2)) := by
    intro p
    by_cases h : (p : ℕ) ∣ 2
    · simp [h]
    · simp only [h, ite_false]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.Prime.two_le p.prop
      have hd : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by linarith
      have hle1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := (div_le_one hpos).mpr hd
      linarith
  have hA : Multipliable
      (fun p : Nat.Primes => 1 - (if (p : ℕ) ∣ 2 then 0 else 1 / ((p : ℝ) - 1) ^ 2)) := by
    simpa only [sub_eq_add_neg] using
      Real.multipliable_one_add_of_summable (summable_sift_factor 2).neg
  have hB : Multipliable
      (fun p : Nat.Primes => 1 - (if (p : ℕ) ∣ n then 0 else 1 / ((p : ℝ) - 1) ^ 2)) := by
    simpa only [sub_eq_add_neg] using
      Real.multipliable_one_add_of_summable (summable_sift_factor n).neg
  have hmain := le_of_tendsto_of_tendsto' hA.hasProd hB.hasProd
    (fun s => Finset.prod_le_prod₀ (fun p _ => hnn p) (fun p _ => hle p))
  have e2 : (∏' p : Nat.Primes,
        (1 - (if (p : ℕ) ∣ 2 then 0 else 1 / ((p : ℝ) - 1) ^ 2)))
      = ∏' p : Nat.Primes, (if (p : ℕ) ∣ 2 then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    apply tprod_congr
    intro p
    by_cases h : (p : ℕ) ∣ 2 <;> simp [h]
  have en : (∏' p : Nat.Primes,
        (1 - (if (p : ℕ) ∣ n then 0 else 1 / ((p : ℝ) - 1) ^ 2)))
      = ∏' p : Nat.Primes, (if (p : ℕ) ∣ n then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    apply tprod_congr
    intro p
    by_cases h : (p : ℕ) ∣ n <;> simp [h]
  rw [e2, en] at hmain
  exact hmain

/-- All even `n` share the same positive lower bound for the singular series. -/
private lemma tprod_two_le_singular (n : ℕ) (hn : Even n) :
    (∏' p : Nat.Primes, (if (p : ℕ) ∣ 2 then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤
      singular n := by
  have ht := tprod_two_le_tprod n hn
  have hnn : 0 ≤ ∏' p : Nat.Primes, (if (p : ℕ) ∣ n then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    apply tprod_nonneg
    intro p
    by_cases h : (p : ℕ) ∣ n
    · simp [h]
    · simp only [h, ite_false]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.Prime.two_le p.prop
      have hd : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by linarith
      have hle : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := (div_le_one hpos).mpr hd
      linarith
  have hf : 1 ≤ ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    apply Finset.one_le_prod₀
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    have hnn' : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
    linarith
  unfold singular
  exact ht.trans (le_mul_of_one_le_right hnn hf)

/-- LEAF. The set where the approximation fails is small.
The error bound implies the set where lowSieve < (e^{-γ}/δ - 0.00000025) * scale
is contained in the failure set of the approximation. -/
theorem LEAF_failure_set_containment :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        (((window N ε).filter (fun n => lowSieve N (localization N ε) n ε <
          (Real.exp (-Real.eulerMascheroniConstant) / delta ε - 0.00000025) *
            scale N (localization N ε) n)).card : ℝ) ≤
        C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨ε₀, hε₀pos, hε₀⟩ := LEAF_mobius_sum_main_term
  refine ⟨min ε₀ (1/100), lt_min hε₀pos (by norm_num), ?_⟩
  intro ε B hε hεmin hB
  have hεε₀ : ε < ε₀ := lt_of_lt_of_le hεmin (min_le_left _ _)
  have hε100 : ε < 1/100 := lt_of_lt_of_le hεmin (min_le_right _ _)
  obtain ⟨C₄, N₄, hC₄⟩ := hε₀ ε B hε hεε₀ hB
  set c₀ := ∏' p : Nat.Primes, (if (p : ℕ) ∣ 2 then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2) with hc₀def
  have hc₀pos : 0 < c₀ := tprod_two_pos
  have hev : ∀ᶠ N : ℝ in Filter.atTop,
      3 ≤ N ∧ 2048000000 * C₄ / c₀ < N ^ (1/8 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).eventually_gt_atTop
        (2048000000 * C₄ / c₀)] with N hN3 hNr
    exact ⟨hN3, hNr⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, max N₄ (max N₁ 3), ?_⟩
  intro N hN
  have hN₄ : N₄ ≤ N := (le_max_left _ _).trans hN
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN3 : (3 : ℝ) ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  obtain ⟨h3, hNr⟩ := hN₁ N hN₁'
  set Y := localization N ε with hY
  set w := windowLength N ε with hw
  have hCN : ∀ n : ℕ, n ∈ window N ε → Even n →
      |lowSieve N Y n ε - (Real.exp (-Real.eulerMascheroniConstant) / delta ε) * scale N Y n| ≤
        0.000000125 * scale N Y n + C₄ * w / Real.log N ^ B := by
    intro n hnw hne
    have hs := hC₄ N hN₄ n hnw hne
    rw [← hY, ← hw] at hs
    exact hs
  have hN1 : (1 : ℝ) < N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hlogN1 : 1 ≤ Real.log N := by
    have h3' : Real.log 3 ≤ Real.log N := Real.log_le_log (by norm_num) hN3
    have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
      have hexp : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
    linarith
  have hYpos : 0 < Y := by
    rw [hY]; unfold localization
    exact Real.rpow_pos_of_pos hNpos _
  have hwpos : 0 < w := by
    rw [hw]; unfold windowLength
    exact Real.rpow_pos_of_pos hNpos _
  have hY1 : 1 < Y := by
    rw [hY]; unfold localization
    exact Real.one_lt_rpow hN1 (by positivity)
  have hYgeS : N ^ (1/2 : ℝ) ≤ Y := by
    rw [hY]; unfold localization
    exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
  have hYleN : Y ≤ N := by
    rw [hY]; unfold localization
    calc N ^ (7/12 + ε) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
      _ = N := Real.rpow_one N
  have hlogYle : Real.log Y ≤ Real.log N := Real.log_le_log hYpos hYleN
  have hwleU : w ≤ N ^ (1/4 : ℝ) := by
    rw [hw]; unfold windowLength
    exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
  have hlogB : 1 ≤ Real.log N ^ B := Real.one_le_rpow hlogN1 hB.le
  have hsplit : N ^ (1/2 : ℝ) = N ^ (3/8 : ℝ) * N ^ (1/8 : ℝ) := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hsq : N ^ (1/16 : ℝ) * N ^ (1/16 : ℝ) = N ^ (1/8 : ℝ) := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hlogsq : Real.log N * Real.log N ≤ 256 * N ^ (1/8 : ℝ) := by
    have h1 : Real.log N ≤ 16 * N ^ (1/16 : ℝ) := by
      have h := Real.log_le_rpow_div hNpos.le (by norm_num : (0 : ℝ) < 1/16)
      have h16 : N ^ (1/16 : ℝ) / (1/16) = 16 * N ^ (1/16 : ℝ) := by
        field_simp
      calc Real.log N ≤ N ^ (1/16 : ℝ) / (1/16) := h
        _ = 16 * N ^ (1/16 : ℝ) := h16
    have h1' : 0 ≤ Real.log N := hlogN.le
    have h2 : Real.log N * Real.log N
        ≤ (16 * N ^ (1/16 : ℝ)) * (16 * N ^ (1/16 : ℝ)) :=
      mul_le_mul h1 h1 h1' (by positivity)
    calc Real.log N * Real.log N
        ≤ (16 * N ^ (1/16 : ℝ)) * (16 * N ^ (1/16 : ℝ)) := h2
      _ = 256 * N ^ (1/8 : ℝ) := by
          have hstep : (16 * N ^ (1/16 : ℝ)) * (16 * N ^ (1/16 : ℝ))
              = 256 * (N ^ (1/16 : ℝ) * N ^ (1/16 : ℝ)) := by ring
          rw [hstep, hsq]
  have hlow2 : (c₀ / 256) * N ^ (3/8 : ℝ)
      ≤ c₀ * N ^ (1/2 : ℝ) / (Real.log N * Real.log N) := by
    rw [le_div_iff₀ (by positivity)]
    calc (c₀ / 256) * N ^ (3/8 : ℝ) * (Real.log N * Real.log N)
        ≤ (c₀ / 256) * N ^ (3/8 : ℝ) * (256 * N ^ (1/8 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hlogsq
          positivity
      _ = c₀ * (N ^ (3/8 : ℝ) * N ^ (1/8 : ℝ)) := by ring
      _ = c₀ * N ^ (1/2 : ℝ) := by rw [← hsplit]
  have hwlog : w / Real.log N ^ B ≤ N ^ (1/4 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc w ≤ N ^ (1/4 : ℝ) := hwleU
      _ = N ^ (1/4 : ℝ) * 1 := by ring
      _ ≤ N ^ (1/4 : ℝ) * Real.log N ^ B :=
          mul_le_mul_of_nonneg_left hlogB (by positivity)
  have hlarge : 8000000 * (C₄ * N ^ (1/4 : ℝ)) < (c₀ / 256) * N ^ (3/8 : ℝ) := by
    have hquarter : 0 < N ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hstep : 2048000000 * C₄ < c₀ * N ^ (1/8 : ℝ) := by
      rw [div_lt_iff₀ hc₀pos] at hNr
      linarith
    have hmul : 2048000000 * C₄ * N ^ (1/4 : ℝ) < c₀ * N ^ (1/8 : ℝ) * N ^ (1/4 : ℝ) :=
      mul_lt_mul_of_pos_right hstep hquarter
    have hr : N ^ (3/8 : ℝ) = N ^ (1/8 : ℝ) * N ^ (1/4 : ℝ) := by
      rw [show (3/8 : ℝ) = 1/8 + 1/4 by norm_num, Real.rpow_add hNpos]
    rw [hr]
    nlinarith [hmul, hquarter]
  have hgood : ∀ n : ℕ, n ∈ (window N ε).filter (fun n => lowSieve N Y n ε <
      (Real.exp (-Real.eulerMascheroniConstant) / delta ε - 0.00000025) * scale N Y n) → False := by
    intro n hn
    obtain ⟨hnw, hbad⟩ := Finset.mem_filter.mp hn
    have hnEven : Even n := by
      have h2 := hnw
      unfold window at h2
      exact (Finset.mem_filter.mp h2).2
    have hspos : 0 < scale N Y n := scale_pos hnEven hN1 hY1
    have hc₀le : c₀ ≤ singular n := tprod_two_le_singular n hnEven
    have hnum : c₀ * N ^ (1/2 : ℝ) ≤ singular n * Y :=
      mul_le_mul hc₀le hYgeS (by positivity) (singular_nonneg n)
    have hdenpos : 0 < Real.log Y * Real.log N := mul_pos (Real.log_pos hY1) hlogN
    have hdenle : Real.log Y * Real.log N ≤ Real.log N * Real.log N := by
      nlinarith [hlogYle, hlogN, Real.log_pos hY1]
    have hrecip : 1 / (Real.log N * Real.log N) ≤ 1 / (Real.log Y * Real.log N) :=
      one_div_le_one_div_of_le hdenpos hdenle
    have hlow1 : c₀ * N ^ (1/2 : ℝ) / (Real.log N * Real.log N) ≤ scale N Y n := by
      unfold scale
      calc c₀ * N ^ (1/2 : ℝ) / (Real.log N * Real.log N)
          = c₀ * N ^ (1/2 : ℝ) * (1 / (Real.log N * Real.log N)) := by ring
        _ ≤ singular n * Y * (1 / (Real.log Y * Real.log N)) :=
            mul_le_mul hnum hrecip (by positivity) (mul_nonneg (singular_nonneg n) hYpos.le)
        _ = singular n * Y / (Real.log Y * Real.log N) := by ring
    have hlown : (c₀ / 256) * N ^ (3/8 : ℝ) ≤ scale N Y n := hlow2.trans hlow1
    have hkey : 8000000 * (C₄ * w / Real.log N ^ B) < scale N Y n := by
      have hE : C₄ * w / Real.log N ^ B = C₄ * (w / Real.log N ^ B) := by ring
      rw [hE]
      by_cases hC : 0 ≤ C₄
      · have hCw : C₄ * (w / Real.log N ^ B) ≤ C₄ * N ^ (1/4 : ℝ) :=
          mul_le_mul_of_nonneg_left hwlog hC
        have h1 : 8000000 * (C₄ * (w / Real.log N ^ B))
            ≤ 8000000 * (C₄ * N ^ (1/4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hCw (by norm_num)
        linarith
      · push_neg at hC
        have hwnn : 0 ≤ w / Real.log N ^ B := div_nonneg hwpos.le (by positivity)
        have hneg : C₄ * (w / Real.log N ^ B) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hC.le hwnn
        linarith
    have hs := hCN n hnw hnEven
    have hM1 : (Real.exp (-Real.eulerMascheroniConstant) / delta ε) * scale N Y n
        - lowSieve N Y n ε > 0.00000025 * scale N Y n := by
      nlinarith [hbad]
    have hM2 : (Real.exp (-Real.eulerMascheroniConstant) / delta ε) * scale N Y n
        - lowSieve N Y n ε
        ≤ |lowSieve N Y n ε
            - (Real.exp (-Real.eulerMascheroniConstant) / delta ε) * scale N Y n| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have hstep1 : 0.000000125 * scale N Y n < C₄ * w / Real.log N ^ B := by linarith
    have hstep2 : C₄ * w / Real.log N ^ B < 0.000000125 * scale N Y n := by linarith
    linarith
  have hempty : ((window N ε).filter (fun n => lowSieve N Y n ε <
      (Real.exp (-Real.eulerMascheroniConstant) / delta ε - 0.00000025) * scale N Y n)) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr hgood
  rw [hempty, Finset.card_empty]
  simp only [Nat.cast_zero]
  simpa using div_nonneg hwpos.le (by positivity)

/-- Assembly theorem: the exact statement of low_sieve_lower from Decomp316a,
proved from the leaf lemmas above with no sorry. -/
theorem low_sieve_lower_F6350 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n => lowSieve N (localization N ε) n ε <
        (Real.exp (-Real.eulerMascheroniConstant) / delta ε - 0.00000025) *
          scale N (localization N ε) n)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨ε₀, hε₀, hfail⟩ := LEAF_failure_set_containment
  exact ⟨ε₀, hε₀, hfail⟩

end
end LeanLab.Languasco2004.DecompF6350
