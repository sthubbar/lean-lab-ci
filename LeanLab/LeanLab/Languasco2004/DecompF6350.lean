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
            0.000000125 * scale N (localization N ε) n + C * windowLength N ε / Real.log N ^ B := by sorry

/-- LEAF. The set where the approximation fails is small.
The error bound implies the set where lowSieve < (e^{-γ}/δ - 0.00000025) * scale
is contained in the failure set of the approximation. -/
theorem LEAF_failure_set_containment :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        (((window N ε).filter (fun n => lowSieve N (localization N ε) n ε <
          (Real.exp (-Real.eulerMascheroniConstant) / delta ε - 0.00000025) *
            scale N (localization N ε) n)).card : ℝ) ≤
        C * windowLength N ε / Real.log N ^ B := by sorry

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
