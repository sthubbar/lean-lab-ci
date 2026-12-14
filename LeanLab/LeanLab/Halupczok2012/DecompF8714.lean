import LeanLab.Halupczok2012.Split398aMinor

/-!
# Split of `leaf_B6` (`DensityHyp`) into paper leaves

Source: A. Perelli and J. Pintz, On the exceptional set for Goldbach's problem in short
intervals, J. London Math. Soc. 47, 1993, pages 41 to 49, here PP1993.
The density estimate of PP1993 p. 47 display 18 rests on Montgomery LNM 227
Theorem 12.1 and Huxley 1975.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompF8714

open Finset
open LeanLab.Halupczok2012.Split398aMinor
open scoped Classical

/-! ## Leaf 1: log power absorption -/

/-- LEAF: For every δ > 0 there exists C > 0 such that log^14(x) ≤ C * x^δ for all
x ≥ 2. Elementary real inequality; the log power is absorbed by any positive power. -/
theorem log_pow_fourteen_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → Real.log x ^ 14 ≤ C * x ^ δ := by
  sorry

/-! ## Leaf 2: zero repackaging -/

/-- LEAF: The sum over a family Z of zeros of L-functions is bounded by the sum over
all zeros of all characters in the rectangle {ρ | σ ≤ re ρ < 1, |im ρ| ≤ T}, each counted
with its analytic order. This is a repackaging: the hypothesis on Z ensures every element
is already a zero in that rectangle. -/
theorem zero_sum_le_total_rect {q : ℕ} [NeZero q] (σ T : ℝ) (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1)
    (hT : 2 ≤ T) (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ : ∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) :
    (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ Z χ, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
      (∑ χ : DirichletCharacter ℂ q,
        ∑ ρ ∈ (Finset.univ : Finset ℂ).filter (fun ρ =>
          χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T),
        (analyticOrderNatAt χ.LFunction ρ : ℝ)) := by
  sorry

/-! ## Leaf 3: single primitive character zero density -/

/-- LEAF: Montgomery LNM 227 Theorem 12.1, the zero-density estimate for a single
primitive Dirichlet character. For every δ > 0 there is C > 0 such that for all
q ≥ 1, T ≥ 2, σ ∈ [1/2, 1], and any primitive χ mod q,
N(σ, T, χ) ≤ C * (qT)^((12/5+δ)(1-σ)) * log^14(qT),
where N counts zeros with multiplicity in the rectangle. -/
theorem primitive_char_zero_density {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (T σ : ℝ), 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      (∑ ρ ∈ (Finset.univ : Finset ℂ).filter (fun ρ =>
        χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T),
        (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
        C * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) * Real.log ((q : ℝ) * T) ^ 14 := by
  sorry

/-! ## Leaf 4: sum over all characters bounded by sum over primitive characters -/

/-- LEAF: Every Dirichlet character mod q is induced by a primitive character mod some
divisor d of q. Hence the total zero count over all characters mod q is at most the sum
over divisors d of q of the zero count over primitive characters mod d. -/
theorem all_char_sum_le_primitive_divisor_sum {q : ℕ} [NeZero q] (σ T : ℝ)
    (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) (hT : 2 ≤ T) :
    (∑ χ : DirichletCharacter ℂ q,
      ∑ ρ ∈ (Finset.univ : Finset ℂ).filter (fun ρ =>
        χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T),
      (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
      (Nat.divisors q).sum (fun d =>
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          (fun χ => χ.IsPrimitive),
        ∑ ρ ∈ (Finset.univ : Finset ℂ).filter (fun ρ =>
          χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T),
        (analyticOrderNatAt χ.LFunction ρ : ℝ)) := by
  sorry

/-! ## Leaf 5: divisor count bound -/

/-- LEAF: The number of divisors of q is at most q for q ≥ 1. Trivial since each
divisor d of q satisfies 1 ≤ d ≤ q. -/
theorem card_divisors_le {q : ℕ} (hq : 1 ≤ q) :
    ((Nat.divisors q).card : ℝ) ≤ (q : ℝ) := by
  sorry

/-! ## Assembly -/

/-- Assembly of `DensityHyp` from the leaves above. For every δ > 0 there exists C > 0
such that for all q, T ≥ 2, σ ∈ [1/2, 1], and any family Z of zeros of L-functions mod q
with Re(ρ) ≥ σ and |Im(ρ)| ≤ T,
∑_{χ mod q} ∑_{ρ ∈ Z(χ)} ord(ρ) ≤ C * (qT)^((12/5+δ)(1-σ)) * log^14(qT). -/
theorem leaf_B6_F8714 : DensityHyp := by
  intro δ hδ
  obtain ⟨Clog, hClog, hlog⟩ := log_pow_fourteen_le_rpow hδ
  obtain ⟨Cprim, hCprim, hprim⟩ := primitive_char_zero_density hδ
  have hClogpos : 0 < Clog := hClog
  have hCprimpos : 0 < Cprim := hCprim
  set C := Cprim * (q := q) (max Clog 1) with hCdef
  have hCpos : 0 < C := by
    dsimp [C]
    have hmaxpos : 0 < max Clog 1 := lt_max_of_lt_right (by norm_num)
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro q _ T σ hT hσ hσ1 Z hZ
  have htotal := zero_sum_le_total_rect σ T hσ hσ1 hT Z hZ
  have hall := all_char_sum_le_primitive_divisor_sum σ T hσ hσ1 hT
  have hcard := card_divisors_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hT2 : (2 : ℝ) ≤ T := hT
  have hqt_ge_2 : 2 ≤ (q : ℝ) * T := by
    nlinarith
  have hlog_bound : Real.log ((q : ℝ) * T) ^ 14 ≤ Clog * ((q : ℝ) * T) ^ δ :=
    hlog ((q : ℝ) * T) hqt_ge_2
  have hprim_sum : (Nat.divisors q).sum (fun d =>
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive),
      ∑ ρ ∈ (Finset.univ : Finset ℂ).filter (fun ρ =>
        χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T),
      (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
      C * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) * Real.log ((q : ℝ) * T) ^ 14 := by
    calc
      (Nat.divisors q).sum (fun d =>
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive),
        ∑ ρ ∈ (Finset.univ : Finset ℂ).filter (fun ρ =>
          χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T),
        (analyticOrderNatAt χ.LFunction ρ : ℝ))
      ≤ (Nat.divisors q).sum (fun d =>
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive),
          Cprim * ((d : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) * Real.log ((d : ℝ) * T) ^ 14) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
        have hdpos : 1 ≤ d := by
          have hne : d ≠ 0 := by
            intro hzero; rw [hzero] at hdvd; exact Nat.not_dvd_zero q hdvd
          exact Nat.one_le_iff_ne_zero.mpr hne
        have hd_real_pos : 0 < (d : ℝ) := by exact_mod_cast hdpos
        have hdT_ge_2 : 2 ≤ (d : ℝ) * T := by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
          nlinarith
        have h_each_prim := hprim d (T := T) (σ := σ) hT hσ hσ1
        refine Finset.sum_le_sum (fun χ hχ => ?_)
        have hχprim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
        exact h_each_prim χ hχprim
      _ ≤ (Nat.divisors q).sum (fun d =>
          Cprim * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) * Real.log ((q : ℝ) * T) ^ 14) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
        have hd_le_q : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd (by
          have hne : q ≠ 0 := NeZero.ne q; exact Nat.pos_of_ne_zero hne) hdvd
        have h_nonneg : 0 ≤ Cprim * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) *
            Real.log ((q : ℝ) * T) ^ 14 := by
          positivity
        have h_base : (d : ℝ) * T ≤ (q : ℝ) * T := by
          nlinarith
        have h_exp_nonneg : 0 ≤ (12 / 5 + δ) * (1 - σ) := by
          have h12_5 : (0 : ℝ) ≤ 12 / 5 := by norm_num
          have h_nonneg_1mσ : 0 ≤ 1 - σ := by linarith
          positivity
        have h_pow_le : ((d : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) ≤
            ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) :=
          Real.rpow_le_rpow (by positivity) h_base h_exp_nonneg
        have h_log_le : Real.log ((d : ℝ) * T) ^ 14 ≤ Real.log ((q : ℝ) * T) ^ 14 := by
          have h_log_nonneg : 0 ≤ Real.log ((d : ℝ) * T) :=
            Real.log_nonneg (by
              have : (1 : ℝ) ≤ (d : ℝ) * T := by
                have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
                  have hdpos' : 1 ≤ d := by
                    have hne : d ≠ 0 := by
                      intro hzero; rw [hzero] at hdvd; exact Nat.not_dvd_zero q hdvd
                    exact Nat.one_le_iff_ne_zero.mpr hne
                  exact_mod_cast hdpos'
                nlinarith
              exact this)
          have h_log_le' : Real.log ((d : ℝ) * T) ≤ Real.log ((q : ℝ) * T) :=
            Real.log_le_log (by positivity) h_base
          nlinarith
        have h_term : Cprim * ((d : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) *
            Real.log ((d : ℝ) * T) ^ 14 ≤
            Cprim * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) *
            Real.log ((q : ℝ) * T) ^ 14 := by
          nlinarith
        exact h_term
      _ = ((Nat.divisors q).card : ℝ) *
          (Cprim * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) * Real.log ((q : ℝ) * T) ^ 14) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (Cprim * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) *
          Real.log ((q : ℝ) * T) ^ 14) := by
        have h_nonneg_inner : 0 ≤ Cprim * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) *
            Real.log ((q : ℝ) * T) ^ 14 := by positivity
        nlinarith
      _ ≤ (q : ℝ) * T * (Cprim * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) *
          Real.log ((q : ℝ) * T) ^ 14) := by
        have h_nonneg_inner : 0 ≤ Cprim * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) *
            Real.log ((q : ℝ) * T) ^ 14 := by positivity
        have hq_le_qt : (q : ℝ) ≤ (q : ℝ) * T := by
          have hT1 : (1 : ℝ) ≤ T := by linarith
          nlinarith [hq1]
        nlinarith
      _ = Cprim * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ) + 1) *
          Real.log ((q : ℝ) * T) ^ 14 := by
        ring
      _ ≤ Cprim * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) *
          (Clog * ((q : ℝ) * T) ^ δ) * Real.log ((q : ℝ) * T) ^ 14 := by
        have h_exp_le : (12 / 5 + δ) * (1 - σ) + 1 ≤ (12 / 5 + δ) * (1 - σ) + δ := by
          have h1mσ_le_one : 1 - σ ≤ 1 := by linarith
          nlinarith
        have h_base_ge_1 : 1 ≤ (q : ℝ) * T := by nlinarith
        have h_pow_le : ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ) + 1) ≤
            ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ) + δ) :=
          Real.rpow_le_rpow_of_exponent_le h_base_ge_1 h_exp_le
        have h_split : ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ) + δ) =
            ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) * ((q : ℝ) * T) ^ δ := by
          rw [Real.rpow_add (by positivity : 0 < (q : ℝ) * T)]
          ring
        rw [h_split] at h_pow_le
        have h_nonneg_log : 0 ≤ Real.log ((q : ℝ) * T) ^ 14 := by positivity
        nlinarith
      _ = (Cprim * Clog) * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) *
          ((q : ℝ) * T) ^ δ * Real.log ((q : ℝ) * T) ^ 14 := by ring
      _ = C * ((q : ℝ) * T) ^ ((12 / 5 + δ) * (1 - σ)) * Real.log ((q : ℝ) * T) ^ 14 := by
        dsimp [C]
        have h_max_ge : Clog ≤ max Clog 1 := le_max_left _ _
        have h_nonneg_factor : 0 ≤ ((q : ℝ) * T) ^ δ * Real.log ((q : ℝ) * T) ^ 14 := by
          positivity
        nlinarith
  linarith [htotal, hall, hprim_sum]

end LeanLab.Halupczok2012.DecompF8714
