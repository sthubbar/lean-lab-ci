import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import LeanLab.ChebyshevExplicit.Psi30Quadratic
import LeanLab.LiuWang2002.ThetaScan352
import LeanLab.HelfgottMajor.SPLIT_bennett_two_sided_zero_count
import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_davenport_classification481

/-!
Supporting estimates for Yamada 2015, Lemma 7.2, page 23, eqs 101 and 102.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ChenExplicit.L72PrimeSum

open Finset Real DirichletCharacter
open scoped Classical
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_le_log vonMangoldt_nonneg)

/-- Decay budget for the ordinary zeros in the repair of Yamada page 23 eq 101.
The denominator allows ten in the zero free region constant. -/
theorem ordinaryZero_decay {u L : ℝ} (hL : 36 ≤ L) (hu : exp L / 8 ≤ u)
    (hlog : log u ≤ L + 1) :
    80 * (L + 1) * u ^ 30 * exp (-(u / (800 * (L + 1)))) ≤ 1 / u ^ 25 := by
  have hu0 : 0 < u := (div_pos (exp_pos L) (by norm_num : (0 : ℝ) < 8)).trans_le hu
  have hL0 : 0 < L + 1 := by linarith
  have h36 : (2 : ℝ) ^ 36 ≤ exp 36 := by
    rw [show exp (36 : ℝ) = exp 1 ^ 36 by
      simpa only [Nat.cast_ofNat, mul_one] using exp_nat_mul (1 : ℝ) 36]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le 36
  have hE : (L + 1) / 37 ≤ exp ((L - 36) / 2) := by
    linarith [add_one_le_exp ((L - 36) / 2)]
  have hsq := pow_le_pow_left₀ (show 0 ≤ (L + 1) / 37 by positivity) hE 2
  rw [← exp_nat_mul, show (↑(2 : ℕ) : ℝ) * ((L - 36) / 2) = L - 36 by push_cast; ring] at hsq
  have hsq' : (L + 1)^2 ≤ 37^2 * exp (L - 36) := by nlinarith
  have hlarge : 864000 * (L + 1)^2 ≤ exp L := by
    calc
      864000 * (L + 1)^2 ≤ 864000 * 37^2 * exp (L - 36) := by nlinarith
      _ ≤ (2 : ℝ)^36 * exp (L - 36) :=
        mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le
      _ ≤ exp 36 * exp (L - 36) := mul_le_mul_of_nonneg_right h36 (exp_pos _).le
      _ = exp L := by rw [← exp_add]; congr 1; ring
  have hdecay : 135 * (L + 1) ≤ u / (800 * (L + 1)) := by
    apply (le_div_iff₀ (by positivity : 0 < 800 * (L + 1))).mpr
    nlinarith
  have hp : u ^ 55 ≤ exp (55 * (L + 1)) := by
    rw [← exp_log hu0, ← exp_nat_mul]
    apply exp_le_exp.mpr
    push_cast
    linarith
  apply (le_div_iff₀ (pow_pos hu0 25)).mpr
  calc
    _ = 80 * (L + 1) * u ^ 55 * exp (-(u / (800 * (L + 1)))) := by ring
    _ ≤ exp (80 * (L + 1)) * exp (55 * (L + 1)) * exp (-(u / (800 * (L + 1)))) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith [add_one_le_exp (80 * (L + 1))]) hp (by positivity) (by positivity))
        (exp_pos _).le
    _ ≤ 1 := by
      rw [← exp_add, ← exp_add, exp_le_one_iff]
      linarith

/-- Partial summation for a nonnegative decreasing weight on a natural interval.
Used for the twisted prime sum in Yamada page 23 eq 101. -/
theorem norm_sum_Ico_smul_le (f : ℕ → ℝ) (g : ℕ → ℂ) {m n : ℕ} {B : ℝ} (hmn : m < n)
    (hf : AntitoneOn f (Set.Icc m (n - 1))) (hf0 : 0 ≤ f (n - 1))
    (hB : ∀ i ∈ Icc m n, ‖∑ j ∈ range i, g j‖ ≤ B) :
    ‖∑ i ∈ Ico m n, f i • g i‖ ≤ 2 * f m * B := by
  have hlast : m ≤ n - 1 := Nat.le_sub_one_of_lt hmn
  have hfirst0 : 0 ≤ f m := hf0.trans (hf ⟨le_rfl, hlast⟩ ⟨hlast, le_rfl⟩ hlast)
  have hstep (i : ℕ) (hi : i ∈ Ico m (n - 1)) : f (i + 1) ≤ f i := by
    obtain ⟨hil, hir⟩ := mem_Ico.mp hi
    exact hf ⟨hil, hir.le⟩ ⟨hil.trans (Nat.le_succ i), Nat.succ_le_of_lt hir⟩ (Nat.le_succ i)
  have htop : ‖f (n - 1) • (∑ i ∈ range n, g i)‖ ≤ f (n - 1) * B := by
    rw [norm_smul, Real.norm_of_nonneg hf0]
    exact mul_le_mul_of_nonneg_left (hB _ (mem_Icc.mpr ⟨hmn.le, le_rfl⟩)) hf0
  have hbot : ‖f m • (∑ i ∈ range m, g i)‖ ≤ f m * B := by
    rw [norm_smul, Real.norm_of_nonneg hfirst0]
    exact mul_le_mul_of_nonneg_left (hB _ (mem_Icc.mpr ⟨le_rfl, hmn.le⟩)) hfirst0
  have hsum :
      ‖∑ i ∈ Ico m (n - 1), (f (i + 1) - f i) • (∑ j ∈ range (i + 1), g j)‖ ≤
        (f m - f (n - 1)) * B := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Ico m (n - 1), (f i - f (i + 1)) * B := by
        refine sum_le_sum fun i hi => ?_
        have hi' := mem_Ico.mp hi
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hstep i hi)), neg_sub]
        exact mul_le_mul_of_nonneg_left
          (hB _ (mem_Icc.mpr ⟨hi'.1.trans (Nat.le_succ i), (Nat.succ_le_of_lt hi'.2).trans (Nat.sub_le _ _)⟩))
          (sub_nonneg.mpr (hstep i hi))
      _ = _ := by rw [← sum_mul, sum_Ico_eq_sub _ hlast, sum_range_sub', sum_range_sub']; ring
  rw [sum_Ico_by_parts f g hmn]
  let A : ℂ := f (n - 1) • (∑ i ∈ range n, g i)
  let D : ℂ := f m • (∑ i ∈ range m, g i)
  let E : ℂ := ∑ i ∈ Ico m (n - 1), (f (i + 1) - f i) • (∑ j ∈ range (i + 1), g j)
  change ‖A - D - E‖ ≤ _
  calc
    ‖A - D - E‖ ≤ ‖A - D‖ + ‖E‖ := norm_sub_le _ _
    _ ≤ ‖A‖ + ‖D‖ + ‖E‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ f (n - 1) * B + f m * B + (f m - f (n - 1)) * B :=
      add_le_add (add_le_add htop hbot) hsum
    _ = _ := by ring

/-- The twisted prime power error is at most the untwisted error.
This transfers the bound for ψ to the log weighted prime sum in Yamada page 23 eq 101. -/
theorem norm_psi_sub_theta_le {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x) :
    ‖(∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod q)) -
      ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (Real.log p : ℂ) * χ (p : ZMod q)‖ ≤
      2 * √x * Real.log x := by
  classical
  have hprime :
      ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (Real.log p : ℂ) * χ (p : ZMod q) =
        ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (vonMangoldt p : ℂ) * χ (p : ZMod q) := by
    refine sum_congr rfl fun p hp => ?_
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [hprime, ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime
    (fun n => (vonMangoldt n : ℂ) * χ (n : ZMod q)), add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬n.Prime),
      ‖(vonMangoldt n : ℂ) * χ (n : ZMod q)‖)
        ≤ ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬n.Prime), vonMangoldt n := by
          refine sum_le_sum fun n _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
          exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
    _ = Chebyshev.psi x - Chebyshev.theta x := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, ← Icc_add_one_left_eq_Ioc, zero_add]
    _ ≤ 2 * √x * Real.log x := Chebyshev.psi_sub_theta_le hx

/-- The R3 term of Bordignon 2021, Theorem 3.4, page 1426, is at most
x times the cube of log x divided by T for log x at least 100.
The parameter u stands for log x and C is the Euler constant. -/
theorem bordignon_R3_le {x u T C : ℝ} (hx : 1 ≤ x) (hu : 100 ≤ u) (hT : 0 < T) (hC : 0 ≤ C) :
    ((u - C + 0.1877 / u + (2 : ℝ) ^ (1 + 1 / u)) *
      ((x * u + 3 * x / 2 - 1 / 2) * u + x * (u + log 2 + 2) * (u + log 2))) /
        (π * T * log 2) ≤ x * u ^ 3 / T := by
  have hx0 : 0 ≤ x := by linarith
  have hu0 : 0 < u := by linarith
  have hInv : 1 / u ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hu
  have hs : √(2 : ℝ) ≤ 29 / 20 := sqrt_le_iff.mpr (by norm_num)
  have hpow : (2 : ℝ) ^ (1 + 1 / u) ≤ 29 / 10 := by
    calc
      _ ≤ (2 : ℝ) ^ ((1 : ℝ) + 1 / 2) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * √(2 : ℝ) := by rw [rpow_add (by norm_num), rpow_one, sqrt_eq_rpow]
      _ ≤ _ := by linarith
  have hA : u - C + 0.1877 / u + (2 : ℝ) ^ (1 + 1 / u) ≤ 1.03 * u := by
    have h := mul_le_mul_of_nonneg_left hInv (by norm_num : (0 : ℝ) ≤ 0.1877)
    rw [mul_one_div] at h
    linarith
  have hl : log (2 : ℝ) ≤ 0.7 := by linarith [log_two_lt_d9]
  have hl0 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have hB0 : 0 ≤ (x * u + 3 * x / 2 - 1 / 2) * u + x * (u + log 2 + 2) * (u + log 2) := by
    have hx1 : 1 ≤ x * u := by nlinarith [mul_nonneg (show 0 ≤ x - 1 by linarith) hu0.le]
    exact add_nonneg (mul_nonneg (by linarith) hu0.le) (by positivity)
  have hB : (x * u + 3 * x / 2 - 1 / 2) * u + x * (u + log 2 + 2) * (u + log 2) ≤
      2.05 * x * u ^ 2 := by
    have h₁ : x * u + 3 * x / 2 - 1 / 2 ≤ 1.015 * x * u := by
      have h := mul_le_mul_of_nonneg_left hu hx0
      nlinarith
    have h₂ : u + log 2 + 2 ≤ 1.027 * u := by linarith
    have h₃ : u + log 2 ≤ 1.007 * u := by linarith
    calc
      _ ≤ (1.015 * x * u) * u + x * ((1.027 * u) * (1.007 * u)) := by
        rw [mul_assoc x]
        exact add_le_add (mul_le_mul_of_nonneg_right h₁ hu0.le)
          (mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₃ (by positivity) (by positivity)) hx0)
      _ ≤ _ := by nlinarith [mul_nonneg hx0 (sq_nonneg u)]
  have hp : (2.1115 : ℝ) ≤ π * log 2 := by
    have h := mul_le_mul (show (3.14 : ℝ) ≤ π by exact pi_gt_d2.le)
      (show (0.69 : ℝ) ≤ log 2 by linarith [log_two_gt_d9])
      (by norm_num) pi_pos.le
    linarith
  apply (div_le_iff₀ (by positivity : 0 < π * T * log 2)).2
  calc
    _ ≤ (1.03 * u) * (2.05 * x * u ^ 2) := mul_le_mul hA hB hB0 (by positivity)
    _ = 2.1115 * (x * u ^ 3) := by ring
    _ ≤ (π * log 2) * (x * u ^ 3) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by field_simp

/-- Ordinary zeros counted with multiplicity satisfy the required log saving.
This is the finite sum step for Yamada page 23 eq 101. -/
theorem ordinaryZero_sum (s : Multiset ℂ) {x L : ℝ} (hx : 0 < x) (hL : 36 ≤ L)
    (hxlow : exp L / 8 ≤ log x) (hxhigh : log (log x) ≤ L + 1)
    (hcard : (s.card : ℝ) ≤ 40 * (L + 1) * log x ^ 30)
    (hgap : ∀ ρ ∈ s, 1 / 2 ≤ ρ.re ∧ log x / (800 * (L + 1)) ≤ (1 - ρ.re) * log x) :
    (s.map (fun ρ => x ^ ρ.re / ‖ρ‖)).sum ≤ x / log x ^ 25 := by
  let d := log x / (800 * (L + 1))
  have hterm (ρ : ℂ) (hρ : ρ ∈ s) : x ^ ρ.re / ‖ρ‖ ≤ 2 * x * exp (-d) := by
    have hnorm : (1 / 2 : ℝ) ≤ ‖ρ‖ := (hgap ρ hρ).1.trans (Complex.re_le_norm _)
    have he : x ^ ρ.re ≤ x * exp (-d) := by
      rw [rpow_def_of_pos hx, ← exp_log hx, ← exp_add, log_exp]
      exact exp_le_exp.mpr (by dsimp [d]; linarith only [(hgap ρ hρ).2, log_exp (log x)])
    calc
      _ ≤ x ^ ρ.re / (1 / 2) :=
        div_le_div_of_nonneg_left (rpow_nonneg hx.le _) (by norm_num) hnorm
      _ ≤ _ := by linarith
  have hsum : (s.map (fun ρ => x ^ ρ.re / ‖ρ‖)).sum ≤ (s.card : ℝ) * (2 * x * exp (-d)) := by
    have h := Multiset.sum_le_card_nsmul
      (s.map (fun ρ => x ^ ρ.re / ‖ρ‖)) (2 * x * exp (-d)) (fun a ha => by
        obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp ha
        exact hterm ρ hρ)
    rw [Multiset.card_map, nsmul_eq_mul] at h
    exact h
  calc
    _ ≤ (s.card : ℝ) * (2 * x * exp (-d)) := hsum
    _ ≤ (40 * (L + 1) * log x ^ 30) * (2 * x * exp (-d)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = x * (80 * (L + 1) * log x ^ 30 * exp (-d)) := by ring
    _ ≤ x * (1 / log x ^ 25) := mul_le_mul_of_nonneg_left
      (ordinaryZero_decay hL hxlow hxhigh) hx.le
    _ = _ := by rw [mul_one_div]

/-- An exponential dominates the polynomial terms from the remainder in
Bordignon 2021 Theorem 3.4 page 1426 at the Chen scale. -/
theorem huge_exp_half {u : ℝ} (hu : (2 : ℝ)^32 ≤ u) :
    (10 : ℝ)^10 * u ^ 56 ≤ exp (u / 2) := by
  have hu0 : 0 ≤ u := (by positivity : 0 ≤ (2 : ℝ)^32).trans hu
  have hn :
      (10 : ℝ)^10 * ((2 : ℝ)^80 * (↑(Nat.factorial 80) : ℝ)) ≤ ((2 : ℝ)^32)^24 := by
    norm_num [Nat.factorial]
  have hk := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ)^32) hu 24
  have hcoef := mul_le_mul_of_nonneg_right (hn.trans hk) (pow_nonneg hu0 56)
  refine le_trans ?_ (pow_div_factorial_le_exp (x := u / 2) (by positivity) 80)
  rw [div_pow, div_div]
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^80 * (↑(Nat.factorial 80) : ℝ))).2
  calc
    _ = ((10 : ℝ)^10 * ((2 : ℝ)^80 * (↑(Nat.factorial 80) : ℝ))) * u^56 := by ring
    _ ≤ u^24 * u^56 := hcoef
    _ = _ := by ring

/-- The discrete endpoint correction and logarithmic loss fit the prime sum
allowance derived from Yamada page 23 eqs 101 and 102. -/
theorem prime_sum_budget {u : ℝ} (hu : (2 : ℝ)^32 ≤ u) :
    1 + (8 * (9 : ℝ)^26) * exp u / u ^ 26 ≤ exp (-147) * exp u / u^16 := by
  have hu1 : 1 ≤ u := (by norm_num : (1 : ℝ) ≤ 2^32).trans hu
  have hu0 : 0 < u := by linarith
  have h147 : exp (147 : ℝ) ≤ (3 : ℝ)^147 := by
    rw [show exp (147 : ℝ) = exp 1 ^ 147 by
      simpa only [Nat.cast_ofNat, mul_one] using exp_nat_mul (1 : ℝ) 147]
    exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
  have hA : 2 * exp (147 : ℝ) * u^16 ≤ exp u := by
    calc
      _ ≤ (2 * (3 : ℝ)^147) * u^16 := by gcongr
      _ ≤ u^40 * u^16 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (by norm_num : 2 * (3 : ℝ)^147 ≤ ((2 : ℝ)^32)^40).trans
          (pow_le_pow_left₀ (by positivity) hu 40)
      _ ≤ (10 : ℝ)^10 * u^56 := by
        rw [← pow_add]
        norm_num
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ exp (u / 2) := huge_exp_half hu
      _ ≤ exp u := exp_le_exp.mpr (by linarith)
  have hB : 2 * (8 * (9 : ℝ)^26) * exp 147 ≤ u^10 := by
    calc
      _ ≤ 2 * (8 * (9 : ℝ)^26) * 3^147 := mul_le_mul_of_nonneg_left h147 (by norm_num)
      _ ≤ ((2 : ℝ)^32)^10 := by norm_num
      _ ≤ u^10 := pow_le_pow_left₀ (by positivity) hu _
  have hleft : 1 ≤ exp (-147) * exp u / u ^ 16 / 2 := by
    rw [div_div, exp_neg]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]
    apply (le_inv_mul_iff₀ (exp_pos 147)).mpr
    linarith
  have hright : (8 * (9 : ℝ)^26) * exp u / u ^ 26 ≤ exp (-147) * exp u / u ^ 16 / 2 := by
    rw [div_div, exp_neg]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [mul_assoc ((exp (147 : ℝ))⁻¹)]
    apply (le_inv_mul_iff₀ (exp_pos 147)).mpr
    have h := mul_le_mul_of_nonneg_right hB (show 0 ≤ exp u * u^16 by positivity)
    linear_combination h
  linarith

/-- A uniform bound on log weighted character prefixes gives an interval estimate
by discrete Abel summation, with one endpoint term. Yamada page 23 eq 101. -/
theorem prime_interval_of_theta {q : ℕ} (χ : DirichletCharacter ℂ q) {a b : ℕ} {B : ℝ}
    (ha : 2 ≤ a) (hab : a < b)
    (hθ : ∀ t ∈ Ico a b,
      ‖∑ p ∈ (Icc 1 t).filter Nat.Prime, (log p : ℂ) * χ (p : ZMod q)‖ ≤ B) :
    ‖∑ p ∈ (Ico a b).filter Nat.Prime, χ (p : ZMod q)‖ ≤ 1 + 2 * B / log a := by
  classical
  let f (n : ℕ) := (log (n : ℝ))⁻¹
  let g (n : ℕ) : ℂ := if n.Prime then log (n : ℝ) • χ (n : ZMod q) else 0
  let v (n : ℕ) : ℂ := if n.Prime then χ (n : ZMod q) else 0
  have hlog {n : ℕ} (hn : a ≤ n) : 0 < log (n : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < n by omega))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hθ a (mem_Ico.mpr ⟨le_rfl, hab⟩))
  have hfmono {i j : ℕ} (hai : a ≤ i) (hij : i ≤ j) : f j ≤ f i :=
    (inv_le_inv₀ (hlog (hai.trans hij)) (hlog hai)).2
      (log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hij))
  have hv (n : ℕ) (hn : a ≤ n) : f n • g n = v n := by
    by_cases hp : n.Prime
    · simp only [f, g, v, ite_eq_left hp, smul_smul, inv_mul_cancel₀ (hlog hn).ne', one_smul]
    · simp [g, v, hp]
  have hg (t : ℕ) :
      (∑ i ∈ range (t + 1), g i) =
        ∑ p ∈ (Icc 1 t).filter Nat.Prime, (log p : ℂ) * χ (p : ZMod q) := by
    rw [sum_filter]
    simp only [← Complex.real_smul]
    change _ = ∑ i ∈ Icc 1 t, g i
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega : 1 ≤ t+1), sum_range_one]
    simp [g]
  have hva : ‖v a‖ ≤ 1 := by
    unfold v
    split_ifs
    · exact χ.norm_le_one _
    · simp
  rw [sum_filter, sum_eq_sum_Ico_succ_bot hab]
  change ‖v a + ∑ i ∈ Ico (a + 1) b, v i‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add hva ?_)
  by_cases h : a + 1 < b
  · rw [show (∑ i ∈ Ico (a + 1) b, v i) = ∑ i ∈ Ico (a + 1) b, f i • g i by
        exact sum_congr rfl fun i hi => (hv i (by have := (mem_Ico.mp hi).1; omega)).symm]
    have hbound :
        ‖∑ i ∈ Ico (a + 1) b, f i • g i‖ ≤ 2 * f (a + 1) * B := by
      apply norm_sum_Ico_smul_le f g h
      · intro i hi j _ hij
        have hai : a + 1 ≤ i := hi.1
        exact hfmono (by omega : a ≤ i) hij
      · exact inv_nonneg.mpr (hlog (by omega : a ≤ b - 1)).le
      · intro i hi
        have hi' := mem_Icc.mp hi
        have he : i - 1 + 1 = i := by omega
        rw [← he, hg]
        exact hθ _ (mem_Ico.mpr ⟨by omega, by omega⟩)
    refine hbound.trans ?_
    have he : 2 * B / log a = 2 * f a * B := by dsimp [f]; rw [div_eq_mul_inv]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hfmono le_rfl (Nat.le_succ a)) (by norm_num)) hB
  · simp [show Ico (a+1) b = ∅ from Ico_eq_empty_of_le (by omega)]
    positivity

/-- Scalar lower bound for the Bordignon exceptional gap with exponent 1.29.
Bordignon arXiv 1809.05226v2 pages 2 and 3 Theorem 1.3 and Yamada page 23 eq 101. -/
theorem exceptional_budget {L : ℝ} (hL : 36 ≤ L) :
    30 * L ≤ 10 * exp (0.355 * L) / (1.6641 * L ^ 2) := by
  have hL0 : 0 < L := by linarith
  have hbase : (250000 : ℝ) ≤ exp (0.355 * 36) := by
    have h12 : (2.7 : ℝ)^12 ≤ exp 12 := by
      rw [show exp (12 : ℝ) = exp 1 ^ 12 by
        simpa only [Nat.cast_ofNat, mul_one] using exp_nat_mul (1 : ℝ) 12]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 12
    calc
      _ ≤ (2.7 : ℝ)^12 * 1.78 := by norm_num
      _ ≤ exp 12 * exp 0.78 :=
        mul_le_mul h12 (by linarith [add_one_le_exp (0.78 : ℝ)]) (by norm_num) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; norm_num
  have hlin : L / 36 ≤ exp (0.355 * (L - 36) / 3) := by
    linarith [add_one_le_exp (0.355 * (L - 36) / 3)]
  have hpow := pow_le_pow_left₀ (show 0 ≤ L / 36 by positivity) hlin 3
  rw [← exp_nat_mul, show (↑(3 : ℕ) : ℝ) * (0.355 * (L - 36) / 3) = 0.355 * (L - 36) by push_cast; ring] at hpow
  have hL3 : L^3 ≤ 36^3 * exp (0.355 * (L - 36)) := by nlinarith
  apply (le_div_iff₀ (show 0 < 1.6641 * L ^ 2 by positivity)).mpr
  calc
    _ = (30 * 1.6641) * L^3 := by ring
    _ ≤ (30 * 1.6641) * (36^3 * exp (0.355 * (L - 36))) :=
      mul_le_mul_of_nonneg_left hL3 (by norm_num)
    _ ≤ (10 * 250000) * exp (0.355 * (L - 36)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le
    _ ≤ (10 * exp (0.355 * 36)) * exp (0.355 * (L - 36)) := by gcongr
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

/-- The possible exceptional zero at a conductor below exp of 1.29 times L
uses at most one part of the log power budget under the explicit gap hypothesis.
Bordignon arXiv 1809.05226v2 pages 2 and 3 Theorem 1.3. -/
theorem exceptionalZero_term {x L k β : ℝ} (hx : 0 < x) (hL : 36 ≤ L)
    (hxlow : exp L / 8 ≤ log x) (hxhigh : log (log x) ≤ L + 1)
    (hk : 1 < k) (hkL : k ≤ exp (1.29 * L)) (hβ : 1 / 2 < β)
    (hgap : 80 / (√k * log k^2) ≤ 1 - β) :
    x ^ β / β ≤ x / log x ^ 25 := by
  have hL0 : 0 < L := by linarith
  have hu0 : 0 < log x := (div_pos (exp_pos _) (by norm_num : (0 : ℝ) < 8)).trans_le hxlow
  have hk0 : 0 < k := by linarith
  have hlk : 0 < log k := log_pos hk
  have hd : √k * log k ^ 2 ≤ exp (0.645 * L) * (1.29 * L)^2 := by
    have h₁ := sqrt_le_sqrt hkL
    rw [sqrt_eq_rpow (exp (1.29 * L)), ← exp_mul,
      show 1.29 * L * (1 / 2) = 0.645 * L by ring] at h₁
    have h₂ := log_le_log hk0 hkL
    rw [log_exp] at h₂
    exact mul_le_mul h₁ (pow_le_pow_left₀ hlk.le h₂ 2) (by positivity) (exp_pos _).le
  have hdpos : 0 < √k * log k ^ 2 := by positivity
  have hgap' : 80 / (exp (0.645 * L) * (1.29 * L)^2) ≤ 1 - β :=
    (div_le_div_of_nonneg_left (by norm_num) hdpos hd).trans hgap
  have hnum : 30 * L ≤ (1 - β) * log x := by
    refine (exceptional_budget hL).trans ?_
    calc
      _ = (80 / (exp (0.645 * L) * (1.29 * L)^2)) * (exp L / 8) := by
        have he : exp (0.355 * L) * exp (0.645 * L) = exp L := by
          rw [← exp_add]; congr 1; ring
        rw [← he, show (1.29 * L) ^ 2 = 1.6641 * L ^ 2 by ring]
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul hgap' hxlow (by positivity) (by
        exact (show 0 ≤ 80 / (exp (0.645 * L) * (1.29 * L)^2) by positivity).trans hgap')
  have hB : log 2 + 25 * log (log x) ≤ (1 - β) * log x := by
    linarith [log_two_lt_d9]
  have hterm : x^β ≤ x * exp (-(log 2 + 25*log (log x))) := by
    rw [rpow_def_of_pos hx, ← exp_log hx, ← exp_add, log_exp]
    exact exp_le_exp.mpr (by linarith only [hB, log_exp (log x)])
  calc
    _ ≤ x ^ β / (1 / 2) := div_le_div_of_nonneg_left (rpow_nonneg hx.le _) (by norm_num) hβ.le
    _ ≤ x * exp (-(log 2 + 25*log (log x))) / (1 / 2) := by gcongr
    _ = _ := by
      rw [exp_neg, exp_add]
      have he : exp (25 * log (log x)) = log x ^ 25 := by
        simpa only [Nat.cast_ofNat, exp_log hu0] using exp_nat_mul (log (log x)) 25
      rw [exp_log (by norm_num : (0 : ℝ) < 2), he]
      field_simp

/-- The majorant for Bordignon 2021 Theorem 3.4 page 1426 fits a single log power
budget at the Chen scale when T is the thirtieth power of log x. -/
theorem bordignon_majorant_budget {x q : ℝ} (hx : 0 < x) (hu : (2 : ℝ)^32 ≤ log x)
    (hq : 3 ≤ q) (hqU : q ≤ (9 * log x)^10) :
    let u := log x
    let T := u^30
    2 * x * u^3 / T + 40 * x * log (q * (T + 2))^2 / T + 2 * T * u +
      √x * (√q * log q^2 + 100 * log (q * T)^2) ≤ x / u^25 := by
  let u := log x
  change 2 * x * u^3 / u^30 + 40 * x * log (q * (u^30 + 2))^2 / u^30 +
    2 * u^30 * u + √x * (√q * log q^2 + 100 * log (q * u^30)^2) ≤ x / u^25
  have hu1 : 2 ≤ u := (by norm_num : (2 : ℝ) ≤ 2^32).trans hu
  have hu0 : 0 < u := by linarith
  have hq0 : 0 < q := by linarith
  have h9 : log (9 : ℝ) ≤ u := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    rw [show (9 : ℝ) = 3^2 by norm_num, log_pow]
    have hlarge : 4 ≤ u := (by norm_num : (4 : ℝ) ≤ 2^32).trans hu
    norm_num
    linarith
  have hlogu : log u ≤ u := by linarith [log_le_sub_one_of_pos hu0]
  have hlogq : log q ≤ 20 * u := by
    have h := log_le_log hq0 hqU
    rw [log_pow, log_mul (by norm_num) hu0.ne'] at h
    norm_num at h
    linarith
  have hTpos : 0 < u^30 := pow_pos hu0 _
  have hT2 : (2 : ℝ) ≤ u^30 := (by norm_num : (2 : ℝ) ≤ 2^30).trans
    (pow_le_pow_left₀ (by norm_num) hu1 _)
  have hlogT : log (u^30) ≤ 30 * u := by
    rw [log_pow]
    norm_num
    linarith
  have hlogqT : log (q * u^30) ≤ 50 * u := by rw [log_mul hq0.ne' hTpos.ne']; linarith
  have hlogqT2 : log (q * (u^30 + 2)) ≤ 51 * u := by
    have h := log_le_log (show 0 < u^30 + 2 by positivity)
      (show u^30 + 2 ≤ 2 * u^30 by linarith)
    rw [log_mul (by norm_num) hTpos.ne'] at h
    rw [log_mul hq0.ne' (by positivity : (u^30 + 2) ≠ 0)]
    linarith [log_two_lt_d9]
  have hqs : √q ≤ (9 * u)^5 := by
    apply (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    rw [← pow_mul]
    exact hqU
  have hlogq0 : 0 ≤ log q := log_nonneg (by linarith)
  have hlogqT0 : 0 ≤ log (q * u^30) := log_nonneg (by nlinarith)
  have hlogqT20 : 0 ≤ log (q * (u^30 + 2)) := log_nonneg (by nlinarith)
  have hsx : √x = exp (u / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hx]
    change exp (u * (1 / 2)) = _
    congr 1
    ring
  have hex : exp u = x := exp_log hx
  have hA : 2 * x * u^3 / u^30 ≤ x / (4 * u^25) := by
    apply (div_le_div_iff₀ hTpos (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right
      (show (8 : ℝ) ≤ u^2 by nlinarith [show (4 : ℝ) ≤ u from (by norm_num : (4 : ℝ) ≤ 2^32).trans hu])
      (show 0 ≤ x*u^28 by positivity)
    linear_combination hh
  have hB : 40 * x * log (q * (u^30 + 2))^2 / u^30 ≤ x / (4 * u^25) := by
    apply (div_le_div_iff₀ hTpos (by positivity)).mpr
    have hh := pow_le_pow_left₀ hlogqT20 hlogqT2 2
    have hval : (160 * 51^2 : ℝ) ≤ u^3 := (by norm_num : (160 * 51^2 : ℝ) ≤ ((2 : ℝ)^32)^3).trans
      (pow_le_pow_left₀ (by positivity) hu 3)
    have hleft := mul_le_mul_of_nonneg_left hh (show 0 ≤ 160 * x * u^25 by positivity)
    have hright := mul_le_mul_of_nonneg_right hval (show 0 ≤ x*u^27 by positivity)
    linear_combination hleft + hright
  have hC : 2 * u^30 * u ≤ x / (4 * u^25) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← hex]
    calc
      _ = 8 * u^56 := by ring
      _ ≤ (10 : ℝ)^10 * u^56 := by gcongr; norm_num
      _ ≤ exp (u/2) := huge_exp_half hu
      _ ≤ exp u := exp_le_exp.mpr (by linarith)
  have hpoly : √q * log q^2 + 100 * log (q * u^30)^2 ≤ 24000000 * u^7 := by
    calc
      _ ≤ (9*u)^5 * (20*u)^2 + 100*(50*u)^2 := by
        exact add_le_add
          (mul_le_mul hqs (pow_le_pow_left₀ hlogq0 hlogq 2) (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogqT0 hlogqT 2) (by norm_num))
      _ ≤ _ := by
        have hU : u^2 ≤ u^7 := pow_le_pow_right₀ (by linarith) (by norm_num)
        nlinarith
  have hD : √x * (√q * log q^2 + 100 * log (q * u^30)^2) ≤ x / (4 * u^25) := by
    rw [hsx, ← hex, show exp u = exp (u / 2) * exp (u / 2) by rw [← exp_add]; congr 1; ring]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    calc
      _ ≤ (24000000 * u^7) * (4 * u^25) := mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = 96000000 * u^32 := by ring
      _ ≤ (10 : ℝ)^10 * u^56 :=
        mul_le_mul (by norm_num) (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity) (by norm_num)
      _ ≤ _ := huge_exp_half hu
  have hadd : x / (4*u^25) + x / (4*u^25) + x / (4*u^25) + x / (4*u^25) = x / u^25 := by field_simp; ring
  exact (add_le_add (add_le_add (add_le_add hA hB) hC) hD).trans_eq hadd

/-- The conductor shape bound implies a bound by four times the primorial of
the largest prime factor. Used for Yamada page 11 eq 46. -/
theorem conductor_le_primorial {k : ℕ} (hk : 1 < k)
    (hshape : k ∣ 8 * ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), p) :
    k ≤ 4 * primorial k.maxPrimeFac := by
  let p := k.maxPrimeFac
  let S := k.primeFactors.filter (fun t => 2 < t)
  let P := (range (p+1)).filter Nat.Prime
  have hp := Nat.prime_maxPrimeFac_of_one_lt hk
  have hp2 : 2 ∈ P := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hp.two_le), Nat.prime_two⟩
  have hsub : S ⊆ P.erase 2 := by
    intro r hr
    obtain ⟨hrk, hr2⟩ := mem_filter.mp hr
    have hprime := Nat.prime_of_mem_primeFactors hrk
    have hle := Nat.le_maxPrimeFac (by omega : k ≠ 0) hprime (Nat.dvd_of_mem_primeFactors hrk)
    exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hprime⟩⟩
  have hprod : ∏ r ∈ S, r ≤ ∏ r ∈ P.erase 2, r := by
    apply prod_le_prod_of_subset_of_one_le hsub
    intro r hr _
    exact (mem_filter.mp (mem_of_mem_erase hr)).2.one_lt.le
  have hfac : 2 * ∏ r ∈ P.erase 2, r = primorial p := mul_prod_erase P id hp2
  calc
    _ ≤ 8 * ∏ r ∈ S, r := Nat.le_of_dvd
      (Nat.mul_pos (by norm_num) (prod_pos fun r hr => (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).pos))
      hshape
    _ ≤ 8 * ∏ r ∈ P.erase 2, r := Nat.mul_le_mul_left _ hprod
    _ = _ := by rw [← hfac, ← mul_assoc]; norm_num

/-- The finite primorial bound for the admissibility threshold in Yamada page 11 eq 46. -/
theorem log_four_primorial_53_lt : log (4 * (primorial 53 : ℝ)) < 46.44 := by
  have hp : primorial 53 = 32589158477190044730 := by unfold primorial; decide
  have h46 : (2.718 : ℝ)^46 ≤ exp 46 := by
    rw [show exp (46 : ℝ) = exp 1 ^ 46 by
      simpa only [Nat.cast_ofNat, mul_one] using exp_nat_mul (1 : ℝ) 46]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 46
  apply (log_lt_iff_lt_exp (by positivity)).mpr
  calc
    _ < (2.718 : ℝ)^46 * 1.44 := by rw [hp]; norm_num
    _ ≤ exp 46 * exp 0.44 :=
      mul_le_mul h46 (by linarith [add_one_le_exp (0.44 : ℝ)]) (by norm_num) (exp_pos _).le
    _ = _ := by rw [← exp_add]; norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- Finite primorial certificate through 256 for the large conductor comparison.
Uses the certificate method for Schoenfeld 1976 page 356 display 5.1 star. -/
theorem theta_scan_256 :
    LeanLab.LiuWang2002.Task352.thetaScan 192 64 (primorial 64) (25 ^ 64) (68 ^ 64) = true := by
  decide +kernel

/-- A theta bound with enough margin for Yamada 2015 page 11 eq 46.
It combines the finite primorial certificate with the lab's elementary quadratic bound. -/
theorem theta_le_122 (n : ℕ) : Chebyshev.theta (n : ℝ) ≤ 1.22 * (n : ℝ) := by
  by_cases hn : n ≤ 256
  · by_cases hn64 : n ≤ 64
    · by_cases hn0 : n = 0
      · simp [hn0]
      · have h := LeanLab.LiuWang2002.Task352.theta_initial (n : ℝ)
          (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by exact_mod_cast hn64)
        linarith [Nat.cast_nonneg (α := ℝ) n]
    · have hc := LeanLab.LiuWang2002.Task352.thetaScan_sound 192 64 theta_scan_256 n
        (by omega) (by omega)
      have h := LeanLab.LiuWang2002.Task352.theta_of_primorial_certificate n (by omega) hc
      linarith [Nat.cast_nonneg (α := ℝ) n]
  · have h256 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 256 ≤ n)
    have hn0 : 0 < (n : ℝ) := by linarith
    have hlog0 : 0 ≤ log (n : ℝ) := log_nonneg (by linarith)
    have hlog256 : log (256 : ℝ) ≤ 5.55 := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num, log_pow]
      norm_num
      linarith [log_two_lt_d9]
    have hmin : exp (2 : ℝ) ≤ 256 := by
      rw [show exp (2 : ℝ) = exp 1 ^ 2 by rw [pow_two, ← exp_add]; norm_num]
      nlinarith [exp_one_lt_three, exp_pos (1 : ℝ)]
    have ha := log_div_self_antitoneOn (show (256 : ℝ) ∈ Set.Ici (exp 1) by
      exact exp_one_lt_three.le.trans (by norm_num)) (show (n : ℝ) ∈ Set.Ici (exp 1) by
      exact exp_one_lt_three.le.trans (by linarith)) h256
    have hb := log_div_sqrt_antitoneOn (show (256 : ℝ) ∈ Set.Ici (exp 2) from hmin)
      (show (n : ℝ) ∈ Set.Ici (exp 2) from hmin.trans h256) h256
    change log (n : ℝ) / n ≤ log (256 : ℝ) / 256 at ha
    change log (n : ℝ) / √(n : ℝ) ≤ log (256 : ℝ) / √(256 : ℝ) at hb
    have hroot : √(256 : ℝ) = 16 := by norm_num
    rw [hroot] at hb
    have hl := (div_le_iff₀ hn0).mp (ha.trans (div_le_div_of_nonneg_right hlog256 (by norm_num)))
    have hs := (div_le_iff₀ (sqrt_pos_of_pos hn0)).mp
      (hb.trans (div_le_div_of_nonneg_right hlog256 (by norm_num)))
    have hsq := pow_le_pow_left₀ hlog0 hs 2
    rw [mul_pow, sq_sqrt hn0.le] at hsq
    have hcoef : (5 : ℝ) / (4 * log 6) ≤ 0.7 := by
      have hlog6 : (1.79 : ℝ) ≤ log 6 := by
        rw [show (6 : ℝ) = 2*3 by norm_num, log_mul (by norm_num) (by norm_num)]
        linarith [log_two_gt_d9, log_three_gt_d9]
      exact (div_le_iff₀ (by linarith : 0 < 4 * log (6 : ℝ))).mpr (by linarith)
    calc
      _ ≤ 1.10556 * n + 5 / (4 * log 6) * log n ^ 2 + 5 / 4 * log n :=
        LeanLab.ChebyshevExplicit.theta_le_110556_quadratic_real (by linarith)
      _ ≤ 1.10556 * n + 0.7 * ((5.55 / 16 : ℝ) ^ 2 * n) + 5 / 4 * ((5.55 / 256 : ℝ) * n) := by
        have hcoef' := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (log (n : ℝ)))
        linarith
      _ ≤ _ := by nlinarith

/-- The largest prime factor meets the threshold in Yamada 2015 page 11 eq 46. -/
theorem large_conductor_prime {L : ℝ} {k : ℕ} (hL : 36 ≤ L) (hk : 1 < k)
    (hkbig : 1.29 * L ≤ log k) (hcond : k ≤ 4 * primorial k.maxPrimeFac) :
    max 59 (2 + L) ≤ (k.maxPrimeFac : ℝ) := by
  let p := k.maxPrimeFac
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hk
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hcond' : (k : ℝ) ≤ 4 * (primorial p : ℝ) := by exact_mod_cast hcond
  have hlog := log_le_log hk0 hcond'
  have h53 : 53 < p := by
    by_contra! hle
    have hprim : (primorial p : ℝ) ≤ primorial 53 := by exact_mod_cast primorial_mono hle
    have hp0 : (0 : ℝ) < primorial p := by exact_mod_cast primorial_pos p
    have hbound := log_le_log (by positivity : 0 < 4 * (primorial p : ℝ))
      (mul_le_mul_of_nonneg_left hprim (by norm_num : (0 : ℝ) ≤ 4))
    linarith [log_four_primorial_53_lt]
  have h59 : 59 ≤ p := by
    by_contra! hsmall
    interval_cases p <;> norm_num at hp
  have hθlog : log (4 * (primorial p : ℝ)) = log 4 + Chebyshev.theta (p : ℝ) := by
    have hp0 : (0 : ℝ) < primorial p := by exact_mod_cast primorial_pos p
    rw [log_mul (by norm_num) hp0.ne', Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  rw [hθlog] at hlog
  have hlog4 : log (4 : ℝ) < 1.4 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have h59R : (59 : ℝ) ≤ p := by exact_mod_cast h59
  refine max_le h59R ?_
  by_contra! hbad
  linarith [theta_le_122 p]

/-- Scales for Yamada page 22 Lemma 7.2 and page 23 eqs 101 and 102. -/
theorem chen_log_scales {N x : ℝ} (hN : exp (exp 36) < N)
    (hx : N ^ ((1 : ℝ)/8) ≤ x) (hxu : x ≤ 2 * N) :
    let L := log (log N)
    let u := log x
    36 ≤ L ∧ (2 : ℝ)^32 ≤ u ∧ exp L / 8 ≤ u ∧
      log u ≤ L + 1 ∧ log (2*N) ≤ 9*u ∧ log (log (2*N)) ≤ L + 1 := by
  have hN0 : 0 < N := (exp_pos _).trans hN
  have hx0 : 0 < x := (rpow_pos_of_pos hN0 _).trans_le hx
  have hlogN : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hN
  have hlN0 : 0 < log N := (exp_pos _).trans hlogN
  have hL : 36 ≤ log (log N) := by
    simpa using log_le_log (exp_pos _) hlogN.le
  have hu : log N / 8 ≤ log x := by
    have h := log_le_log (rpow_pos_of_pos hN0 ((1 : ℝ)/8)) hx
    rw [log_rpow hN0] at h
    linarith
  have hex36 : (2 : ℝ)^36 ≤ exp 36 := by
    rw [show exp (36 : ℝ) = exp 1 ^ 36 by
      simpa only [Nat.cast_ofNat, mul_one] using exp_nat_mul (1 : ℝ) 36]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
  have hbig : (2 : ℝ)^32 ≤ log x := by
    norm_num at hex36 ⊢
    linarith
  have hu0 : 0 < log x := (by positivity : 0 < (2 : ℝ)^32).trans_le hbig
  have htwo : log (2*N) = log 2 + log N := log_mul (by norm_num) hN0.ne'
  have hu2 : log 2 ≤ log x := by norm_num at hbig; linarith [log_two_lt_d9]
  have hlN2 : log 2 ≤ log N := by norm_num at hex36; linarith [log_two_lt_d9]
  have hll : log (log (2*N)) ≤ log (log N) + 1 := by
    have h0 : 0 < log (2*N) := by rw [htwo]; linarith [log_two_gt_d9]
    calc
      _ ≤ log (2 * log N) := log_le_log h0 (by rw [htwo]; linarith)
      _ = log 2 + log (log N) := log_mul (by norm_num) hlN0.ne'
      _ ≤ _ := by linarith [log_two_lt_d9]
  refine ⟨hL, hbig, by simpa [exp_log hlN0] using hu, ?_, ?_, hll⟩
  · exact (log_le_log hu0 (log_le_log hx0 hxu)).trans hll
  · rw [htwo]
    linarith

/-- The reciprocal of the denominator in the narrowed McCurley region.
Bordignon arXiv 1809.05226v2, page 1, Theorem 1.1. -/
noncomputable def mcCurleyWidth (q : ℕ) (t : ℝ) : ℝ :=
  1 / (10 * log (max (q : ℝ) (max ((q : ℝ) * |t|) 10)))


/-- Width comparison at a real zero for the product modulus. Derived from
McCurley as stated by Bordignon arXiv 1809.05226v2 page 1. -/
theorem real_width_le {q : ℕ} {Q : ℝ} (hQ : 10 ≤ Q) (hq : (q : ℝ) ≤ Q^2) :
    1 / (20 * log Q) ≤ mcCurleyWidth q 0 := by
  have hmax : max (q : ℝ) 10 ≤ Q^2 := max_le hq (by nlinarith)
  have hmin : 0 < log (max (q : ℝ) 10) :=
    log_pos ((by norm_num : (1 : ℝ) < 10).trans_le (le_max_right _ _))
  have hlog := log_le_log (by positivity : 0 < max (q : ℝ) 10) hmax
  rw [log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  unfold mcCurleyWidth
  rw [abs_zero, mul_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 10)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- LEAF: McCurley as restated by Bordignon arXiv 1809.05226v2 page 1
Theorem 1.1. Restrict the published region by using ten for the constant.
The unique zero is real, simple, and belongs to a nonprincipal real character. -/
theorem mcCurley_at_level : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ),
    ρ.re < 1 → 1 - mcCurleyWidth q ρ.im ≤ ρ.re → χ.LFunction ρ = 0 →
    ρ.im = 0 ∧ χ ≠ 1 ∧ (∀ a, (χ a).im = 0) ∧ analyticOrderAt χ.LFunction ρ = 1 ∧
      ∀ (ψ : DirichletCharacter ℂ q) (η : ℂ), η.re < 1 →
        1 - mcCurleyWidth q η.im ≤ η.re → ψ.LFunction η = 0 → ψ = χ ∧ η = ρ := by
  sorry

/-- CONDITIONAL on mcCurley_at_level.
Two primitive characters with a near-one real zero induce the same character at
the product modulus, and their conductors and zeros coincide. This is the
uniformization for Yamada 2015 page 4 Lemma 2.3. -/
theorem landauPage {Q : ℝ} (hQ : 10 ≤ Q) {a b : ℕ} [NeZero a] [NeZero b]
    (ha : (a : ℝ) ≤ Q) (hb : (b : ℝ) ≤ Q)
    (χ : DirichletCharacter ℂ a) (ψ : DirichletCharacter ℂ b)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hχ1 : χ ≠ 1) (hψ1 : ψ ≠ 1)
    {β γ : ℝ}
    (hβ : β < 1) (hγ : γ < 1)
    (hβQ : 1 - 1 / (20 * log Q) ≤ β) (hγQ : 1 - 1 / (20 * log Q) ≤ γ)
    (hzeroβ : χ.LFunction (β : ℂ) = 0) (hzeroγ : ψ.LFunction (γ : ℂ) = 0) :
    a = b ∧ β = γ ∧ changeLevel (Nat.dvd_mul_right a b) χ = changeLevel (Nat.dvd_mul_left b a) ψ := by
  let q := a * b
  have : NeZero q := ⟨Nat.mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  let da : a ∣ q := Nat.dvd_mul_right a b
  let db : b ∣ q := Nat.dvd_mul_left b a
  have hq : (q : ℝ) ≤ Q^2 := by
    dsimp [q]
    push_cast
    rw [pow_two]
    exact mul_le_mul ha hb (by positivity) (by linarith)
  have hw : 1 / (20 * log Q) ≤ mcCurleyWidth q 0 := real_width_le hQ hq
  have hzβ : (changeLevel da χ).LFunction (β : ℂ) = 0 := by
    rw [LFunction_changeLevel da χ (.inl hχ1), hzeroβ, zero_mul]
  have hzγ : (changeLevel db ψ).LFunction (γ : ℂ) = 0 := by
    rw [LFunction_changeLevel db ψ (.inl hψ1), hzeroγ, zero_mul]
  have hrβ : 1 - mcCurleyWidth q (β : ℂ).im ≤ (β : ℂ).re := by simp; linarith
  have hrγ : 1 - mcCurleyWidth q (γ : ℂ).im ≤ (γ : ℂ).re := by simp; linarith
  obtain ⟨heq, heqz⟩ := (mcCurley_at_level q (changeLevel da χ) β (by simpa) hrβ hzβ).2.2.2.2
    (changeLevel db ψ) γ (by simpa) hrγ hzγ
  have hcond := congrArg conductor heq
  have ha' : χ.conductor = a := hχ
  have hb' : ψ.conductor = b := hψ
  rw [conductor_changeLevel, conductor_changeLevel, ha', hb'] at hcond
  exact ⟨hcond.symm, (Complex.ofReal_inj.mp heqz).symm, heq.symm⟩

/-- CONDITIONAL on mcCurley_at_level.
Outside the reduced zero free width, a zero must be real and in the Page range.
This is the width used for the ordinary zero contribution to Yamada page 23 eq 101. -/
theorem narrow_or_exceptional {Q : ℝ} (hQ : 10 ≤ Q) {q : ℕ} [NeZero q]
    (hq : (q : ℝ) ≤ Q) (χ : DirichletCharacter ℂ q) {ρ : ℂ}
    (hlt : ρ.re < 1) (hz : χ.LFunction ρ = 0) :
    1 / (20 * log (Q * max |ρ.im| 10)) ≤ 1 - ρ.re ∨
      (ρ.im = 0 ∧ 1 - 1 / (20 * log Q) ≤ ρ.re) := by
  have hQ0 : 0 < Q := by linarith
  have hQl : 0 < log Q := log_pos (by linarith)
  have hmax : 10 ≤ max |ρ.im| (10 : ℝ) := le_max_right _ _
  have hQprod : Q ≤ Q * max |ρ.im| 10 :=
    le_mul_of_one_le_right hQ0.le (by linarith)
  have hQlogprod := log_le_log hQ0 hQprod
  have hpos : 0 < log (max (q : ℝ) (max ((q : ℝ) * |ρ.im|) 10)) := log_pos
    ((by norm_num : (1 : ℝ) < 10).trans_le ((le_max_right _ _).trans (le_max_right _ _)))
  have hprod : max (q : ℝ) (max ((q : ℝ) * |ρ.im|) 10) ≤ Q * max |ρ.im| 10 := by
    refine max_le (hq.trans hQprod) (max_le ?_ (hQ.trans hQprod))
    exact mul_le_mul hq (le_max_left _ _) (abs_nonneg _) hQ0.le
  have hw : 1 / (20 * log (Q * max |ρ.im| 10)) ≤ mcCurleyWidth q ρ.im := by
    have hh := log_le_log (by positivity : 0 < max (q : ℝ) (max ((q : ℝ) * |ρ.im|) 10)) hprod
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  by_cases hgood : 1 / (20 * log (Q * max |ρ.im| 10)) ≤ 1 - ρ.re
  · exact Or.inl hgood
  · have hwide : 1 - mcCurleyWidth q ρ.im ≤ ρ.re := by linarith
    have hreal := (mcCurley_at_level q χ ρ hlt hwide hz).1
    have hstrong : 1 / (20 * log (Q * max |ρ.im| 10)) ≤ 1 / (20 * log Q) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact Or.inr ⟨hreal, by linarith⟩

/-- LEAF: Bordignon arXiv 1809.05226v2 pages 2 and 3 Theorem 1.3 and
Platt 2016 Theorem 10.1. Apply the bound of at least 80 to a real primitive
character with a zero in the narrowed McCurley region. -/
theorem bordignon_exceptional_gap {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    (hreal : ∀ a, (χ a).im = 0) {β : ℝ} (hβ : β < 1)
    (hregion : 1 - mcCurleyWidth q 0 ≤ β) (hz : χ.LFunction (β : ℂ) = 0) :
    80 / (√(q : ℝ) * log q ^ 2) ≤ 1 - β := by
  sorry

/-- Trudgian's main term and explicit error fit under T times log of qT.
Trudgian 2015 page 1439 Theorem 1 eq 1.1. -/
theorem trudgian_main_error_le {q T : ℝ} (hq : 3 ≤ q) (hT : 10 ≤ T) :
    (T/π) * log (q*T/(2*π*exp 1)) + 0.315 * log (q*T) + 6.455 ≤
      T*log (q*T) := by
  have hqT : (30 : ℝ) ≤ q*T := by nlinarith [mul_nonneg (show 0 ≤ q-3 by linarith) (show 0 ≤ T-10 by linarith)]
  have hqT0 : 0 < q*T := by linarith
  have hlog : (3 : ℝ) ≤ log (q*T) := by
    apply (le_log_iff_exp_le hqT0).mpr
    have h : exp (3 : ℝ) ≤ 3^3 := by
      rw [show exp (3 : ℝ) = exp 1 ^ 3 by
        simpa only [Nat.cast_ofNat, mul_one] using exp_nat_mul (1 : ℝ) 3]
      exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
    linarith
  have hd : 1 ≤ 2*π*exp 1 := by
    have hl := mul_le_mul (show (2:ℝ)*3 ≤ 2*π by linarith [pi_gt_three])
      (show (2:ℝ) ≤ exp 1 from exp_one_gt_two.le) (by norm_num) (by positivity)
    linarith
  have hlog' : log (q*T/(2*π*exp 1)) ≤ log (q*T) :=
    log_le_log (by positivity) (div_le_self hqT0.le hd)
  have hTπ : T/π ≤ T/3 := div_le_div_of_nonneg_left (by linarith) (by norm_num) pi_gt_three.le
  have hlead : (T/π) * log (q*T/(2*π*exp 1)) ≤ (T/3) * log (q*T) := by
    have ha := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ T/π by positivity)
    exact ha.trans (mul_le_mul_of_nonneg_right hTπ (by linarith))
  have hs := mul_nonneg (show 0 ≤ T-10 by linarith) (show 0 ≤ log (q*T)-3 by linarith)
  nlinarith

/-- CONDITIONAL on Bennett et al. 2021 page 1475 section 6.1.
For large T the lab's cited large-height count implies the upper side
of Trudgian 2015 page 1439 Theorem 1 for any selected multiset. -/
theorem bennett_large_zeros_upper {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T : ℝ} (hT : exp 30 ≤ T) (s : Multiset ℂ)
    (hs : ∀ ρ ∈ s, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T)
    (hm : ∀ ρ, s.count ρ ≤ (analyticOrderAt χ.LFunction ρ).toNat) :
    (s.card : ℝ) ≤ (T/π) * log (q*T/(2*π*exp 1)) + 0.315 * log (q*T) + 6.455 := by
  open LeanLab.HelfgottMajor.ZeroCount1623 in
  have hcard : (s.card : ℝ) ≤
      ∑ ρ ∈ (stripZeros_finite χ T).toFinset, (mult χ ρ : ℝ) := by
    rw [← Multiset.toFinset_sum_count_eq s, Nat.cast_sum]
    calc
      _ ≤ ∑ ρ ∈ (stripZeros_finite χ T).toFinset, (s.count ρ : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro ρ hρ
          exact (stripZeros_finite χ T).mem_toFinset.mpr (hs ρ (Multiset.mem_toFinset.mp hρ))
        · intro ρ _ _
          positivity
      _ ≤ _ := sum_le_sum fun ρ _ => by exact_mod_cast hm ρ
  have hTEN : (10 : ℝ) ≤ exp 30 := by linarith [add_one_le_exp (30 : ℝ)]
  have hT10 := hTEN.trans hT
  have hT0 : 0 < T := by linarith
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  let ell := log ((q : ℝ)*(T+2)/(2*π))
  let L := log ((q : ℝ)*T)
  have hell : 27.02 ≤ ell := by
    apply (le_log_iff_exp_le (by positivity : 0 < (q : ℝ)*(T+2)/(2*π))).mpr
    apply (le_div_iff₀ (by positivity)).mpr
    have h28 : exp (27.02 : ℝ) ≤ exp 28 := exp_le_exp.mpr (by norm_num)
    have he2 : (3 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
    calc
      _ ≤ exp 28 * 8 := mul_le_mul h28 (by linarith [pi_lt_four]) (by positivity) (exp_pos _).le
      _ ≤ 3*(exp 28 * exp 2) := by
        have h := mul_le_mul_of_nonneg_left he2 (exp_pos (28 : ℝ)).le
        linarith [exp_pos (28 : ℝ)]
      _ ≤ _ := by
        rw [← exp_add]
        norm_num
        exact mul_le_mul hqR (by linarith) (exp_pos _).le hq0.le
  have hle : ell ≤ L := by
    apply log_le_log (by positivity)
    apply (div_le_iff₀ (by positivity)).mpr
    have hp : T+2 ≤ T*(2*π) := by nlinarith [pi_gt_three, mul_nonneg hT0.le (show 0 ≤ π-3 by linarith [pi_gt_three])]
    have h := mul_le_mul_of_nonneg_left hp hq0.le
    convert h using 1 <;> ring
  have hlog25 : log (25 : ℝ) ≤ 3.3 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    rw [show (3.3 : ℝ) = 3 + 0.3 by norm_num, exp_add]
    have h3 : (2.7 : ℝ)^3 ≤ exp 3 := by
      rw [show exp (3 : ℝ) = exp 1^3 by simpa using exp_nat_mul (1 : ℝ) 3]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    have h := mul_le_mul h3 (add_one_le_exp (0.3 : ℝ)) (by norm_num) (by positivity)
    norm_num at h
    linarith
  have htangent : log (1+ell) ≤ (1+ell)/25 - 1 + 3.3 := by
    have h := log_le_sub_one_of_pos (show 0 < (1+ell)/25 by positivity)
    rw [log_div (by linarith : 1+ell ≠ 0) (by norm_num)] at h
    linarith
  have hnχ : |(χ (-1)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  have hsχ : -(χ (-1)).re ≤ 1 := (neg_le_abs _).trans hnχ
  have hbm := LeanLab.HelfgottMajor.ZeroCount1623.bennett_large_ell_zero_count χ hχ
    (by omega : 1 < q) (by linarith : (5 / 7 : ℝ) ≤ T) hell
  linarith [(abs_le.mp hbm).2]

/-- CONDITIONAL on the Bennett large-height count.
The count of selected zeros is at most T times log of qT. -/
theorem bennett_large_zeros_le {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : exp 30 ≤ T) (s : Multiset ℂ)
    (hs : ∀ ρ ∈ s, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T)
    (hm : ∀ ρ, s.count ρ ≤ (analyticOrderAt χ.LFunction ρ).toNat) :
    (s.card : ℝ) ≤ T * log (q * T) := by
  have hT10 : 10 ≤ T := by linarith [add_one_le_exp (30 : ℝ)]
  exact (bennett_large_zeros_upper hq χ hχ hT s hs hm).trans
    (trudgian_main_error_le (by exact_mod_cast hq) hT10)

/-- CONDITIONAL on mcCurley_at_level.
Choose one admissible exceptional prime before choosing the endpoints.
Any Page-range zero of a remaining conductor has conductor at most the
cutoff of exponent 1.29. Yamada 2015 page 11 eq 46 and page 23 eq 101. -/
theorem choose_omitted_prime {N : ℝ} (hN : exp (exp 36) < N) :
    ∃ p : ℕ, (p = 0 ∨ p.Prime ∧ max 59 (2 + log (log N)) ≤ (p : ℝ)) ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ q → χ.IsPrimitive → χ ≠ 1 →
        (q : ℝ) ≤ log (2 * N)^10 → ¬p ∣ q →
        ∀ β : ℝ, β < 1 → 1 - 1 / (20 * log (log (2 * N)^10)) ≤ β →
          χ.LFunction (β : ℂ) = 0 → (q : ℝ) ≤ exp (1.29 * log (log N)) := by
  let Q := log (2 * N)^10
  let L := log (log N)
  let K := exp (1.29 * L)
  have hN0 : 0 < N := (exp_pos _).trans hN
  have hlogN : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hN
  have hL : 36 ≤ L := by simpa [L] using log_le_log (exp_pos _) hlogN.le
  have hQ : 10 ≤ Q := by
    have hl : 10 ≤ log (2*N) := by
      rw [log_mul (by norm_num) hN0.ne']
      linarith [log_two_gt_d9, add_one_le_exp (36 : ℝ)]
    exact (by norm_num : (10 : ℝ) ≤ 10^10).trans (pow_le_pow_left₀ (by norm_num) hl 10)
  classical
  by_cases hbig : ∃ (r : ℕ) (_ : NeZero r) (ψ : DirichletCharacter ℂ r) (γ : ℝ),
      3 ≤ r ∧ ψ.IsPrimitive ∧ ψ ≠ 1 ∧ (r : ℝ) ≤ Q ∧ K < (r : ℝ) ∧ γ < 1 ∧
        1 - 1 / (20 * log Q) ≤ γ ∧ ψ.LFunction (γ : ℂ) = 0
  · obtain ⟨r, hr0, ψ, γ, hr, hψ, hψ1, hrQ, hrK, hγ, hγQ, hγ0⟩ := hbig
    have hri : NeZero r := hr0
    let p := r.maxPrimeFac
    have hprime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt (by omega)
    have hw := real_width_le hQ (hrQ.trans (by nlinarith))
    have hγW : 1 - mcCurleyWidth r (γ : ℂ).im ≤ (γ : ℂ).re := by simp; linarith
    have hreal := (mcCurley_at_level r ψ γ (by simpa) hγW hγ0).2.2.1
    have hshape : r ∣ 8 * ∏ t ∈ r.primeFactors.filter (fun t => 2 < t), t := by
      simpa only [LeanLab.LPZ2007.oddRad131] using
        LeanLab.LPZ2007.real_primitive_dvd_eight_odd_rad481 (by omega : 1 ≤ r) ψ hψ hreal
    have hKr : 1.29 * L ≤ log r := by
      simpa only [K, log_exp] using log_le_log (exp_pos (1.29 * L)) hrK.le
    have hadm : max 59 (2 + L) ≤ (p : ℝ) :=
      large_conductor_prime hL (by omega) hKr (conductor_le_primorial (by omega) hshape)
    refine ⟨p, Or.inr ⟨hprime, hadm⟩, ?_⟩
    intro q _ χ hq hχ hχ1 hqQ hqd β hβ hβQ hβ0
    exfalso
    have h := landauPage hQ hqQ hrQ χ ψ hχ hψ hχ1 hψ1 hβ hγ hβQ hγQ hβ0 hγ0
    exact hqd (h.1.symm ▸ (Nat.maxPrimeFac_dvd : p ∣ r))
  · refine ⟨0, Or.inl rfl, ?_⟩
    intro q hq0 χ hq hχ hχ1 hqQ _ β hβ hβQ hβ0
    by_contra! hqK
    exact hbig ⟨q, hq0, χ, β, hq, hχ, hχ1, hqQ, hqK, hβ, hβQ, hβ0⟩

/-- Moduli one and two have no nonprincipal characters.
This handles the smallest conductors in Yamada page 23 eq 101. -/
theorem three_le_of_nonprincipal {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : 3 ≤ q := by
  by_contra! hq
  have hq0 := NeZero.ne q
  obtain hq1 | hq2 : q = 1 ∨ q = 2 := by omega
  · exact hχ (DirichletCharacter.level_one' χ hq1)
  · subst q
    apply hχ
    apply MulChar.ext
    intro a
    have ha : (a : ZMod 2) = 1 :=
      (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ a.ne_zero
    rw [ha, map_one, map_one]

/-- Discrete transfer from a pointwise log weighted estimate to the
half-open prime sum. Yamada 2015 page 23 eq 101. -/
theorem prime_sum_from_theta {q : ℕ} (χ : DirichletCharacter ℂ q) {Y Z : ℝ}
    (hY : (2 : ℝ)^32 ≤ log Y) (hY0 : 0 < Y) (hZ : 2 ≤ Z)
    (hlogs : log Y ≤ 9 * log Z)
    (hθ : ∀ t ∈ Set.Icc Z Y,
      ‖∑ p ∈ (Icc 1 ⌊t⌋₊).filter Nat.Prime, (log p : ℂ) * χ (p : ZMod q)‖ ≤
        4 * t / log t ^ 25) :
    ‖∑ p ∈ (range ⌈Y⌉₊).filter (fun p : ℕ => p.Prime ∧ Z ≤ (p : ℝ)), χ (p : ZMod q)‖ ≤
      exp (-147) * Y / log Y ^ 16 := by
  let a := ⌈Z⌉₊
  let b := ⌈Y⌉₊
  have heq : (range ⌈Y⌉₊).filter (fun p : ℕ => p.Prime ∧ Z ≤ (p : ℝ)) =
      (Ico a b).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_Ico, a, b, Nat.ceil_le]
    tauto
  rw [heq]
  have hu : 0 < log Y := (by positivity : (0 : ℝ) < 2^32).trans_le hY
  by_cases hab : a < b
  · have hZa : Z ≤ (a : ℝ) := Nat.le_ceil _
    have hZ0 : 0 < Z := by linarith
    have ha : 2 ≤ a := by exact_mod_cast hZ.trans hZa
    have hlog : log Y / 9 ≤ log a := by linarith [log_le_log hZ0 hZa]
    let B := 4 * Y / (log Y / 9)^25
    have hB : ∀ t ∈ Ico a b,
        ‖∑ p ∈ (Icc 1 t).filter Nat.Prime, (log p : ℂ) * χ (p : ZMod q)‖ ≤ B := by
      intro t ht
      have hZt : Z ≤ (t : ℝ) := hZa.trans (by exact_mod_cast (mem_Ico.mp ht).1)
      have htY : (t : ℝ) ≤ Y := (Nat.lt_ceil.mp (mem_Ico.mp ht).2).le
      have htlog : log Y / 9 ≤ log t := by linarith [log_le_log hZ0 hZt]
      have h := hθ (t : ℝ) ⟨hZt, htY⟩
      rw [Nat.floor_natCast] at h
      exact h.trans (div_le_div₀ (by positivity) (by linarith)
        (by positivity) (pow_le_pow_left₀ (by positivity) htlog 25))
    calc
      _ ≤ 1 + 2 * B / log a := prime_interval_of_theta χ ha hab hB
      _ ≤ 1 + 2 * B / (log Y / 9) :=
        add_le_add_right (div_le_div_of_nonneg_left (by dsimp [B]; positivity) (by positivity) hlog) 1
      _ = 1 + (8 * (9 : ℝ)^26) * Y / log Y^26 := by dsimp [B]; field_simp; ring
      _ ≤ _ := by simpa only [exp_log hY0] using prime_sum_budget hY
  · rw [Ico_eq_empty_of_le (by omega : b ≤ a)]
    simp
    positivity

/-- The numerical Chen scale absorbs the prime power correction.
This is the final part of passing from ψ to θ for Yamada page 23 eq 101. -/
theorem prime_power_budget {x : ℝ} (hx0 : 0 < x) (hu : (2 : ℝ)^32 ≤ log x) :
    2 * √x * log x ≤ x / log x ^ 25 := by
  let u := log x
  have hu1 : 1 ≤ u := (by norm_num : (1 : ℝ) ≤ 2^32).trans hu
  have hu0 : 0 < u := by linarith
  have hs : √x = exp (u/2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hx0]
    change exp (u * (1/2)) = _
    congr 1
    ring
  rw [hs]
  apply (le_div_iff₀ (by positivity)).mpr
  change 2 * exp (u/2) * u * u^25 ≤ x
  calc
    _ = exp (u/2) * (2 * u^26) := by ring
    _ ≤ exp (u/2) * ((10 : ℝ)^10 * u^56) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hu1 (by norm_num))
        (by positivity) (by norm_num)
    _ ≤ exp (u/2) * exp (u/2) := mul_le_mul_of_nonneg_left (huge_exp_half hu) (exp_pos _).le
    _ = x := by rw [← exp_add, show u/2 + u/2 = u by ring, exp_log hx0]

/-- The R5 contribution to Bordignon 2021 Theorem 3.4 page 1426.
At the cut's scale it is bounded by half the product of T and log x. -/
theorem bordignon_R5_le {x T C : ℝ} (hx : 0 < x) (hu : 100 ≤ log x) (hT : 10 ≤ T) (hC : 0 ≤ C) :
    (log x - C + 0.1877 / log x) * (T + 1) *
      exp (log (x + 1 / 2) / log x) / (2 * π) ≤ T * log x / 2 := by
  let u := log x
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hx1 : 1 ≤ x := by rw [← exp_zero, ← exp_log hx]; exact exp_le_exp.mpr hu0.le
  have hb : log (x + 1/2) ≤ u + 1 := by
    have h := log_le_log (show 0 < x + 1/2 by positivity) (show x + 1/2 ≤ 2*x by linarith)
    rw [log_mul (by norm_num) hx.ne'] at h
    dsimp [u]
    linarith [log_two_lt_d9]
  have harg : log (x + 1/2) / u ≤ 1.01 := (div_le_iff₀ hu0).mpr (by dsimp [u] at *; linarith)
  have he : exp (log (x + 1/2) / u) ≤ 2.75 := by
    have e := exp_bound_div_one_sub_of_interval (x := (0.01 : ℝ)) (by norm_num) (by norm_num)
    calc
      _ ≤ exp 1.01 := exp_le_exp.mpr harg
      _ = exp 1 * exp 0.01 := by rw [← exp_add]; norm_num
      _ ≤ 2.72 * (1 / (1 - 0.01)) :=
        mul_le_mul (by linarith [exp_one_lt_d9]) e (exp_pos _).le (by norm_num)
      _ ≤ _ := by norm_num
  have hcoeff : u - C + 0.1877/u ≤ 1.001*u := by
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hu
    have h := mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 0.1877)
    rw [mul_one_div] at h
    dsimp [u] at *
    linarith
  have hT1 : T + 1 ≤ 1.1*T := by linarith
  have h1 : (u - C + 0.1877/u) * (T+1) ≤ (1.001*u)*(1.1*T) :=
    mul_le_mul hcoeff hT1 (by linarith) (by positivity)
  change (u - C + 0.1877/u) * (T+1) * exp (log (x+1/2)/u) / (2*π) ≤ T*u/2
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ((1.001*u)*(1.1*T))*2.75 := mul_le_mul h1 he (exp_pos _).le (by positivity)
    _ = 3.028025 * (T*u) := by ring
    _ ≤ π * (T*u) := mul_le_mul_of_nonneg_right (by linarith [pi_gt_d2]) (by positivity)
    _ = _ := by ring

/-- The bound on r4 used for Bordignon 2021 Theorem 3.4 page 1426.
Both r1 terms use the constants of Lemma 2.1. -/
theorem bordignon_r4_le {q T : ℝ} (hq : 3 ≤ q) (hT : 10 ≤ T) :
    (T+1)/π * log (q*(T+1)/(2*π*exp 1)) -
      (T-1)/π * log (q*(T-1)/(2*π*exp 1)) +
      min (0.247 * log (q*(T+1)) + 6.894) (0.298 * log (q*(T+1)) + 4.358) +
      min (0.247 * log (q*(T-1)) + 6.894) (0.298 * log (q*(T-1)) + 4.358) ≤
    1.131 * log (q*(T+1)) + 13.788 := by
  have hp : 0 < T-1 := by linarith
  have hq0 : 0 < q := by linarith
  have htp : 0 < T+1 := by linarith
  have hqT : 0 < q*(T+1) := by positivity
  have hqT' : 0 < q*(T-1) := by positivity
  have hlogdiff : log (q*(T+1)/(2*π*exp 1)) - log (q*(T-1)/(2*π*exp 1)) =
      log ((T+1)/(T-1)) := by
    rw [← log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have hratio : log ((T+1)/(T-1)) ≤ 2/(T-1) := by
    have h := log_le_sub_one_of_pos (div_pos htp hp)
    rw [show (T+1)/(T-1) - 1 = 2/(T-1) by field_simp; ring] at h
    exact h
  have hlead :
      (T+1)/π * log (q*(T+1)/(2*π*exp 1)) -
        (T-1)/π * log (q*(T-1)/(2*π*exp 1)) ≤
      (2/π) * log (q*(T+1)) := by
    calc
      _ = (2/π) * log (q*(T+1)/(2*π*exp 1)) + ((T-1)/π) * log ((T+1)/(T-1)) := by
        rw [← hlogdiff]
        ring
      _ ≤ (2/π) * log (q*(T+1)/(2*π*exp 1)) + ((T-1)/π) * (2/(T-1)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hratio (by positivity)) _
      _ = (2/π) * log (q*(T+1)/(2*π)) := by
        rw [show (T-1)/π * (2/(T-1)) = 2/π by field_simp]
        rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
          log_mul (by positivity) (exp_pos _).ne', log_exp]
        ring
      _ ≤ _ := by
        have hd : 1 ≤ 2*π := by linarith [pi_gt_three]
        exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (div_le_self hqT.le hd)) (by positivity)
  have hbeta : 2/π ≤ (0.637 : ℝ) := by
    apply (div_le_iff₀ pi_pos).mpr
    linarith [pi_gt_d2]
  have hlog0 : 0 ≤ log (q*(T+1)) := log_nonneg (by nlinarith)
  have hlead' := hlead.trans (mul_le_mul_of_nonneg_right hbeta hlog0)
  have hmin1 := min_le_left (0.247 * log (q*(T+1)) + 6.894) (0.298 * log (q*(T+1)) + 4.358)
  have hmin2 := min_le_left (0.247 * log (q*(T-1)) + 6.894) (0.298 * log (q*(T-1)) + 4.358)
  have hlog := log_le_log hqT' (mul_le_mul_of_nonneg_left (by linarith : T-1 ≤ T+1) hq0.le)
  linarith

/-- The bound on r5 in Bordignon 2021 page 1426. -/
theorem bordignon_r5_le {q T y : ℝ} (hq : 3 ≤ q) (hT : 10 ≤ T)
    (hylo : T - 1 ≤ y) (hyhi : y ≤ T + 1) :
    2.5 * (1.75 * log (q*y) + 1/(2.5+y^2) + 1/(y*√(2.25+y^2)) + π/(4*y) + 3.31) + 0.62 ≤
      4.375 * log (q*(T+2)) + 9.4 := by
  have hy : 9 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hs : (9 : ℝ) ≤ √(2.25+y^2) := by
    apply (le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith [sq_nonneg (y-9)]
  have hlog := log_le_log (show 0 < q*y by positivity)
    (mul_le_mul_of_nonneg_left (show y ≤ T+2 by linarith) (by linarith : 0 ≤ q))
  have h1 : (1 : ℝ)/(2.5+y^2) ≤ 1/80 := by
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg (y-9)])
  have h2 : (1 : ℝ)/(y*√(2.25+y^2)) ≤ 1/81 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h9 := mul_le_mul hy hs (by norm_num : (0 : ℝ) ≤ 9) hy0.le
    linarith
  have h3 : π/(4*y) ≤ 1/9 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith [pi_lt_four]
  linarith

/-- The bound on r6 in Bordignon 2021 page 1426. -/
theorem bordignon_r6_le {q T y : ℝ} (hq : 3 ≤ q) (hT : 10 ≤ T) (hy : |y| ≤ T + 1) :
    1.75 * log (2+|y|) + 1/(2.5+y^2) + 2.43 + 1/√((4+y^2)*(0.25+y^2)) + 0.62 ≤
      1.75 * log (q*(T+2)) + 4.45 := by
  have harg : 2+|y| ≤ q*(T+2) := by
    nlinarith [mul_nonneg (show 0 ≤ q-3 by linarith) (show 0 ≤ T+2 by linarith)]
  have hlog := log_le_log (by positivity : 0 < 2+|y|) harg
  have h1 : (1 : ℝ)/(2.5+y^2) ≤ 0.4 := by
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg y])
  have h2 : (1 : ℝ)/√((4+y^2)*(0.25+y^2)) ≤ 1 := by
    conv_rhs => rw [← (one_div_one : (1 : ℝ) / 1 = 1)]
    apply one_div_le_one_div_of_le (by norm_num)
    apply (le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith [sq_nonneg y, sq_nonneg (y^2)]
  linarith

/-- The R7 term and the r4 fringe in Bordignon 2021 page 1426.
The real inputs bound the two r4 values and the maximum of r5 over the indicated interval. -/
theorem bordignon_R7_fringe_le {q x T a b c : ℝ} (hq : 3 ≤ q) (hx : 1000 ≤ x)
    (hu : 100 ≤ log x) (hT : 10 ≤ T) (ha0 : 0 ≤ a)
    (ha : a ≤ 1.131 * log (q*(T+2)) + 13.788)
    (hb : b ≤ 1.131 * log (q*(T+2)) + 13.788)
    (hc : c ≤ 4.375 * log (q*(T+2)) + 9.4) :
    (3/2+1/log x)*(exp 1*x+2.5^(1+1/log x))/(2*π*(T-1))*(a*(a+1)+c) +
      x/(T-1)*b ≤ 34*x*log (q*(T+2))^2/T := by
  let ℓ := log (q*(T+2))
  have hx0 : 0 ≤ x := by linarith
  have hu0 : 0 < log x := by linarith
  have hT0 : 0 < T := by linarith
  have hTm : 0 < T-1 := by linarith
  have hq0 : 0 < q := by linarith
  have hℓ : 3 ≤ ℓ := by
    apply (le_log_iff_exp_le (by positivity : 0 < q*(T+2))).mpr
    have he : exp (3 : ℝ) ≤ (3 : ℝ)^3 := by
      rw [show exp (3 : ℝ) = exp 1^3 by simpa using exp_nat_mul (1 : ℝ) 3]
      exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
    have h := mul_le_mul hq (show (12 : ℝ) ≤ T+2 by linarith) (by norm_num) hq0.le
    nlinarith
  have h1u : 1/log x ≤ 0.01 := (div_le_iff₀ hu0).mpr (by linarith)
  have hE : exp 1*x + 2.5^(1+1/log x) ≤ 2.73*x := by
    have hpow : (2.5 : ℝ)^(1+1/log x) ≤ 6.25 := by
      have h := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2.5)
        (by linarith : 1+1/log x ≤ 2)
      exact h.trans_eq (by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]; norm_num)
    have he := mul_le_mul_of_nonneg_right (show exp 1 ≤ (2.72 : ℝ) by linarith [exp_one_lt_d9]) hx0
    linarith
  let w := (3/2+1/log x)*(exp 1*x+2.5^(1+1/log x))/(2*π*(T-1))
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hw : w ≤ 0.8*x/T := by
    dsimp [w]
    have hm := mul_le_mul (show 3/2+1/log x ≤ (1.51 : ℝ) by linarith) hE
      (by positivity) (by positivity)
    apply (div_le_div_iff₀ (by positivity) hT0).mpr
    calc
      _ ≤ (1.51*(2.73*x))*T := mul_le_mul_of_nonneg_right hm hT0.le
      _ = 4.1223*(x*T) := by ring
      _ ≤ 4.32*(x*T) := by gcongr <;> norm_num
      _ = (0.8*x)*(6*(0.9*T)) := by ring
      _ ≤ _ := by
        have hπ := mul_le_mul (show (6 : ℝ) ≤ 2*π by linarith [pi_gt_three])
          (show 0.9*T ≤ T-1 by linarith) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hπ (by positivity)
  have ha' : a ≤ 5.727*ℓ := by linarith
  have ha1 : a+1 ≤ 6.061*ℓ := by linarith
  have hp : a*(a+1) ≤ (5.727*ℓ)*(6.061*ℓ) := by
    exact mul_le_mul ha' ha1 (by linarith) (by positivity)
  have hc' : c ≤ 2.504*ℓ^2 := by
    nlinarith [mul_nonneg (show 0 ≤ ℓ-3 by linarith) (show 0 ≤ ℓ by linarith)]
  have hsum : a*(a+1)+c ≤ 38*ℓ^2 := by nlinarith
  have hW : w*(a*(a+1)+c) ≤ 30.4*x*ℓ^2/T := calc
    _ ≤ w*(38*ℓ^2) := mul_le_mul_of_nonneg_left hsum hw0
    _ ≤ (0.8*x/T)*(38*ℓ^2) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by ring
  have hb' : b ≤ 1.909*ℓ^2 := by
    nlinarith [mul_nonneg (show 0 ≤ ℓ-3 by linarith) (show 0 ≤ ℓ by linarith)]
  have hF : x/(T-1)*b ≤ 3*x*ℓ^2/T := by
    calc
      _ ≤ x/(T-1)*(1.909*ℓ^2) := mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = (1.909*x*ℓ^2)/(T-1) := by ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ hTm hT0).mpr
        have h := mul_le_mul_of_nonneg_right (show 1.909*T ≤ 3*(T-1) by linarith)
          (show 0 ≤ x*ℓ^2 by positivity)
        convert h using 1 <;> ring
  change w*(a*(a+1)+c) + x/(T-1)*b ≤ 34*x*ℓ^2/T
  calc
    _ ≤ 30.4*x*ℓ^2/T + 3*x*ℓ^2/T := add_le_add hW hF
    _ = 33.4*(x*ℓ^2/T) := by ring
    _ ≤ 34*(x*ℓ^2/T) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- The R8 term in Bordignon 2021 page 1426.
The two real inputs majorize r4 at T plus one and the maximum of r6. -/
theorem bordignon_R8_le {q x T a c : ℝ} (hq : 3 ≤ q) (hqx : q ≤ x)
    (hu : 100 ≤ log x) (hT : 10 ≤ T)
    (ha : a ≤ 1.131 * log (q*(T+2)) + 13.788)
    (hc : c ≤ 1.75 * log (q*(T+2)) + 4.45) :
    (1/√x + 1/√(2.5 : ℝ))*(3/2+1/log x)/(2*π*(T-1))*(2*a+c) ≤ log x/3 := by
  have hx : 1 ≤ x := by linarith
  have hT0 : 0 < T-1 := by linarith
  have hu0 : 0 < log x := by linarith
  have hq0 : 0 < q := by linarith
  have h1 : 1/√x ≤ 1 := by
    have hs : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h2 : (1 : ℝ)/√2.5 ≤ 1 := by
    have hs : 1 ≤ √(2.5 : ℝ) := by simpa using sqrt_le_sqrt (show (1 : ℝ) ≤ 2.5 by norm_num)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hx0 : 0 < x := by linarith
  have hlogq := log_le_log hq0 hqx
  have hlogT := log_le_sub_one_of_pos (show 0 < T+2 by linarith)
  rw [log_mul hq0.ne' (by linarith : T+2 ≠ 0)] at ha hc
  have hA : 2*a+c ≤ 4.012*(log x+T+1)+32.026 := by linarith
  let w := (1/√x + 1/√(2.5 : ℝ))*(3/2+1/log x)/(2*π*(T-1))
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hW : w ≤ 0.504/(T-1) := by
    have h1u : 1/log x ≤ 0.01 := (div_le_iff₀ hu0).mpr (by linarith)
    have hm := mul_le_mul (show 1/√x + 1/√(2.5 : ℝ) ≤ 2 by linarith)
      (show 3/2+1/log x ≤ (1.51 : ℝ) by linarith) (by positivity) (by norm_num)
    dsimp [w]
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hT0.le
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [pi_gt_three]
  change w*(2*a+c) ≤ log x/3
  calc
    _ ≤ w*(4.012*(log x+T+1)+32.026) := mul_le_mul_of_nonneg_left hA hw0
    _ ≤ (0.504/(T-1))*(4.012*(log x+T+1)+32.026) :=
      mul_le_mul_of_nonneg_right hW (by positivity)
    _ = 0.504*(4.012*(log x+T+1)+32.026)/(T-1) := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ hT0).mpr
      nlinarith [mul_nonneg (show 0 ≤ log x-100 by linarith) (show 0 ≤ T-10 by linarith)]

/-- A majorant for R11 in Bordignon 2021 page 1426 Theorem 3.4.
It allows denominator 80 and any region constant between zero and ten. -/
theorem bordignon_R11_le {q x T R : ℝ} (hq : 3 ≤ q) (hx : 1 ≤ x)
    (hT : 10 ≤ T) (hR0 : 0 ≤ R) (hR : R ≤ 10) :
    let r := fun z : ℝ => min (0.247 * log z + 6.894) (0.298 * log z + 4.358)
    (√x + 2) * √q * log q ^ 2 / 80 +
        (√x + 1) * (R * r q * log q + r (q*(T+1))/(T+1) +
          (log T/π) * log (q*√T/(2*π*exp 1)) + r (q*T)) ≤
      √x * (√q * log q ^ 2 + 100 * log (q*T)^2) := by
  let ell := log (q*T)
  let r := fun z : ℝ => min (0.247 * log z + 6.894) (0.298 * log z + 4.358)
  change (√x + 2) * √q * log q ^ 2 / 80 +
      (√x + 1) * (R * r q * log q + r (q*(T+1))/(T+1) +
        (log T/π) * log (q*√T/(2*π*exp 1)) + r (q*T)) ≤
    √x * (√q * log q ^ 2 + 100 * ell^2)
  have hq0 : 0 < q := by linarith
  have hT0 : 0 < T := by linarith
  have hell : 3 ≤ ell := by
    apply (le_log_iff_exp_le (by positivity : 0 < q*T)).mpr
    have he : exp (3 : ℝ) ≤ (3 : ℝ)^3 := by
      rw [show exp (3 : ℝ) = exp 1^3 by simpa using exp_nat_mul (1 : ℝ) 3]
      exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
    have hqT := mul_le_mul hq hT (by norm_num : (0 : ℝ) ≤ 10) hq0.le
    nlinarith
  have hellq : log q ≤ ell := log_le_log hq0 (by nlinarith)
  have hellT : log T ≤ ell := log_le_log hT0 (by nlinarith)
  have hlq0 : 0 ≤ log q := log_nonneg (by linarith)
  have hlT0 : 0 ≤ log T := log_nonneg (by linarith)
  have hnext : log (q*(T+1)) ≤ ell+1 := by
    have hh := log_le_log (by positivity : 0 < q*(T+1))
      (show q*(T+1) ≤ (q*T)*2 by nlinarith)
    rw [show log ((q*T)*2) = log (q*T) + log 2 from log_mul (by positivity) (by norm_num)] at hh
    change log (q*(T+1)) ≤ ell + log 2 at hh
    linarith [log_two_lt_d9]
  have hLpos : 0 ≤ 0.247*ell+6.894 := by linarith
  have hq' : r q ≤ 0.247*ell+6.894 := (min_le_left ..).trans (by linarith)
  have hT' : r (q*T) ≤ 0.247*ell+6.894 := min_le_left ..
  have hn' : r (q*(T+1)) ≤ 0.247*ell+7.141 := (min_le_left ..).trans (by linarith)
  have hA : R * r q * log q ≤ 10*(0.247*ell+6.894)*ell := by
    calc
      _ ≤ R*(0.247*ell+6.894)*log q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' hR0) hlq0
      _ ≤ _ := by gcongr
  have hB : r (q*(T+1))/(T+1) ≤ 0.247*ell+7.141 := by
    calc
      _ ≤ (0.247*ell+7.141)/(T+1) := div_le_div_of_nonneg_right hn' (by linarith)
      _ ≤ _ := div_le_self (by linarith) (by linarith)
  have hd : 1 ≤ 2*π*exp 1 := by
    have h := mul_le_mul (show (6 : ℝ) ≤ 2*π by linarith [pi_gt_three])
      exp_one_gt_two.le (by norm_num) (by positivity)
    linarith
  have hsqT : √T ≤ T := by
    rw [sqrt_le_left hT0.le]
    nlinarith [sq_nonneg (T-1)]
  have hc' : log (q*√T/(2*π*exp 1)) ≤ ell := by
    apply log_le_log (by positivity)
    exact (div_le_self (by positivity) hd).trans
      (mul_le_mul_of_nonneg_left hsqT hq0.le)
  have hc : (log T/π)*log (q*√T/(2*π*exp 1)) ≤ ell^2 := by
    calc
      _ ≤ (log T/π)*ell := mul_le_mul_of_nonneg_left hc' (by positivity)
      _ ≤ ell*ell := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact (div_le_self hlT0 (by linarith [pi_gt_three])).trans hellT
      _ = _ := by ring
  have hinner : R * r q * log q + r (q*(T+1))/(T+1) +
        (log T/π)*log (q*√T/(2*π*exp 1)) + r (q*T) ≤ 50*ell^2 := by
    nlinarith [mul_nonneg (show 0 ≤ ell-3 by linarith) (show 0 ≤ ell by linarith),
      sq_nonneg (ell-3)]
  have hs : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
  have hfirst : (√x+2)*√q*log q ^ 2/80 ≤ √x * (√q * log q^2) := by
    have hh := mul_le_mul_of_nonneg_right (show (√x+2)/80 ≤ √x by linarith)
      (show 0 ≤ √q*log q^2 by positivity)
    convert hh using 1 <;> ring
  have hsecond : (√x+1) * (R * r q * log q + r (q*(T+1))/(T+1) +
        (log T/π)*log (q*√T/(2*π*exp 1)) + r (q*T)) ≤ √x * (100*ell^2) := by
    calc
      _ ≤ (√x+1)*(50*ell^2) := mul_le_mul_of_nonneg_left hinner (by positivity)
      _ ≤ (2*√x)*(50*ell^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  linarith only [hfirst, hsecond, show √x*(√q*log q^2+100*ell^2) =
    √x*(√q*log q^2) + √x*(100*ell^2) by ring]

private theorem abs_log_ratio_ge {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (htt : t ≤ 2*x) :
    |x-t|/(2*x) ≤ |log (x/t)| := by
  by_cases h : t ≤ x
  · have hlog := one_sub_inv_le_log_of_pos (div_pos hx ht)
    rw [inv_div] at hlog
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      _ ≤ (x-t)/x := div_le_div_of_nonneg_left (sub_nonneg.mpr h) hx (by linarith)
      _ = 1-t/x := by field_simp
      _ ≤ _ := hlog.trans (le_abs_self _)
  · have h' : x ≤ t := by linarith
    have hlog := one_sub_inv_le_log_of_pos (div_pos ht hx)
    rw [inv_div, show log (t/x) = -log (x/t) by rw [log_div ht.ne' hx.ne', log_div hx.ne' ht.ne']; ring] at hlog
    rw [abs_of_nonpos (sub_nonpos.mpr h'), neg_sub]
    calc
      _ ≤ (t-x)/t := div_le_div_of_nonneg_left (sub_nonneg.mpr h') ht htt
      _ = 1-x/t := by field_simp
      _ ≤ _ := hlog.trans (neg_le_abs _)

private theorem half_integer_dist_ne (m n : ℕ) : (m : ℝ)+1/2 ≠ n := by
  intro he
  rcases le_or_gt n m with h | h
  · have h' : (n : ℝ) ≤ m := by exact_mod_cast h
    linarith
  · have h' : (m : ℝ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith

/-- A harmonic upper bound for the near terms in Bordignon 2021 page 1424
Lemma 3.3, valid at every positive half integer and for the needed exponents. -/
theorem bordignon_near_perron_le (m : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 2) :
    let x := (m : ℝ) + 1/2
    (∑ n ∈ range (2*m+1), if x/2 < (n : ℝ) ∧ (n : ℝ) < 2*x then
        vonMangoldt n * (x/n)^b / |log (x/n)| else 0) ≤
      32*x*log (2*x)*(1+log (2*x)) := by
  let x := (m : ℝ)+1/2
  have hx : 0 < x := by dsimp [x]; positivity
  have h2x : 1 ≤ 2*x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog0 : 0 ≤ log (2*x) := log_nonneg h2x
  have hpt (n : ℕ) :
      (if x/2 < (n : ℝ) ∧ (n : ℝ) < 2*x then vonMangoldt n*(x/n)^b / |log (x/n)| else 0) ≤
        8*x*log (2*x)*(1/|x-(n : ℝ)|) := by
    have hd : 0 < |x-(n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (half_integer_dist_ne m n))
    split_ifs with h
    · have hn0 : 0 < (n : ℝ) := by linarith [h.1]
      have hr : (x/n)^b ≤ (4 : ℝ) := by
        calc
          _ ≤ (2 : ℝ)^b := rpow_le_rpow (by positivity) ((div_le_iff₀ hn0).mpr (by linarith [h.1])) hb0
          _ ≤ (2 : ℝ)^(2 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hb
          _ = _ := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]; norm_num
      have hv := vonMangoldt_le_log.trans (log_le_log hn0 h.2.le)
      have hlog := abs_log_ratio_ge hx hn0 h.2.le
      have hlogp := (div_pos hd (by positivity : 0 < 2*x)).trans_le hlog
      calc
        _ ≤ (log (2*x)*4)/|log (x/n)| := by
          exact div_le_div_of_nonneg_right (mul_le_mul hv hr (by positivity) hlog0) hlogp.le
        _ ≤ (log (2*x)*4)/(|x-(n:ℝ)|/(2*x)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlog
        _ = _ := by field_simp [hx.ne', hd.ne'] <;> ring
    · positivity
  have hrec (k : ℕ) : (∑ i ∈ range k, (1 : ℝ)/((i : ℝ)+1/2)) ≤
      2*(harmonic k : ℝ) := by
    rw [harmonic, Rat.cast_sum, mul_sum]
    apply sum_le_sum
    intro i _
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Nat.cast_add, Nat.cast_one]
    rw [← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have hD : (∑ n ∈ range (2*m+1), 1/|x-(n : ℝ)|) ≤ 4*(1+log (2*x)) := by
    rw [show 2*m+1 = (m+1)+m by omega, sum_range_add]
    have hlow : (∑ n ∈ range (m+1), 1/|x-(n : ℝ)|) =
        ∑ i ∈ range (m+1), (1 : ℝ)/((i : ℝ)+1/2) := by
      rw [← sum_range_reflect (fun n : ℕ => 1/|x-(n : ℝ)|) (m+1)]
      apply sum_congr rfl
      intro i hi
      have him : i ≤ m := by simpa using Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hcast : ((m-i : ℕ) : ℝ) = (m : ℝ)-i := Nat.cast_sub him
      rw [show m + 1 - 1 - i = m-i by omega, hcast]
      congr 1
      rw [show x-((m : ℝ)-i) = (i : ℝ)+1/2 by dsimp [x]; ring]
      exact abs_of_nonneg (by positivity)
    have hhigh : (∑ n ∈ range m, 1/|x-(((m+1)+n : ℕ) : ℝ)|) =
        ∑ i ∈ range m, (1 : ℝ)/((i : ℝ)+1/2) := by
      apply sum_congr rfl
      intro i _
      push_cast
      rw [show x-((m : ℝ)+1+i) = -((i : ℝ)+1/2) by dsimp [x]; ring, abs_neg, abs_of_nonneg (by positivity)]
    rw [hlow, hhigh]
    have h1 := hrec (m+1)
    have h2 := hrec m
    have hg1 := harmonic_le_one_add_log (m+1)
    have hlog1 : log ((m+1 : ℕ) : ℝ) ≤ log (2*x) :=
      log_le_log (by positivity) (by dsimp [x]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
    have hlog2 : log (m : ℝ) ≤ log (2*x) := by
      by_cases hm : m = 0
      · simp [hm, hlog0]
      · exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm)
          (by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith [harmonic_le_one_add_log m]
  change (∑ n ∈ range (2*m+1), _) ≤ _
  calc
    _ ≤ ∑ n ∈ range (2*m+1), 8*x*log (2*x)*(1/|x-(n : ℝ)|) := sum_le_sum fun n _ => hpt n
    _ = 8*x*log (2*x)*(∑ n ∈ range (2*m+1), 1/|x-(n : ℝ)|) := by rw [mul_sum]
    _ ≤ 8*x*log (2*x)*(4*(1+log (2*x))) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by ring

open MeasureTheory in
/-- The Dirichlet series in the Perron error of Bordignon 2021 page 1424
admits a coarse elementary bound, sufficient at the Chen scale. -/
theorem bordignon_mangoldt_series_le {u : ℝ} (hu : 0 < u) :
    (∑' n : ℕ, vonMangoldt n / (n : ℝ)^(1+1/u)) ≤ 4*u^2 := by
  let a : ℝ := 1/(2*u)
  have ha : 0 < a := by dsimp [a]; positivity
  let g := fun x : ℝ => x^(-1-a)
  let f := fun n : ℕ => vonMangoldt n / (n : ℝ)^(1+1/u)
  have hgA : AntitoneOn g (Set.Ici (1 : ℝ)) :=
    (antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -1-a ≤ 0)).mono
      (by intro x hx; exact lt_of_lt_of_le (show (0 : ℝ) < 1 from zero_lt_one) (show (1 : ℝ) ≤ x from hx))
  have hgI : IntegrableOn g (Set.Ioi (1 : ℝ)) := integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hg0 : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ g x :=
    fun x hx => rpow_nonneg (le_of_lt (zero_lt_one.trans hx)) _
  have hbound := AntitoneOn.tsum_comp_add_le_integral 1 (by simpa using hgA) (by simpa using hgI)
    (by simpa using hg0)
  have hbound' : (∑' n : ℕ, g (n+2 : ℕ)) ≤ 1/a := by
    have hi : ∫ x in Set.Ioi (1 : ℝ), g x = 1/a := by
      dsimp [g]
      rw [integral_Ioi_rpow_of_lt (by linarith : -1-a < -1) zero_lt_one,
        one_rpow, show -1-a+1 = -a by ring]
      ring
    push_cast at hbound
    rw [hi] at hbound
    convert hbound using 1
    apply tsum_congr
    intro n
    congr 1
    push_cast
    ring
  have hgS : Summable (fun n : ℕ => g (n+2 : ℕ)) := by
    exact (summable_nat_add_iff (f := fun n : ℕ => g n) 2).2
      (AntitoneOn.summable_of_integrableOn_Ioi (N := 1) (by simpa using hgA)
        (by simpa using hgI) (by simpa using hg0))
  have hf0 : ∀ n, 0 ≤ f n := fun n => div_nonneg vonMangoldt_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)
  have hterm (n : ℕ) : f (n+2) ≤ (1/a) * g (n+2 : ℕ) := by
    let t := ((n+2 : ℕ) : ℝ)
    have ht : 0 < t := by dsimp [t]; positivity
    have hl : log t ≤ t^a/a := by
      apply (le_div_iff₀ ha).mpr
      rw [rpow_def_of_pos ht, mul_comm]
      linarith [add_one_le_exp (a*log t)]
    have he : (1 : ℝ)+1/u = a+(1+a) := by
      dsimp [a]
      field_simp
      ring
    calc
      _ ≤ (t^a/a)/t^(1+1/u) :=
        div_le_div_of_nonneg_right (vonMangoldt_le_log.trans hl) (by positivity)
      _ = (1/a)*g t := by
        dsimp [g]
        rw [he, rpow_add ht, show -1-a = -(1+a) by ring, rpow_neg ht.le]
        field_simp [(rpow_pos_of_pos ht a).ne']
  have hgSz : Summable (fun n : ℕ => (1/a)*g (n+2 : ℕ)) := hgS.mul_left (1/a)
  have hfS : Summable (fun n : ℕ => f (n+2)) := hgSz.of_nonneg_of_le (fun n => hf0 _) hterm
  have hSS := hfS.tsum_le_tsum hterm hgSz
  rw [tsum_mul_left] at hSS
  have hfAll := (summable_nat_add_iff 2).mp hfS
  have hfpre : (∑ i ∈ range 2, f i) = 0 := by norm_num [f, sum_range_succ]
  change (∑' n : ℕ, f n) ≤ _
  rw [← hfAll.sum_add_tsum_nat_add 2, hfpre, zero_add]
  exact hSS.trans ((mul_le_mul_of_nonneg_left hbound' (by positivity)).trans_eq (by
    dsimp [a]; field_simp; ring))

/-- A bound on the truncated Perron error on page 1424 of Bordignon 2021
before the separation of the near terms. CONDITIONAL on the supplied series
estimate, for which the paper gives eq 4, and the near sum bound. -/
theorem bordignon_perron_error_le {x u T S A : ℝ} (hx : 0 ≤ x) (hu : 100 ≤ u)
    (hT : 0 < T) (hS : S ≤ 4*u^2)
    (hA : A ≤ 32*x*(u+log 2)*(1+u+log 2)) :
    exp 1*x*S/(π*T*log 2) + A/(π*T) ≤ x*u^3/T := by
  have hu0 : 0 ≤ u := by linarith
  have hlog2 : (0.69 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hlog2' : log (2 : ℝ) ≤ 0.7 := by linarith [log_two_lt_d9]
  have hπ : (3 : ℝ) ≤ π := pi_gt_three.le
  have hπlog : (2 : ℝ) ≤ π*log 2 := by
    have h := mul_le_mul hπ hlog2 (by norm_num) (by positivity)
    linarith
  have hmain : exp 1*x*S/(π*T*log 2) ≤ 8*x*u^2/T := by
    rw [show π*T*log 2 = (π*log 2)*T by ring, ← div_div]
    apply div_le_div_of_nonneg_right _ hT.le
    calc
      _ ≤ exp 1*x*(4*u^2)/(π*log 2) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity))
          (by positivity)
      _ ≤ 8*x*u^2 := by
        apply (div_le_iff₀ (by positivity)).mpr
        calc
          _ = exp 1*(4*x*u^2) := by ring
          _ ≤ 3*(4*x*u^2) := mul_le_mul_of_nonneg_right exp_one_lt_three.le (by positivity)
          _ = 12*x*u^2 := by ring
          _ ≤ 16*x*u^2 := by gcongr <;> norm_num
          _ = (8*x*u^2)*2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hπlog (by positivity)
  have ha : u+log 2 ≤ 1.01*u := by linarith
  have hb : 1+u+log 2 ≤ 1.02*u := by linarith
  have hA' : A ≤ 33*x*u^2 := by
    calc
      _ ≤ 32*x*(1.01*u)*(1.02*u) := hA.trans (by gcongr)
      _ = 32.9664*(x*u^2) := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (show (32.9664 : ℝ) ≤ 33 by norm_num)
          (show 0 ≤ x*u^2 by positivity)
        convert h using 1 <;> ring
  have hnear : A/(π*T) ≤ 11*x*u^2/T := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hT.le
    calc
      _ ≤ 33*x*u^2/π := div_le_div_of_nonneg_right hA' (by positivity)
      _ ≤ 33*x*u^2/3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hπ
      _ = _ := by ring
  calc
    _ ≤ 8*x*u^2/T + 11*x*u^2/T := add_le_add hmain hnear
    _ = 19*(x*u^2)/T := by ring
    _ ≤ u*(x*u^2)/T := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hT.le
    _ = _ := by ring

/-- Bordignon 2021 page 1424 Lemma 3.3. At a positive half integer,
the two explicit Perron error terms fit within the cube-log allowance. -/
theorem bordignon_half_integer_perron_error (m : ℕ) {T : ℝ}
    (hT : 0 < T) (hu : 100 ≤ log ((m : ℝ)+1/2)) :
    let x := (m : ℝ)+1/2
    let u := log x
    exp 1*x*(∑' n : ℕ, vonMangoldt n / (n : ℝ)^(1+1/u))/(π*T*log 2) +
      (∑ n ∈ range (2*m+1), if x/2 < (n : ℝ) ∧ (n : ℝ) < 2*x then
        vonMangoldt n*(x/n)^(1+1/u)/|log (x/n)| else 0)/(π*T) ≤ x*u^3/T := by
  let x := (m : ℝ)+1/2
  have hx : 0 < x := by dsimp [x]; positivity
  have hu0 : 0 < log x := by linarith
  have hu1 : (1 : ℝ) ≤ log x := by linarith
  have hb : 1+1/log x ≤ (2 : ℝ) := by
    have h := (div_le_iff₀ hu0).mpr (show (1 : ℝ) ≤ 1*log x by simpa)
    linarith
  refine bordignon_perron_error_le hx.le hu hT (bordignon_mangoldt_series_le hu0) ?_
  have hnear := bordignon_near_perron_le (b := 1+1/log x) m (by positivity) hb
  have hlog : log (2*((m : ℝ)+1/2)) = log ((m : ℝ)+1/2)+log 2 := by
    rw [log_mul (by norm_num) hx.ne', add_comm]
  simpa only [x, hlog, add_assoc] using hnear

/-- The terms of the remainder in Bordignon 2021 page 1426 fit the
majorant of cut C10. The terms are grouped as R2, R3, R5, R7 with its
fringe, R8, and R11. CONDITIONAL on the displayed component bounds. -/
theorem bordignon_remainder_le {x q T R2 R3 R5 R7f R8 R11 : ℝ}
    (hq : 3 ≤ q) (hqx : q ≤ x) (hu : 100 ≤ log x) (hT : 10 ≤ T)
    (h2 : R2 ≤ x*log x^3/T) (h3 : R3 ≤ x*log x^3/T)
    (h5 : R5 ≤ T*log x/2) (h7 : R7f ≤ 34*x*log (q*(T+2))^2/T)
    (h8 : R8 ≤ log x/3) (h11 : R11 ≤ √x*(√q*log q^2 + 100*log (q*T)^2)) :
    log q/log 2 + R2 + R3 + log 2 + R5 + R7f + R8 + log x + R11 ≤
      2*x*log x^3/T + 40*x*log (q*(T+2))^2/T +
        2*T*log x + √x*(√q*log q^2 + 100*log (q*T)^2) := by
  have hx : 0 ≤ x := by linarith
  have hq0 : 0 < q := by linarith
  have hu0 : 0 ≤ log x := by linarith
  have hT0 : 0 < T := by linarith
  have hlog2 : (2/3 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hqlog : log q/log 2 ≤ 1.5*log x := by
    have h := log_le_log hq0 hqx
    apply (div_le_iff₀ (by positivity)).mpr
    have h' := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 1.5*log x by positivity)
    linarith
  have hs : log q/log 2 + log 2 + log x + R5 + R8 ≤ 2*T*log x := by
    nlinarith [mul_le_mul_of_nonneg_right hT hu0, log_two_lt_d9]
  have h23 := add_le_add h2 h3
  have hfringe : R7f ≤ 40*x*log (q*(T+2))^2/T := by
    refine h7.trans ?_
    have h' := mul_le_mul_of_nonneg_right (show (34 : ℝ) ≤ 40 by norm_num)
      (show 0 ≤ x*log (q*(T+2))^2/T by positivity)
    convert h' using 1 <;> ring
  calc
    _ = (R2+R3) + R7f + (log q/log 2 + log 2 + log x + R5 + R8) + R11 := by ring
    _ ≤ _ := by
      apply add_le_add (add_le_add (add_le_add _ hfringe) hs) h11
      convert h23 using 1 <;> ring

private noncomputable def bordignonCountError (z : ℝ) : ℝ :=
  min (0.247 * log z + 6.894) (0.298 * log z + 4.358)

private noncomputable def bordignonWindow (q T : ℝ) : ℝ :=
  (T+1)/π * log (q*(T+1)/(2*π*exp 1)) -
  (T-1)/π * log (q*(T-1)/(2*π*exp 1)) +
  bordignonCountError (q*(T+1)) + bordignonCountError (q*(T-1))

private noncomputable def bordignonLocalFive (q y : ℝ) : ℝ :=
  2.5 * (1.75 * log (q*y) + 1/(2.5+y^2) + 1/(y*√(2.25+y^2)) + π/(4*y) + 3.31) + 0.62

private noncomputable def bordignonLocalSix (y : ℝ) : ℝ :=
  1.75 * log (2+|y|) + 1/(2.5+y^2) + 2.43 + 1/√((4+y^2)*(0.25+y^2)) + 0.62

noncomputable def bordignonHalfRemainder (m : ℕ) (q T y w : ℝ) : ℝ :=
  let x := (m : ℝ)+1/2
  let u := log x
  let C := eulerMascheroniConstant
  let R2 := exp 1*x*(∑' n : ℕ, vonMangoldt n / (n : ℝ)^(1+1/u))/(π*T*log 2) +
      (∑ n ∈ range (2*m+1), if x/2 < (n : ℝ) ∧ (n : ℝ) < 2*x then
        vonMangoldt n*(x/n)^(1+1/u)/|log (x/n)| else 0)/(π*T)
  let R3 := ((u - C + 0.1877 / u + (2 : ℝ) ^ (1 + 1 / u)) *
      ((x * u + 3 * x / 2 - 1 / 2) * u + x * (u + log 2 + 2) * (u + log 2))) /
        (π * T * log 2)
  let R5 := (u - C + 0.1877/u) * (T+1)*exp (log (x+1/2)/u)/(2*π)
  let R7 := (3/2+1/u)*(exp 1*x+2.5^(1+1/u))/(2*π*(T-1)) *
    (bordignonWindow q (T+1)*(bordignonWindow q (T+1)+1)+bordignonLocalFive q y)
  let R8 := (1/√x+1/√(2.5 : ℝ))*(3/2+1/u)/(2*π*(T-1)) *
    (2*bordignonWindow q (T+1)+bordignonLocalSix w)
  let R11 := (√x+2)*√q*log q^2/80 + (√x+1)*
    (10*bordignonCountError q*log q + bordignonCountError (q*(T+1))/(T+1) +
      (log T/π)*log (q*√T/(2*π*exp 1)) + bordignonCountError (q*T))
  log q/log 2 + R2 + R3 + log 2 + R5 + (R7+x/(T-1)*bordignonWindow q T) + R8 + u + R11

private theorem bordignonWindow_nonneg {q T : ℝ} (hq : 3 ≤ q) (hT : 10 ≤ T) :
    0 ≤ bordignonWindow q T := by
  have hx : 0 < T-1 := by linarith
  have hp : 0 < T+1 := by linarith
  have hq0 : 0 < q := by linarith
  have hden : 0 < 2*π*exp 1 := by positivity
  have hden' : 2*π*exp 1 ≤ 24 := by
    have h := mul_le_mul (show (2 : ℝ)*π ≤ 8 by linarith [pi_lt_four])
      exp_one_lt_three.le (exp_pos _).le (by norm_num)
    linarith
  have hbase : (27 : ℝ) ≤ q*(T-1) := by
    have h := mul_le_mul hq (show (9 : ℝ) ≤ T-1 by linarith) (by norm_num) hq0.le
    linarith
  have hlogL : 0 ≤ log (q*(T-1)/(2*π*exp 1)) :=
    log_nonneg ((le_div_iff₀ hden).mpr (by linarith))
  have hqord : q*(T-1) ≤ q*(T+1) := mul_le_mul_of_nonneg_left (by linarith) hq0.le
  have hlogR := log_le_log (by positivity : 0 < q*(T-1)/(2*π*exp 1))
    (div_le_div_of_nonneg_right hqord hden.le)
  have hfirst : (T-1)/π * log (q*(T-1)/(2*π*exp 1)) ≤
      (T+1)/π * log (q*(T+1)/(2*π*exp 1)) := by
    exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) pi_pos.le)
      hlogR hlogL (by positivity)
  have hE (z : ℝ) (hz : 1 ≤ z) : 0 ≤ bordignonCountError z := by
    have hz' := log_nonneg hz
    exact le_min (by linarith) (by linarith)
  unfold bordignonWindow
  linarith [hE _ (by linarith : 1 ≤ q*(T-1)), hE _ (by linarith : 1 ≤ q*(T+1))]

/-- All the elementary remainder terms fit the envelope of cut C10
at the half integers in Bordignon 2021 page 1424 Lemma 3.3. -/
theorem bordignon_half_remainder_le (m : ℕ) {q T y w : ℝ}
    (hq : 3 ≤ q) (hqx : q ≤ (m : ℝ)+1/2) (hT : 10 ≤ T)
    (hu : 100 ≤ log ((m : ℝ)+1/2)) (hy : y ∈ Set.Icc (T-1) (T+1))
    (hw : |w| ≤ T+1) :
    let x := (m : ℝ)+1/2
    bordignonHalfRemainder m q T y w + 2*log x ≤
      2*x*log x^3/T + 40*x*log (q*(T+2))^2/T +
        2*T*log x + √x*(√q*log q^2 + 100*log (q*T)^2) := by
  let x := (m : ℝ)+1/2
  let u := log x
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1000 : 1000 ≤ x := by
    have h : (1000 : ℝ) ≤ exp 100 := by
      have h' := pow_div_factorial_le_exp (100 : ℝ) (by norm_num) 2
      norm_num at h'
      linarith
    exact h.trans ((le_log_iff_exp_le hx).mp hu)
  have hx1 : 1 ≤ x := by linarith
  have hT0 : 0 < T := by linarith
  have hC : 0 ≤ eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
  have h2 := bordignon_half_integer_perron_error m hT0 hu
  have h3 := bordignon_R3_le hx1 hu hT0 hC
  have h5 := bordignon_R5_le hx hu hT hC
  have hA : bordignonWindow q (T+1) ≤ 1.131*log (q*(T+2)) + 13.788 := by
    simpa only [bordignonWindow, bordignonCountError, show T+1+1 = T+2 by ring]
      using bordignon_r4_le hq (by linarith : 10 ≤ T+1)
  have hB : bordignonWindow q T ≤ 1.131*log (q*(T+2)) + 13.788 := by
    have hbase : 0 < q*(T+1) := by positivity
    have hl := log_le_log hbase (mul_le_mul_of_nonneg_left (show T+1 ≤ T+2 by linarith) (by linarith))
    have h := bordignon_r4_le hq hT
    dsimp [bordignonWindow, bordignonCountError]
    linarith
  have hc5 : bordignonLocalFive q y ≤ 4.375*log (q*(T+2))+9.4 :=
    bordignon_r5_le hq hT hy.1 hy.2
  have hc6 : bordignonLocalSix w ≤ 1.75*log (q*(T+2))+4.45 :=
    bordignon_r6_le hq hT hw
  have h7 := bordignon_R7_fringe_le hq hx1000 hu hT
    (bordignonWindow_nonneg hq (by linarith : 10 ≤ T+1)) hA hB hc5
  have h8 := bordignon_R8_le hq hqx hu hT hA hc6
  have h11 := bordignon_R11_le hq hx1 hT (by norm_num : (0 : ℝ) ≤ 10) le_rfl
  dsimp only [bordignonHalfRemainder]
  have hqlog : log q/log 2 ≤ 1.5*log x := by
    have hl := log_le_log (show 0 < q by linarith) hqx
    have hprod := mul_le_mul_of_nonneg_left (show (2/3 : ℝ) ≤ log 2 by linarith [log_two_gt_d9])
      (show 0 ≤ 1.5*log x by positivity)
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hTc := mul_le_mul_of_nonneg_right hT (show 0 ≤ log x by linarith)
  have hsmall : log q/log 2 + log 2 + log x + 2*log x +
        (log x-eulerMascheroniConstant+0.1877/log x)*(T+1)*exp (log (x+1/2)/log x)/(2*π) +
        (1/√x+1/√(2.5 : ℝ))*(3/2+1/log x)/(2*π*(T-1))*
          (2*bordignonWindow q (T+1)+bordignonLocalSix w) ≤ 2*T*log x := by
    linarith [h5, h8, log_two_lt_d9]
  dsimp [x] at h2 h3 h5 h7 h8 h11 hsmall
  simp only [bordignonCountError]
  have hfringe : 34*((m : ℝ)+1/2)*log (q*(T+2))^2/T ≤
      40*((m : ℝ)+1/2)*log (q*(T+2))^2/T := by
    have h := mul_le_mul_of_nonneg_right (show (34 : ℝ) ≤ 40 by norm_num)
      (show 0 ≤ ((m : ℝ)+1/2)*log (q*(T+2))^2/T by positivity)
    convert h using 1 <;> ring
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add h2 h3) (h7.trans hfringe)) hsmall) h11
  convert hsum using 1 <;> ring


/-- LEAF: Bordignon 2021 Theorem 3.4 pages 1425 to 1429 for primitive
nonprincipal characters at the half-integer arguments of Lemma 3.3.
The Perron contribution uses the first bound in the proof of Lemma 3.3.
Include the critical line as in the final formula on page 1429. The two
ordinates give the two maxima in the remainder. The low-zero term uses
the conservative gap 80 and region constant ten. -/
theorem bordignon_half_formula {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    (m : ℕ) {T : ℝ} (hx : exp 100 ≤ (m : ℝ)+1/2) (hT : 10 ≤ T) :
    let x := (m : ℝ)+1/2
    ∃ (s : Multiset ℂ) (y w : ℝ),
      (∀ ρ ∈ s, χ.LFunction ρ = 0 ∧ 1/2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) ∧
      (∀ ρ, s.count ρ = if χ.LFunction ρ = 0 ∧ 1/2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T
        then (analyticOrderAt χ.LFunction ρ).toNat else 0) ∧
      y ∈ Set.Icc (T-1) (T+1) ∧ |w| ≤ T+1 ∧
      ‖∑ n ∈ Icc 1 m, (vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
        (s.map (fun ρ => x ^ ρ.re / ‖ρ‖)).sum + bordignonHalfRemainder m q T y w := by
  sorry

private theorem bordignon_zero_terms_mono (s : Multiset ℂ) {x y : ℝ} (hy : 0 ≤ y)
    (hyx : y ≤ x) (hstrip : ∀ ρ ∈ s, 0 ≤ ρ.re) :
    (s.map (fun ρ => y ^ ρ.re / ‖ρ‖)).sum ≤ (s.map (fun ρ => x ^ ρ.re / ‖ρ‖)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons ρ s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine add_le_add ?_ (ih (fun z hz => hstrip z (Multiset.mem_cons_of_mem hz)))
    exact div_le_div_of_nonneg_right
      (rpow_le_rpow hy hyx (hstrip ρ (Multiset.mem_cons_self _ _))) (norm_nonneg _)

private theorem bordignon_envelope_mono {q T x y : ℝ} (hq : 3 ≤ q) (hT : 10 ≤ T)
    (hy : 1 ≤ y) (hyx : y ≤ x) :
    2*y*log y^3/T + 40*y*log (q*(T+2))^2/T + 2*T*log y +
        √y*(√q*log q^2 + 100*log (q*T)^2) ≤
      2*x*log x^3/T + 40*x*log (q*(T+2))^2/T + 2*T*log x +
        √x*(√q*log q^2 + 100*log (q*T)^2) := by
  have hlog := log_le_log (by linarith : 0 < y) hyx
  have hlog0 := log_nonneg hy
  have hT0 : 0 ≤ T := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hx0 : 0 ≤ x := hy0.trans hyx
  gcongr

/-- CONDITIONAL on the half-integer Bordignon formula.
Pass to a real endpoint by adding at most one Mangoldt term. -/
theorem bordignon_psi_majorant {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    {x T : ℝ} (hx : exp 101 ≤ x) (hT : 10 ≤ T) (hqx : (q : ℝ) ≤ x/2) :
    ∃ s : Multiset ℂ,
      (∀ ρ ∈ s, χ.LFunction ρ = 0 ∧ 1/2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) ∧
      (∀ ρ, s.count ρ = if χ.LFunction ρ = 0 ∧ 1/2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T
        then (analyticOrderAt χ.LFunction ρ).toNat else 0) ∧
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
        (s.map (fun ρ => x ^ ρ.re / ‖ρ‖)).sum +
          (2 * x * log x ^ 3 / T + 40 * x * log (q * (T + 2)) ^ 2 / T +
            2 * T * log x + √x * (√(q : ℝ) * log q ^ 2 + 100 * log (q * T)^2)) := by
  let m := ⌊x⌋₊-1
  let y := (m : ℝ)+1/2
  have hx0 : 0 < x := (exp_pos _).trans_le hx
  have hx3 : (3 : ℝ) ≤ x := (show (3 : ℝ) ≤ exp 101 by linarith [add_one_le_exp (101 : ℝ)]).trans hx
  have hm : m+1 = ⌊x⌋₊ := by have h : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith); omega
  have hmy : (⌊x⌋₊ : ℝ) = y+1/2 := by rw [← hm]; push_cast; dsimp [y]; ring
  have hyx : y ≤ x := by linarith [Nat.floor_le hx0.le]
  have hy2 : x/2 ≤ y := by linarith [Nat.lt_floor_add_one x]
  have hy : 0 < y := (by positivity : 0 < x/2).trans_le hy2
  have hyE : exp 100 ≤ y := by
    have h : 2*exp (100 : ℝ) ≤ exp 101 := by
      rw [show (101 : ℝ) = 100+1 by norm_num, exp_add, mul_comm 2]
      exact mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos _).le
    linarith
  have hylog : 100 ≤ log y := (le_log_iff_exp_le hy).mpr hyE
  obtain ⟨s, y5, y6, hs, hc, h5, h6, hψ⟩ := bordignon_half_formula hq χ hχ hχ1 m hyE hT
  have hr := bordignon_half_remainder_le m (by exact_mod_cast hq) (hqx.trans hy2) hT hylog h5 h6
  have hlogx : log x ≤ 2*log y := by
    have hl := log_le_log hx0 (show x ≤ 2*y by linarith)
    rw [log_mul (by norm_num) hy.ne'] at hl
    linarith [log_two_lt_d9]
  have hΛ : ‖(vonMangoldt (m+1) : ℂ) * χ ((m+1 : ℕ) : ZMod q)‖ ≤ log x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    calc
      _ ≤ vonMangoldt (m+1) := mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
      _ ≤ log ((m+1 : ℕ) : ℝ) := vonMangoldt_le_log
      _ ≤ _ := log_le_log (by positivity) (by rw [hm]; exact Nat.floor_le hx0.le)
  have hset : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  refine ⟨s, hs, hc, ?_⟩
  rw [← hm, hset, sum_insert (fun hn => (mem_Icc.mp hn).2.not_gt (by omega))]
  have hpart : ‖∑ n ∈ Icc 1 m, (vonMangoldt n : ℂ)*χ (n : ZMod q)‖ +
      ‖(vonMangoldt (m+1) : ℂ) * χ ((m+1 : ℕ) : ZMod q)‖ ≤
        (s.map (fun ρ => y ^ ρ.re / ‖ρ‖)).sum + (bordignonHalfRemainder m q T y5 y6 + 2*log y) := by
    linarith only [hψ, hΛ, hlogx]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  exact hpart.trans (add_le_add
    (bordignon_zero_terms_mono s hy.le hyx (fun z hz => by linarith [(hs z hz).2.1]))
    (hr.trans (bordignon_envelope_mono (q := (q : ℝ)) (T := T)
      (by exact_mod_cast hq) hT ((one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 100)).trans hyE) hyx)))

/-- CONDITIONAL on mcCurley_at_level, bordignon_exceptional_gap,
bennett_large_zeros_le and bordignon_half_formula.
Assemble the two zero contributions and the remainder in the repaired route for
Yamada 2015 page 23 eq 101. The exceptional conductor, if allowed, is small. -/
theorem psi_small_of_zero_cut {N x : ℝ} {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    (hN : exp (exp 36) < N) (hx : N ^ ((1 : ℝ) / 8) ≤ x) (hxu : x ≤ 2 * N)
    (hqQ : (q : ℝ) ≤ log (2 * N) ^ 10)
    (hallow : ∀ β : ℝ, β < 1 → 1 - 1 / (20 * log (log (2 * N) ^ 10)) ≤ β →
      χ.LFunction (β : ℂ) = 0 → (q : ℝ) ≤ exp (1.29 * log (log N))) :
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
      3 * x / log x ^ 25 := by
  let L := log (log N)
  let u := log x
  let Q := log (2 * N)^10
  let T := u^30
  obtain ⟨hL, hu, huL, hlogU, hlogN, hlogLN⟩ := chen_log_scales hN hx hxu
  change 36 ≤ L at hL
  change (2 : ℝ)^32 ≤ u at hu
  change exp L / 8 ≤ u at huL
  change log u ≤ L + 1 at hlogU
  change log (2*N) ≤ 9*u at hlogN
  change log (log (2*N)) ≤ L+1 at hlogLN
  change (q : ℝ) ≤ Q at hqQ
  change ∀ β : ℝ, β < 1 → 1 - 1 / (20 * log Q) ≤ β →
    χ.LFunction (β : ℂ) = 0 → (q : ℝ) ≤ exp (1.29 * L) at hallow
  have hu0 : 0 < u := (by positivity : 0 < (2 : ℝ)^32).trans_le hu
  have hu10 : 10 ≤ u := (by norm_num : (10 : ℝ) ≤ 2^32).trans hu
  have hu101 : 101 ≤ u := (by norm_num : (101 : ℝ) ≤ 2^32).trans hu
  have hx0 : 0 < x := (rpow_pos_of_pos ((exp_pos _).trans hN) _).trans_le hx
  have hlog2N : u ≤ log (2*N) := log_le_log hx0 hxu
  have hlog2N0 : 0 < log (2*N) := hu0.trans_le hlog2N
  have hQ : 10 ≤ Q :=
    (by norm_num : (10 : ℝ) ≤ 10^10).trans
      (pow_le_pow_left₀ (by norm_num) (hu10.trans hlog2N) 10)
  have hT : 10 ≤ T :=
    (by norm_num : (10 : ℝ) ≤ 10^30).trans (pow_le_pow_left₀ (by norm_num) hu10 30)
  have hTexp : exp 30 ≤ T := by
    rw [show exp (30 : ℝ) = exp 1^30 by simp [← exp_nat_mul]]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_three]) _
  have hQ0 : 0 < Q := by linarith
  have hT0 : 0 < T := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlogQT : log (Q*T) ≤ 40*(L+1) := by
    rw [log_mul hQ0.ne' hT0.ne']
    dsimp only [Q, T]
    rw [log_pow, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hqU : (q : ℝ) ≤ (9*u)^10 := hqQ.trans
    (pow_le_pow_left₀ hlog2N0.le hlogN 10)
  have hqX : (q : ℝ) ≤ x / 2 := by
    calc
      _ ≤ (9*u)^10 := hqU
      _ ≤ (10 : ℝ)^10 * u^56 := by
        rw [mul_pow]
        exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by linarith) (by norm_num))
          (by positivity) (by norm_num)
      _ ≤ exp (u/2) := huge_exp_half hu
      _ ≤ x / 2 := by
        have he : 2 ≤ exp (u/2) := by linarith [add_one_le_exp (u/2)]
        have h := mul_le_mul_of_nonneg_left he (exp_pos (u/2)).le
        rw [← exp_add, show u/2+u/2 = u by ring, exp_log hx0] at h
        linarith
  obtain ⟨s, hs, hm, hψ⟩ := bordignon_psi_majorant hq χ hχ hχ1
    ((le_log_iff_exp_le hx0).mp hu101) hT hqX
  have hrem : 2*x*u^3/T + 40*x*log (q*(T+2))^2/T + 2*T*u +
      √x * (√(q : ℝ) * log q^2 + 100*log (q*T)^2) ≤ x/u^25 :=
    bordignon_majorant_budget hx0 hu (by exact_mod_cast hq) hqU
  have hcard : (s.card : ℝ) ≤ 40*(L+1)*u^30 := by
    have hc := bennett_large_zeros_le hq χ hχ hTexp s
      (fun z hz => ⟨(hs z hz).1, by linarith [(hs z hz).2.1], (hs z hz).2.2⟩)
      (fun z => by rw [hm z]; split_ifs <;> simp)
    have hl := log_le_log (mul_pos hq0 hT0) (mul_le_mul_of_nonneg_right hqQ hT0.le)
    exact hc.trans ((mul_le_mul_of_nonneg_left (hl.trans hlogQT) hT0.le).trans_eq (by
      dsimp only [T]; ring))
  let exceptional (ρ : ℂ) : Prop := ρ.im = 0 ∧ 1 - 1 / (20*log Q) ≤ ρ.re
  have hord (t : Multiset ℂ) (ht : t ≤ s) (hn : ∀ z ∈ t, ¬exceptional z) :
      (t.map (fun ρ => x ^ ρ.re / ‖ρ‖)).sum ≤ x/u^25 := by
    refine ordinaryZero_sum t hx0 hL huL hlogU ?_ ?_
    · exact (by exact_mod_cast Multiset.card_le_card ht : (t.card : ℝ) ≤ s.card).trans hcard
    · intro z hz
      obtain ⟨hzero, hre, hlt, him⟩ := hs z (Multiset.mem_of_le ht hz)
      refine ⟨hre, ?_⟩
      have hgap := (narrow_or_exceptional hQ hqQ χ hlt hzero).resolve_right (hn z hz)
      have hpos : 0 < log (Q * max |z.im| 10) := log_pos (by
        have hl : 10 ≤ max |z.im| (10 : ℝ) := le_max_right _ _
        nlinarith [mul_nonneg (show 0 ≤ Q - 10 by linarith)
          (show 0 ≤ max |z.im| (10 : ℝ) - 10 by linarith)])
      have hcmp := log_le_log
        (show 0 < Q * max |z.im| 10 by positivity)
        (mul_le_mul_of_nonneg_left (max_le him hT) hQ0.le)
      have hd : 1 / (800 * (L+1)) ≤ 1 / (20 * log (Q * max |z.im| 10)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left (hd.trans hgap) hu0.le |>.trans_eq (mul_comm _ _)
  have hsum : (s.map (fun ρ => x ^ ρ.re / ‖ρ‖)).sum ≤ 2*x/u^25 := by
    classical
    by_cases he : ∃ z ∈ s, exceptional z
    · obtain ⟨z, hz, hzE⟩ := he
      obtain ⟨hz0, hzre, hzlt, hzim⟩ := hs z hz
      have hzreal : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hzE.1.symm)
      have hw : 1 / (20 * log Q) ≤ mcCurleyWidth q 0 :=
        real_width_le hQ (hqQ.trans (by nlinarith))
      have hzW : 1 - mcCurleyWidth q z.im ≤ z.re := by rw [hzE.1]; linarith [hzE.2]
      obtain ⟨_, _, hreal, hsimple, huniq⟩ := mcCurley_at_level q χ z hzlt hzW hz0
      have hsmall := hallow z.re hzlt hzE.2 (by rwa [hzreal])
      have hgap := bordignon_exceptional_gap hq χ hχ hχ1 hreal hzlt (by rw [hzE.1] at hzW; exact hzW)
        (by rwa [hzreal])
      have hlogQ : 1 ≤ log Q := (le_log_iff_exp_le hQ0).mpr
        (exp_one_lt_three.le.trans (by linarith))
      have hwidth : 1 / (20 * log Q) ≤ 1/20 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hzre' : 1/2 < z.re := by linarith [hzE.2]
      have hterm : x ^ z.re / ‖z‖ ≤ x/u^25 := by
        rw [← hzreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < z.re)]
        simpa only [Complex.ofReal_re] using exceptionalZero_term hx0 hL huL hlogU
          (by exact_mod_cast (show 1 < q by omega)) hsmall hzre' hgap
      have hmz : s.count z = 1 := by rw [hm z, ite_eq_left ⟨hz0, hzre, hzlt, hzim⟩, hsimple]; rfl
      have he₁ : ∀ w ∈ s.erase z, ¬ exceptional w := by
        intro w hwmem hwE
        obtain ⟨hwz, _, hwlt, _⟩ := hs w (Multiset.mem_of_mem_erase hwmem)
        have hwW : 1 - mcCurleyWidth q w.im ≤ w.re := by rw [hwE.1]; linarith [hwE.2]
        have heq := (huniq χ w hwlt hwW hwz).2
        subst w
        have hcount : (s.erase z).count z = 0 := by rw [Multiset.count_erase_self, hmz]
        exact (Multiset.count_pos.mpr hwmem).ne' hcount
      have hd := hord (s.erase z) (Multiset.erase_le _ _) he₁
      rw [← Multiset.cons_erase hz, Multiset.map_cons, Multiset.sum_cons]
      rw [show 2*x/u^25 = x/u^25 + x/u^25 by ring]
      exact add_le_add hterm hd
    · have h := hord s le_rfl (fun z hz hE => he ⟨z, hz, hE⟩)
      have hxB : 0 ≤ x / u^25 := by positivity
      rw [show 2*x/u^25 = x/u^25 + x/u^25 by ring]
      exact h.trans (le_add_of_nonneg_right hxB)
  exact hψ.trans ((add_le_add hsum hrem).trans_eq (by change 2*x/u^25 + x/u^25 = 3*x/u^25; ring))

/-- CONDITIONAL on mcCurley_at_level,
bordignon_exceptional_gap, bennett_large_zeros_le and bordignon_half_formula.
Assemble the bounds for the half-open prime interval in Yamada page 23
eqs 101 and 102, with one admissible exception choice for all endpoints. -/
theorem repaired_small_prime_sum (N : ℝ) (hN : exp (exp 36) < N) :
    ∃ p : ℕ, (p = 0 ∨ p.Prime ∧ max 59 (2 + log (log N)) ≤ (p : ℝ)) ∧
      ∀ Y Z : ℝ, N ^ ((1 : ℝ)/8) < Y → Y ≤ 2*N → N ^ ((1 : ℝ)/8) ≤ Z →
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
          (q : ℝ) < log Y^10 → ¬p ∣ q →
          ‖∑ t ∈ (range ⌈Y⌉₊).filter (fun t : ℕ => t.Prime ∧ Z ≤ (t : ℝ)), χ (t : ZMod q)‖ ≤
            exp (-147) * Y / log Y^16 := by
  obtain ⟨p, hp, hchoose⟩ := choose_omitted_prime hN
  refine ⟨p, hp, ?_⟩
  intro Y Z hY hYu hZ q _ χ hχ hχ1 hqY hqP
  have hq := three_le_of_nonprincipal χ hχ1
  have hN0 : 0 < N := (exp_pos _).trans hN
  have hz0 : 0 < N^((1 : ℝ)/8) := rpow_pos_of_pos hN0 _
  have hY0 := hz0.trans hY
  have hZ0 := hz0.trans_le hZ
  obtain ⟨_, huY, _, _, _, _⟩ := chen_log_scales hN hY.le hYu
  have hlogN : exp 36 < log N := by simpa using log_lt_log (exp_pos _) hN
  have hzlog : log N / 8 ≤ log Z := by
    have h := log_le_log hz0 hZ
    rw [log_rpow hN0] at h
    linarith
  have hZ2 : 2 ≤ Z := by
    have hz2 : log 2 ≤ log Z := by linarith [log_two_lt_d9, add_one_le_exp (36 : ℝ)]
    exact (log_le_log_iff (by norm_num) hZ0).mp hz2
  have hlogs : log Y ≤ 9 * log Z := by
    have h := log_le_log hY0 hYu
    rw [log_mul (by norm_num) hN0.ne'] at h
    linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hZ2]
  have huY0 : 0 ≤ log Y := (by positivity : (0 : ℝ) ≤ 2^32).trans huY
  have hqQ : (q : ℝ) ≤ log (2*N)^10 :=
    hqY.le.trans (pow_le_pow_left₀ huY0 (log_le_log hY0 hYu) 10)
  refine prime_sum_from_theta χ huY hY0 hZ2 hlogs ?_
  intro t ht
  have htl := hZ.trans ht.1
  have htu := ht.2.trans hYu
  have ht0 := hz0.trans_le htl
  obtain ⟨_, hut, _, _, _, _⟩ := chen_log_scales hN htl htu
  have ht1 : 1 ≤ t := (by norm_num : (1 : ℝ) ≤ 2).trans (hZ2.trans ht.1)
  have hψ := psi_small_of_zero_cut hq χ hχ hχ1 hN htl htu hqQ
    (hchoose q χ hq hχ hχ1 hqQ hqP)
  have hθ := norm_psi_sub_theta_le χ ht1
  have hpower := prime_power_budget ht0 hut
  let A : ℂ := ∑ n ∈ Icc 1 ⌊t⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod q)
  let B : ℂ := ∑ p ∈ (Icc 1 ⌊t⌋₊).filter Nat.Prime, (log p : ℂ) * χ (p : ZMod q)
  change ‖B‖ ≤ _
  calc
    ‖B‖ = ‖A - (A - B)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖A‖ + ‖A - B‖ := norm_sub_le _ _
    _ ≤ 3*t/log t^25 + t/log t^25 := add_le_add hψ (hθ.trans hpower)
    _ = _ := by ring

/-- At the threshold of the route, the Liu and Wang coefficient with cutoff
exponent 7/5 is below 147. Yamada 2015 Lemma 2.3 page 4 and eq 101 page 23. -/
theorem liuWang_cutoff_too_weak : (π / (8 * 0.4923)) * exp (0.3 * 36) / (1.4 * 36)^2 < 147 := by
  have he : exp (0.3 * 36) ≤ (3 : ℝ)^11 := by
    calc
      _ ≤ exp (11 : ℝ) := exp_le_exp.mpr (by norm_num)
      _ = exp 1 ^ 11 := by simpa only [Nat.cast_ofNat, mul_one] using exp_nat_mul (1 : ℝ) 11
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
  calc
    _ ≤ ((4 : ℝ) / (8 * 0.4923)) * 3^11 / (1.4 * 36)^2 := by gcongr; exact pi_lt_four.le
    _ < _ := by norm_num

/-- At the Chen scale, the printed aggregate budget of Yamada page 23
eq 101 is strictly larger than the derived individual target. -/
theorem printed_aggregate_too_weak {u : ℝ} (hu : (2 : ℝ)^32 ≤ u) :
    exp (-147) / u^16 < exp (-212) / u^4 := by
  have hu0 : 0 < u := (by positivity : 0 < (2 : ℝ)^32).trans_le hu
  have hlight : exp (65 : ℝ) < u^12 := by
    calc
      _ = exp 1^65 := by
        simpa only [Nat.cast_ofNat, mul_one] using exp_nat_mul (1 : ℝ) 65
      _ ≤ 3^65 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ < ((2 : ℝ)^32)^12 := by norm_num
      _ ≤ u^12 := pow_le_pow_left₀ (by positivity) hu _
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  rw [show exp (-147 : ℝ) = exp (-212) * exp 65 by rw [← exp_add]; norm_num]
  calc
    _ < (exp (-212) * u^12) * u^4 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlight (exp_pos _)) (by positivity)
    _ = _ := by ring

/-- The numerical comparison immediately before Yamada 2015 page 23 eq 101.
The factor 10 to the minus fourth over six extra log powers fits under exp of minus 212. -/
theorem printed_eq101_scale {u : ℝ} (hu : exp (36 : ℝ) / 8 ≤ u) :
    (1 / 10000 : ℝ) / u^10 ≤ exp (-212) / u^4 := by
  have hu0 : 0 < u := (div_pos (exp_pos _) (by norm_num)).trans_le hu
  have h4 : 8^6 / (10000 : ℝ) ≤ exp 4 := by
    calc
      _ ≤ (2.7 : ℝ)^4 := by norm_num
      _ ≤ exp 1^4 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 4 := by simpa only [Nat.cast_ofNat, mul_one] using (exp_nat_mul (1 : ℝ) 4).symm
  have h216 : exp (216 : ℝ) = exp 36^6 := by
    simpa only [Nat.cast_ofNat, show (6 : ℝ) * 36 = 216 by norm_num] using exp_nat_mul (36 : ℝ) 6
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ exp (36 : ℝ)/8) hu 6
  have hlarge : exp (212 : ℝ) / 10000 ≤ u^6 := by
    refine le_trans ?_ h
    rw [div_pow, ← h216, show exp (216 : ℝ) = exp 212 * exp 4 by rw [← exp_add]; norm_num]
    apply (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr
    have hh := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp h4) (exp_pos 212).le
    nlinarith only [hh]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [exp_neg]
  apply (le_inv_mul_iff₀ (exp_pos 212)).mpr
  have hh := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ u^4 by positivity)
  linear_combination hh

end LeanLab.ChenExplicit.L72PrimeSum
