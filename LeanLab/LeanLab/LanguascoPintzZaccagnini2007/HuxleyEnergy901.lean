import LeanLab.Perelli1996.Divisor103
import LeanLab.Perelli1996.NairDivSum103
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.Tactic

/-!
Huxley 1972 pages 167 and 168. Dirichlet convolution coefficients and their mean square bound.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset LeanLab.Perelli1996.Section2
open scoped ArithmeticFunction.Moebius

/-- Huxley 1972 page 167, display 4.3. The coefficients of the convolution
power are bounded by the corresponding divisor function times the smoothing factor. -/
theorem huxley_display43_901 (X U a : ℕ) (Y : ℝ) (hY : 0 < Y) :
    let f : ArithmeticFunction ℂ :=
      ⟨fun n => if U < n ∧ n ≤ 2 * U then
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)) *
          (Real.exp (-(n : ℝ) / Y) : ℂ) else 0, by simp⟩
    ∀ m : ℕ, ‖(f ^ a) m‖ ≤
      (divisorCount (2 * a) m : ℝ) * Real.exp (-((a : ℝ) * U) / Y) := by
  intro f
  let Z := (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2
  have hZ (k n : ℕ) : (Z ^ k) n = divisorCount (2 * k) n := by
    simp only [Z, divisorCount, pow_mul]
  have hf (n : ℕ) : ‖f n‖ ≤ (Z n : ℝ) * Real.exp (-(U : ℝ) / Y) := by
    change ‖if U < n ∧ n ≤ 2 * U then
      (∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)) *
        (Real.exp (-(n : ℝ) / Y) : ℂ) else 0‖ ≤ _
    split_ifs with hn
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hdiv : ‖∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)‖ ≤ (Z n : ℝ) := by
        have he : Z n = n.divisors.card := by
          rw [← pow_one Z, hZ]
          norm_num
          exact (LeanLab.Perelli1996.Nair103.card_divisors_eq_divisorCount n).symm
        rw [he]
        calc
          _ ≤ ∑ d ∈ n.divisors.filter (fun d => d ≤ X), ‖(μ d : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _d ∈ n.divisors.filter (fun d => d ≤ X), (1 : ℝ) := Finset.sum_le_sum fun d _ => by
            rw [Complex.norm_intCast, ← Int.cast_abs]
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
          _ ≤ (n.divisors.card : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_filter_le _ _
      exact mul_le_mul hdiv (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (Nat.cast_le.mpr hn.1.le)) hY.le)) (Real.exp_nonneg _) (Nat.cast_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
  simp_rw [← hZ]
  induction a with
  | zero =>
      intro m
      by_cases h : m = 1 <;> simp [h]
  | succ a ih =>
      intro m
      let K := Real.exp (-((a : ℝ) * U) / Y)
      let L := Real.exp (-(U : ℝ) / Y)
      have hpow : Real.exp (-((a + 1 : ℕ) * (U : ℝ)) / Y) = K * L := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hpow, pow_succ f, pow_succ Z, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      calc
        _ ≤ ∑ p ∈ m.divisorsAntidiagonal, ‖(f ^ a) p.1 * f p.2‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ m.divisorsAntidiagonal,
            (((Z ^ a) p.1 : ℝ) * K) * ((Z p.2 : ℝ) * L) := by
          apply Finset.sum_le_sum
          intro p hp
          rw [norm_mul]
          exact mul_le_mul (ih p.1) (hf p.2) (norm_nonneg _) (by dsimp [K]; positivity)
        _ = _ := by
          push_cast
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring

/-- Huxley 1972 page 168, display 4.4. A coefficient bound by the divisor function
implies the energy bound on the powered dyadic block. -/
theorem huxley_display44_energy901 (U a : ℕ) (ha : 0 < a) (Y : ℝ) (c : ℕ → ℂ)
    (hc : ∀ m ∈ Finset.Ioc (U ^ a) ((2 * U) ^ a),
      ‖c m‖ ≤ (divisorCount (2 * a) m : ℝ) * Real.exp (-((a : ℝ) * U) / Y)) :
    (∑ m ∈ Finset.Ioc (U ^ a) ((2 * U) ^ a), ‖c m‖ ^ 2) ≤
      Real.exp (-(2 * (a : ℝ) * U) / Y) * ((2 * U) ^ a : ℕ) *
        (1 + Real.log ((2 * U) ^ a : ℕ)) ^ (4 * a ^ 2 - 1) := by
  let N := (2 * U) ^ a
  let K := Real.exp (-((a : ℝ) * U) / Y)
  have hnat : (2 * a) ^ 2 = 4 * a ^ 2 := by ring
  have ha₁ : 1 ≤ 4 * a ^ 2 := by
    have : 1 ≤ a ^ 2 := one_le_pow₀ (Nat.succ_le_iff.mpr ha)
    omega
  have hfirst := LeanLab.Perelli1996.Divisor103.divisor_first_moment (4 * a ^ 2 - 1) N
  rw [Nat.sub_add_cancel ha₁] at hfirst
  have hsub : Ioc (U ^ a) N ⊆ Ioc 0 N := by
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
    exact Finset.mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hlo, hhi⟩
  have hK : K ^ 2 = Real.exp (-(2 * (a : ℝ) * U) / Y) := by
    dsimp [K]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  calc
    _ ≤ ∑ m ∈ Ioc (U ^ a) N, (divisorCount (2 * a) m : ℝ) ^ 2 * K ^ 2 := by
      apply Finset.sum_le_sum
      intro m hm
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hc m hm) _
    _ = (∑ m ∈ Ioc (U ^ a) N, (divisorCount (2 * a) m : ℝ) ^ 2) * K ^ 2 := by
      rw [Finset.sum_mul]
    _ ≤ (∑ m ∈ Ioc 0 N, (divisorCount (4 * a ^ 2) m : ℝ)) * K ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
      apply Finset.sum_le_sum
      intro m _
      rw [← hnat]
      exact_mod_cast LeanLab.Perelli1996.Divisor103.divisorCount_sq_le (2 * a) m
    _ ≤ ((N : ℝ) * (1 + Real.log N) ^ (4 * a ^ 2 - 1)) * K ^ 2 :=
      mul_le_mul_of_nonneg_right hfirst (sq_nonneg _)
    _ = _ := by rw [hK]; ring

#print axioms huxley_display43_901
#print axioms huxley_display44_energy901

end LeanLab.LPZ2007

namespace LeanLab.LPZ2007

open Finset
open scoped ArithmeticFunction.Moebius LSeries.notation

/-- Huxley 1972 page 167, display 4.1. The smoothed block raised to a positive
power is the Dirichlet polynomial of its convolution coefficients. -/
theorem huxley_display41_convolution901 (X U a : ℕ) (ha : 0 < a) (Y : ℝ) (s : ℂ) :
    let b (n : ℕ) : ℂ := ∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)
    let f : ArithmeticFunction ℂ :=
      ⟨fun n => if U < n ∧ n ≤ 2 * U then
        b n * (Real.exp (-(n : ℝ) / Y) : ℂ) else 0, by simp⟩
    (∑ n ∈ Ioc U (2 * U), b n * (Real.exp (-(n : ℝ) / Y) : ℂ) * (n : ℂ) ^ (-s)) ^ a =
      ∑ m ∈ Ioc (U ^ a) ((2 * U) ^ a), (f ^ a) m * (m : ℂ) ^ (-s) := by
  intro b f
  have hf (n : ℕ) (hn : n ∉ Ioc U (2 * U)) : f n = 0 := by
    exact ite_eq_right (fun h => hn (mem_Ioc.mpr h))
  have hf_support (n : ℕ) (hn : f n ≠ 0) : U < n ∧ n ≤ 2 * U := by
    by_contra h
    exact hn (hf n fun hn' => h (mem_Ioc.mp hn'))
  have hp (j n : ℕ) (hn : n ∉ Icc ((U + 1) ^ j) ((2 * U) ^ j)) : (f ^ j) n = 0 := by
    induction j generalizing n with
    | zero =>
        have h : n ≠ 1 := fun he => hn (by simp [he])
        simp [h]
    | succ j ih =>
        rw [pow_succ, ArithmeticFunction.mul_apply]
        apply Finset.sum_eq_zero
        intro p hpn
        by_contra hprod
        obtain ⟨hl₀, hr₀⟩ := mul_ne_zero_iff.mp hprod
        have hl : p.1 ∈ Icc ((U + 1) ^ j) ((2 * U) ^ j) :=
          not_not.mp (fun hh => hl₀ (ih p.1 hh))
        obtain ⟨hl₁, hl₂⟩ := mem_Icc.mp hl
        obtain ⟨hr₁, hr₂⟩ := hf_support p.2 hr₀
        have he := (Nat.mem_divisorsAntidiagonal.mp hpn).1
        apply hn
        rw [← he, pow_succ, pow_succ]
        exact mem_Icc.mpr
          ⟨Nat.mul_le_mul hl₁ (Nat.succ_le_of_lt hr₁), Nat.mul_le_mul hl₂ hr₂⟩
  have hfp (n : ℕ) (hn : n ∉ Ioc (U ^ a) ((2 * U) ^ a)) : (f ^ a) n = 0 := by
    apply hp
    intro hm
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hm
    exact hn (mem_Ioc.mpr ⟨(Nat.pow_lt_pow_left (Nat.lt_succ_self U) ha.ne').trans_le hlo, hhi⟩)
  have hdenote (g : ArithmeticFunction ℂ) (I : Finset ℕ)
      (hg : ∀ n ∉ I, g n = 0) (hI : ∀ n ∈ I, n ≠ 0) :
      LSeries ↗g s = ∑ n ∈ I, g n * (n : ℂ) ^ (-s) := by
    have hz (n : ℕ) (hn : n ∉ I) : LSeries.term ↗g s n = 0 := by
      by_cases h0 : n = 0
      · simp [h0]
      rw [LSeries.term_of_ne_zero h0, hg n hn, zero_div]
    unfold LSeries
    rw [tsum_eq_sum hz]
    apply Finset.sum_congr rfl
    intro n hn
    rw [LSeries.term_of_ne_zero (hI n hn), Complex.cpow_neg, div_eq_mul_inv]
  have hsum (j : ℕ) : LSeriesSummable ↗(f ^ j) s := by
    apply summable_of_ne_finset_zero (s := Icc ((U + 1) ^ j) ((2 * U) ^ j))
    intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    rw [LSeries.term_of_ne_zero hn0, hp j n hn, zero_div]
  have hsumf : LSeriesSummable ↗f s := by simpa using hsum 1
  have hpow : ∀ j : ℕ, LSeries ↗(f ^ j) s = (LSeries ↗f s) ^ j := by
    intro j
    induction j with
    | zero =>
        have hone : ↗(1 : ArithmeticFunction ℂ) = LSeries.delta := by
          funext n
          simp [LSeries.delta, ArithmeticFunction.one_apply]
        rw [pow_zero, pow_zero, hone, LSeries_delta]
        rfl
    | succ j ih =>
        rw [pow_succ f, pow_succ, ArithmeticFunction.LSeries_mul' (hsum j) hsumf, ih]
  rw [← hdenote (f ^ a) _ hfp (fun n hn => Nat.ne_of_gt ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1)),
    hpow, hdenote f _ hf (fun n hn => Nat.ne_of_gt ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1))]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [show f n = b n * (Real.exp (-(n : ℝ) / Y) : ℂ) from ite_eq_left (mem_Ioc.mp hn)]

#print axioms huxley_display41_convolution901

end LeanLab.LPZ2007
