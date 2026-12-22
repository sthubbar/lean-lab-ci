import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit

/-!
The absolute Gaussian Mellin series on the critical line, from P0014 section 4.
Its two parity classes have rational ratios after bounding the twist coefficient.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.GaussianMajorant715

open Real

/-- Upper bounds for the terms, advanced two powers of the twist at a time. -/
def upperTerm (b : ℚ) : ℕ → ℚ
  | 0 => 4
  | 1 => 4 * b / 3
  | n + 2 => upperTerm b n * (b ^ 2 * (n + 1 / 2) / ((n + 1) * (n + 2)))

/-- The two tails from k and k+1 each cost at most twice their first bound. -/
theorem summable_and_tail (b : ℝ) (B : ℚ) (hb : 0 ≤ b) (hB : b ≤ B) (k : ℕ)
    (hk : 2 * (B : ℝ) ^ 2 ≤ k) :
    let a := fun n : ℕ => b ^ n / (n.factorial : ℝ) *
      ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Gamma ((n : ℝ) / 2 + 1 / 4))
    Summable a ∧ ∑' n, a (n + k) ≤ 2 * ((upperTerm B k : ℝ) + upperTerm B (k + 1)) := by
  intro a
  have ha (n : ℕ) : 0 ≤ a n := by
    dsimp [a]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (Gamma_pos_of_pos (by positivity)).le)
  have hrec (n : ℕ) : a (n + 2) = a n *
      (b ^ 2 * (n + 1 / 2) / ((n + 1) * (n + 2))) := by
    have hg : (n : ℝ) / 2 + 1 / 4 ≠ 0 := by positivity
    simp only [a, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring,
      show ((n : ℝ) + 2) / 2 - 3 / 4 = (n / 2 - 3 / 4) + 1 by ring,
      rpow_add (by norm_num : (0 : ℝ) < 2), rpow_one,
      show ((n : ℝ) + 2) / 2 + 1 / 4 = (n / 2 + 1 / 4) + 1 by ring,
      Gamma_add_one hg, pow_add]
    field_simp
    ring
  have hu (n : ℕ) : a n ≤ upperTerm B n := by
    have hΓ (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) : s * Gamma s ≤ 1 := by
      rw [← Gamma_add_one hs.ne']
      have h := convexOn_Gamma.le_max_of_mem_Icc (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
        (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (show s + 1 ∈ Set.Icc 1 2 by constructor <;> linarith)
      simpa only [Gamma_one, Gamma_two, max_self] using h
    induction n using Nat.twoStepInduction with
    | zero =>
      norm_num [a, upperTerm]
      have hpow := rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 2) (by norm_num : -(3/4:ℝ) ≤ 0)
      have hg := hΓ (1/4) (by norm_num) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right hpow (Gamma_pos_of_pos (by norm_num : 0 < (1/4:ℝ))).le]
    | one =>
      norm_num [a, upperTerm]
      have hpow := rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 2) (by norm_num : -(1/4:ℝ) ≤ 0)
      have hg := hΓ (3/4) (by norm_num) (by norm_num)
      have hprod := mul_le_mul_of_nonneg_right hpow (Gamma_pos_of_pos (by norm_num : 0 < (3/4:ℝ))).le
      nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (2:ℝ)^(-(1/4:ℝ)) * Gamma (3/4) ≤ 4/3) hb]
    | more n ih _ =>
      rw [hrec, upperTerm]
      push_cast
      apply mul_le_mul ih _ (by positivity) ((ha n).trans ih)
      gcongr
  have hhalf (n : ℕ) (hn : k ≤ n) : a (n + 2) ≤ a n / 2 := by
    have hn' : (k : ℝ) ≤ n := by exact_mod_cast hn
    have hb2 : b ^ 2 ≤ (B : ℝ) ^ 2 := by gcongr
    rw [hrec, div_eq_mul_inv (a n)]
    apply mul_le_mul_of_nonneg_left _ (ha n)
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) + 1 / 2 by positivity)
      (show 0 ≤ (n : ℝ) - 2*b^2 by linarith), (show 0 ≤ (n:ℝ) by positivity)]
  have parity (j : ℕ) : Summable (fun i : ℕ => a (2*i+j+k)) ∧
      ∑' i : ℕ, a (2*i+j+k) ≤ 2 * a (j+k) := by
    have hbound (i : ℕ) : a (2*i+j+k) ≤ a (j+k) * (1/2:ℝ)^i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [show 2*(i+1)+j+k = (2*i+j+k)+2 by omega, pow_succ]
        linarith only [hhalf (2*i+j+k) (by omega), ih]
    have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (a (j+k))
    have hp := Summable.of_nonneg_of_le (fun i => ha _) hbound hs
    refine ⟨hp, (hp.tsum_le_tsum hbound hs).trans_eq ?_⟩
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have he := parity 0
  simp only [Nat.add_zero, Nat.zero_add] at he
  have ho := parity 1
  have hs : Summable (fun n => a (n+k)) := he.1.even_add_odd ho.1
  refine ⟨(summable_nat_add_iff k).mp hs, ?_⟩
  rw [← tsum_even_add_odd (f := fun n => a (n+k)) he.1 ho.1]
  have hh := ho.2
  rw [Nat.add_comm 1 k] at hh
  linarith [he.2, hu k, hu (k+1)]

end LeanLab.HelfgottMajor.GaussianMajorant715
