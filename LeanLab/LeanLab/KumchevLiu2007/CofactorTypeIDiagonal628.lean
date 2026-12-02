/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeCofactorDyadic628
import LeanLab.KumchevLiu2007.QuadraticEnergy674
import LeanLab.Tolev2009.DivisorMoment

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.1. The type I coefficient after grouping the
products by their value. -/
noncomputable def cofactorTypeIWeight (R : ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R), c m

/-- Liu and Zhan 1997 page 383 before display 17. The length of the overlap
of two square windows after clipping to the integration interval. -/
noncomputable def quadraticOverlap (H a b : ℝ) (m n : ℕ) : ℝ :=
  max 0 (min b (min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2)) -
    max a (max ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) - H))

/-- Liu and Zhan 1997 page 383 before display 17. The terms with distinct
products in the expansion of the short quadratic mean square. -/
noncomputable def quadraticOffDiagonal (S : Finset ℕ) (H α a b : ℝ) (c : ℕ → ℂ) : ℝ :=
  let f (n : ℕ) := c n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  ∑ m ∈ S, ∑ n ∈ S.erase m,
    quadraticOverlap H a b m n * (f m * (starRingEnd ℂ) (f n)).re

/-- Liu and Zhan 1997 page 383 before display 17. The diagonal contributes
at most the window length times the squared product coefficient mass. -/
theorem cofactor_energy_le_offDiagonal (S : Finset ℕ) (H α a b : ℝ) (c : ℕ → ℂ)
    (hab : a ≤ b) (hH : 0 ≤ H) :
    quadraticEnergy S H α a b c ≤
      H * (∑ n ∈ S, ‖c n‖ ^ 2) + quadraticOffDiagonal S H α a b c := by
  let f (n : ℕ) := c n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let term (m n : ℕ) := quadraticOverlap H a b m n * (f m * (starRingEnd ℂ) (f n)).re
  have hsplit (m : ℕ) (hm : m ∈ S) :
      (∑ n ∈ S, term m n) ≤ H * ‖c m‖ ^ 2 + (∑ n ∈ S.erase m, term m n) := by
    have hlength : quadraticOverlap H a b m m ≤ H := by
      unfold quadraticOverlap
      refine (Task674.short_overlap_le_triangle ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) H a b).trans_eq ?_
      simp [hH]
    have hphase : ‖f m‖ = ‖c m‖ := by
      dsimp only [f]
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    have hdiag : term m m ≤ H * ‖c m‖ ^ 2 := by
      simp only [term, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, hphase]
      exact mul_le_mul_of_nonneg_right hlength (sq_nonneg _)
    calc
      _ = (∑ n ∈ S.erase m, term m n) + term m m := (Finset.sum_erase_add S (term m) hm).symm
      _ ≤ _ := by linarith only [hdiag]
  unfold quadraticEnergy
  rw [Task674.short_sum_energy_eq_pairs _ _ _ _ _ hab]
  change (∑ m ∈ S, ∑ n ∈ S, term m n) ≤
    H * (∑ m ∈ S, ‖c m‖ ^ 2) + ∑ m ∈ S, ∑ n ∈ S.erase m, term m n
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum hsplit

/-- Liu and Zhan 1997 page 381 display 10. The fourth divisor moment
up to the square product cap with the common logarithm of x. -/
theorem cofactor_fourth_moment_scale (x : ℝ) (N : ℕ) (hx : 0 < x)
    (hlog : 1 ≤ Real.log x) (hN : (N : ℝ) ≤ 3 * x) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 4) ≤
      (N : ℝ) * (4 * Real.log x) ^ 15 := by
  have hX1 : 1 ≤ x := by
    by_contra! hbad
    linarith [Real.log_neg hx hbad]
  have hL : LeanLab.HeathBrown1985.Hn N ≤ 4 * Real.log x := by
    apply (LeanLab.HeathBrown1985.Hn_le N).trans
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hlogNx : Real.log (N : ℝ) ≤ Real.log (3 * x) := by
      by_cases hN0 : N = 0
      · simp only [hN0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by linarith)
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hN0) hN
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hx.ne'] at hlogNx
    linarith
  exact (LeanLab.Tolev2009.DivisorMoment.fourth_moment N).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (LeanLab.HeathBrown1985.Hn_nonneg _) hL 15) (by positivity))

/-- Liu and Zhan 1997 page 383 before display 17. For the divisor bounded
type I coefficients, the squared product coefficient mass grows at most
as the square root of x times a power of log x. -/
theorem cofactor_typeI_diagonal_mass (x R : ℝ) (hx : 0 < x) (hlog : 1 ≤ Real.log x)
    (c : ℕ → ℂ) (hc : ∀ m : ℕ, ‖c m‖ ≤ (m.divisors.card : ℝ)) :
    (∑ n ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1), ‖cofactorTypeIWeight R c n‖ ^ 2) ≤
      (2 * 4 ^ 15 : ℝ) * Real.sqrt x * Real.log x ^ (15 : ℕ) := by
  let N := ⌊Real.sqrt (3 * x)⌋₊
  have hweight (n : ℕ) : ‖cofactorTypeIWeight R c n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
    let T := n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R)
    have hcard : (T.card : ℝ) ≤ n.divisors.card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hcoeff (m : ℕ) (hm : m ∈ T) : ‖c m‖ ≤ (n.divisors.card : ℝ) := by
      refine (hc m).trans ?_
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd
        (Nat.ne_zero_of_mem_divisors (Finset.mem_filter.mp hm).1)
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1))
    calc
      _ ≤ ∑ m ∈ T, ‖c m‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ T, (n.divisors.card : ℝ) := Finset.sum_le_sum hcoeff
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_two]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hN : (N : ℝ) ≤ 2 * Real.sqrt x := by
    calc
      _ ≤ Real.sqrt (3 * x) := Nat.floor_le (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hX1 : 1 ≤ x := by
    by_contra! hbad
    linarith [Real.log_neg hx hbad]
  have hN' : (N : ℝ) ≤ 3 * x := by
    have hs : Real.sqrt x ≤ x := (Real.sqrt_le_left (by linarith : 0 ≤ x)).2
      (by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hX1)])
    linarith
  change (∑ n ∈ Finset.range (N + 1), ‖cofactorTypeIWeight R c n‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ n ∈ Finset.range (N + 1), (n.divisors.card : ℝ) ^ 4 := by
      apply Finset.sum_le_sum
      intro n _
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hweight n) 2
    _ = ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 4 := by
      have hset : (Finset.range (N + 1)).erase 0 = Finset.Icc 1 N := by
        ext n
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ N)), hset]
      simp
    _ ≤ (N : ℝ) * (4 * Real.log x) ^ 15 := cofactor_fourth_moment_scale x N hx hlog hN'
    _ ≤ (2 * Real.sqrt x) * (4 * Real.log x) ^ 15 := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
