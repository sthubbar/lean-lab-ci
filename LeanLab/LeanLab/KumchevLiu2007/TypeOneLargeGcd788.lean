/-
Liu and Zhan 1997 page 384 after display 19. The large common divisor tail
in the proof of the Type I estimate cited by P0088 page 10 Lemma 3.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.LiuZhanDivisorMoments762
import Mathlib.Analysis.PSeries

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators

/-- Liu and Zhan 1997 page 384, the bound for the divisor sum in the large
common divisor tail of the Type I proof. For each common divisor d, the
product coordinate runs up to N divided by d and the positive difference
runs up to R divided by d. For unit outer weights there is one inverse
square factor in d, and the shifted divisor moment supplies three logarithms. -/
theorem type_one_large_gcd_divisor_tail (D N R : ℕ) (hD : 0 < D) (hDN : D ≤ N)
    (hRN : R ≤ N) :
    (∑ d ∈ Finset.Ioc D N, ∑ r ∈ Finset.Icc 1 (R / d),
      ∑ n ∈ Finset.Icc 1 (N / d), (n.divisors.card : ℝ) * ((n + r).divisors.card : ℝ)) ≤
        2 * (N : ℝ) * R * (1 + Real.log (2 * (N : ℝ))) ^ 3 / D := by
  let K := 1 + Real.log (2 * (N : ℝ))
  have hK : 0 ≤ K := by
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast hD.trans_le hDN
    dsimp only [K]
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (N : ℝ))]
  have hpoint (d : ℕ) (hd : d ∈ Finset.Ioc D N) :
      (∑ r ∈ Finset.Icc 1 (R / d),
        ∑ n ∈ Finset.Icc 1 (N / d), (n.divisors.card : ℝ) * ((n + r).divisors.card : ℝ)) ≤
          (2 * (N : ℝ) * R * K ^ 3) * ((d : ℝ) ^ 2)⁻¹ := by
    obtain ⟨hdD, hdN⟩ := Finset.mem_Ioc.mp hd
    have hdpos : 0 < d := hD.trans hdD
    have hdreal : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hquot (j : ℕ) : ((j / d : ℕ) : ℝ) ≤ (j : ℝ) / d := by
      rw [le_div_iff₀ hdreal]
      exact_mod_cast Nat.div_mul_le_self j d
    have hNd : (1 : ℝ) ≤ (N / d : ℕ) := by
      exact_mod_cast Nat.div_pos hdN hdpos
    have hlog : Real.log (2 * ((N / d : ℕ) : ℝ)) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by linarith) (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.div_le_self N d))
    have hlocal : 0 ≤ 1 + Real.log (2 * ((N / d : ℕ) : ℝ)) := by
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * ((N / d : ℕ) : ℝ))]
    have hmoment (r : ℕ) (hr : r ∈ Finset.Icc 1 (R / d)) :
        (∑ n ∈ Finset.Icc 1 (N / d), (n.divisors.card : ℝ) * ((n + r).divisors.card : ℝ)) ≤
          2 * ((N / d : ℕ) : ℝ) * K ^ 3 := by
      have hrN : r ≤ N / d := (Finset.mem_Icc.mp hr).2.trans (Nat.div_le_div_right hRN)
      have hbound := liu_zhan_shifted_divisor_moment762 1 (N / d) r hrN
      norm_num at hbound
      refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact pow_le_pow_left₀ hlocal (by dsimp [K]; linarith only [hlog]) 3
    calc
      _ ≤ ∑ _r ∈ Finset.Icc 1 (R / d), 2 * ((N / d : ℕ) : ℝ) * K ^ 3 :=
        Finset.sum_le_sum hmoment
      _ = ((R / d : ℕ) : ℝ) * (2 * ((N / d : ℕ) : ℝ) * K ^ 3) := by simp
      _ ≤ (R : ℝ) / d * (2 * ((N : ℝ) / d) * K ^ 3) := by
        gcongr <;> apply hquot
      _ = _ := by field_simp
  calc
    _ ≤ ∑ d ∈ Finset.Ioc D N, (2 * (N : ℝ) * R * K ^ 3) * ((d : ℝ) ^ 2)⁻¹ :=
      Finset.sum_le_sum hpoint
    _ = (2 * (N : ℝ) * R * K ^ 3) * ∑ d ∈ Finset.Ioc D N, ((d : ℝ) ^ 2)⁻¹ :=
      (Finset.mul_sum ..).symm
    _ ≤ (2 * (N : ℝ) * R * K ^ 3) * (D : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left
        ((sum_Ioc_inv_sq_le_sub hD.ne' hDN).trans (sub_le_self _ (by positivity))) (by positivity)
    _ = _ := div_eq_mul_inv _ _ |>.symm

end LeanLab.KumchevLiu2007.BlockSplit628
