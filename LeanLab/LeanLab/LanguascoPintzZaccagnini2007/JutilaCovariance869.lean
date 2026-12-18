import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Ring

/-!
Jutila 1977 pages 53 and 54, display 3.7.
The finite square form is dominated by the real part of its full pair expansion.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Complex
open scoped ComplexConjugate

/-- Extending the coefficient range in display 3.7 enlarges the square
form. Pairwise summability justifies the expansion of its infinite sum. -/
theorem jutila_covariance_extension869 {ι : Type*} (S : Finset ι) (I : Finset ℕ)
    (b : ℕ → ℝ) (v : ι → ℕ → ℂ) (hb : ∀ n, 0 ≤ b n)
    (hs : ∀ j ∈ S, ∀ k ∈ S,
      Summable fun n => (b n : ℂ) * (v j n * conj (v k n))) :
    (∑ n ∈ I, b n * ‖∑ j ∈ S, v j n‖ ^ 2) ≤
      (∑ j ∈ S, ∑ k ∈ S, ∑' n, (b n : ℂ) * (v j n * conj (v k n))).re := by
  let F (n : ℕ) : ℂ := ∑ j ∈ S, ∑ k ∈ S, (b n : ℂ) * (v j n * conj (v k n))
  have hF : Summable F := summable_sum fun j hj => summable_sum fun k hk => hs j hj k hk
  have hterm (n : ℕ) : F n = ((b n * ‖∑ j ∈ S, v j n‖ ^ 2 : ℝ) : ℂ) := by
    calc
      F n = (b n : ℂ) * ((∑ j ∈ S, v j n) * (∑ k ∈ S, conj (v k n))) := by
        simp only [F, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm
      _ = _ := by rw [← map_sum, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  have hRe (n : ℕ) : (F n).re = b n * ‖∑ j ∈ S, v j n‖ ^ 2 := by
    rw [hterm, Complex.ofReal_re]
  have hsum : Summable (fun n => b n * ‖∑ j ∈ S, v j n‖ ^ 2) := by
    simpa only [Complex.reCLM_apply, hRe] using Complex.reCLM.summable hF
  have hfull : (∑' n, F n) = ∑ j ∈ S, ∑ k ∈ S,
      ∑' n, (b n : ℂ) * (v j n * conj (v k n)) := by
    dsimp only [F]
    rw [Summable.tsum_finsetSum (fun j hj => summable_sum fun k hk => hs j hj k hk)]
    exact sum_congr rfl fun j hj => Summable.tsum_finsetSum fun k hk => hs j hj k hk
  rw [← hfull, Complex.re_tsum hF]
  simp_rw [hRe]
  exact hsum.sum_le_tsum I (fun n _ => mul_nonneg (hb n) (sq_nonneg _))

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_covariance_extension869
