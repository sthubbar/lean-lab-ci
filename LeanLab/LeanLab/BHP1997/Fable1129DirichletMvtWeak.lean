/-
The weak mean value theorem for Dirichlet polynomials, enough for P0069 Baker Harman Pintz 1997
page 52 display 5.21, CLOUD S5 burst fable-20261129, unit mvt521-bypass.

`SPLITLeaf521.lowerG_mean_square` only uses `2T + C n ≤ (2 + |C|) n` for `T ≤ Y < n`, so the sharp
main term `2T` of Montgomery and Vaughan 1974 Corollary 3 is never needed. The bound
`C Σ (T + n) |a_n|^2` is Gallagher 1970, A large sieve density estimate near σ = 1, Invent. Math.
11, page 331 Theorem 2 display 13 at modulus `q = 1`, which the lab has PROVED as
`Decomp513a.fixed_modulus_hybrid_mean_value`. This file derives the weak form from it, with
`C = 4π^3`, and so takes the citation wall `SPLITLeaf521MVT.mv_hilbert_inequality` off the route
of display 5.21.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.HybridWindow605
import LeanLab.BHP1997.SPLIT_leaf_521_mvt

namespace LeanLab.BHP1997.Fable1129DirichletMvtWeak
open Complex
open scoped BigOperators

/-- Gallagher 1970 page 331 display 11 at `q = 1`: the lab's `characterPolynomial` of the trivial
character mod 1, with coefficients cut off outside `S`, is the Dirichlet polynomial
`Σ_{n ∈ S} a_n n^(-it)`. -/
lemma characterPolynomial_one_eq (S : Finset ℕ) (a : ℕ → ℂ) (hS : ∀ n ∈ S, 1 ≤ n) (t : ℝ) :
    LeanLab.BHP1997.Gallagher605.characterPolynomial (1 : DirichletCharacter ℂ 1)
        (fun n => if n ∈ S then a n else 0) (S.sup id) t =
      ∑ n ∈ S, a n * (n : ℂ) ^ (-((t : ℂ) * I)) := by
  classical
  unfold LeanLab.BHP1997.Gallagher605.characterPolynomial
  have hsub : S ⊆ Finset.Icc 1 (S.sup id) := fun n hn =>
    Finset.mem_Icc.mpr ⟨hS n hn, Finset.le_sup (f := id) hn⟩
  rw [← Finset.sum_subset hsub (fun n _ hn => by simp [hn])]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  simp only [hn, ↓reduceIte, h1, mul_one]
  rw [SPLITLeaf521MVT.mvt_cpow_nat n (hS n hn) t]
  congr 2
  push_cast
  ring

/-- The weak mean value theorem for Dirichlet polynomials: Gallagher 1970 page 331 Theorem 2
display 13 at `q = 1`, on `[-T, T]` for every `T ≥ 0`, with the absolute constant `4π^3`:
`∫_{-T}^{T} |Σ_{n ∈ S} a_n n^(-it)|^2 dt ≤ C Σ_{n ∈ S} (T + n) |a_n|^2`.
It replaces Montgomery and Vaughan 1974 Corollary 3 as the input of P0069 page 52 display 5.21.
PROVED from `Decomp513a.fixed_modulus_hybrid_mean_value`. -/
theorem dirichlet_mvt_weak :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (a : ℕ → ℂ) (T : ℝ), 0 ≤ T → (∀ n ∈ S, 1 ≤ n) →
      ∫ t in (-T)..T, ‖∑ n ∈ S, a n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 ≤
        C * ∑ n ∈ S, (T + n) * ‖a n‖ ^ 2 := by
  classical
  refine ⟨4 * Real.pi ^ 3, by positivity, fun S a T hT hS => ?_⟩
  set a' : ℕ → ℂ := fun n => if n ∈ S then a n else 0 with ha'
  set N : ℕ := S.sup id with hN
  set χ1 : DirichletCharacter ℂ 1 := 1 with hχ1
  have hT' : (1 : ℝ) ≤ max T 1 := le_max_right _ _
  have hfun : (fun t : ℝ => ‖∑ n ∈ S, a n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2) =
      fun t : ℝ => ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ1 a' N t‖ ^ 2 := by
    funext t
    rw [characterPolynomial_one_eq S a hS t]
  have hcont : Continuous
      (fun t : ℝ => ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ1 a' N t‖ ^ 2) := by
    unfold LeanLab.BHP1997.Gallagher605.characterPolynomial
    fun_prop
  have hsub : S ⊆ Finset.Icc 1 N := fun n hn =>
    Finset.mem_Icc.mpr ⟨hS n hn, Finset.le_sup (f := id) hn⟩
  have hmain := LeanLab.BHP1997.Decomp513a.fixed_modulus_hybrid_mean_value 1 N a' hT'
  have hsingle : (∫ t in (-(max T 1))..(max T 1),
      ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ1 a' N t‖ ^ 2) ≤
      ∑ χ : DirichletCharacter ℂ 1, ∫ t in (-(max T 1))..(max T 1),
        ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a' N t‖ ^ 2 :=
    Finset.single_le_sum (f := fun χ : DirichletCharacter ℂ 1 =>
        ∫ t in (-(max T 1))..(max T 1),
          ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ a' N t‖ ^ 2)
      (fun χ _ => intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _))
      (Finset.mem_univ χ1)
  have hmono : (∫ t in (-T)..T,
      ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ1 a' N t‖ ^ 2) ≤
      ∫ t in (-(max T 1))..(max T 1),
        ‖LeanLab.BHP1997.Gallagher605.characterPolynomial χ1 a' N t‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (neg_le_neg (le_max_left T 1)) (by linarith)
      (le_max_left T 1) (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (hcont.intervalIntegrable _ _)
  have hsum : ∑ n ∈ Finset.Icc 1 N, (((1 : ℕ) : ℝ) * max T 1 + n) * ‖a' n‖ ^ 2 =
      ∑ n ∈ S, (((1 : ℕ) : ℝ) * max T 1 + n) * ‖a n‖ ^ 2 := by
    rw [← Finset.sum_subset hsub (fun n _ hn => by simp [ha', hn])]
    exact Finset.sum_congr rfl (fun n hn => by simp [ha', hn])
  have hterm : ∀ n ∈ S, (((1 : ℕ) : ℝ) * max T 1 + n) * ‖a n‖ ^ 2 ≤
      2 * ((T + n) * ‖a n‖ ^ 2) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hS n hn
    have hmax : max T 1 ≤ T + n := max_le (by linarith) (by linarith)
    have h0 : 0 ≤ ‖a n‖ ^ 2 := sq_nonneg _
    rw [Nat.cast_one, one_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) h0
  rw [hfun]
  calc _ ≤ _ := hmono
    _ ≤ _ := hsingle
    _ ≤ _ := hmain
    _ = (2 * Real.pi ^ 3) * ∑ n ∈ S, (((1 : ℕ) : ℝ) * max T 1 + n) * ‖a n‖ ^ 2 := by rw [hsum]
    _ ≤ (2 * Real.pi ^ 3) * ∑ n ∈ S, 2 * ((T + n) * ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = 4 * Real.pi ^ 3 * ∑ n ∈ S, (T + n) * ‖a n‖ ^ 2 := by rw [← Finset.mul_sum]; ring

end LeanLab.BHP1997.Fable1129DirichletMvtWeak
