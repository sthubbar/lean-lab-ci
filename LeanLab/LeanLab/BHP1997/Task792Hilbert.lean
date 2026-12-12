/-
Auxiliary identities and counterexamples for the lab route to P0069 page 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DecompF7577
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace LeanLab.BHP1997.Task792Hilbert

open MeasureTheory Set

/-- Auxiliary identity for the Hilbert inequality route to P0069 page 52 display 5.21. -/
theorem sum_antisymmetrization : type_of% DecompF7577.LEAF_sum_antisymmetrization := by
  classical
  intro S lam x
  let term (r s : ℕ) := x r * (starRingEnd ℂ) (x s) / ((lam r - lam s : ℝ) : ℂ)
  have hdiag (r : ℕ) : term r r = 0 := by simp [term]
  have hfull (r : ℕ) (hr : r ∈ S) : (∑ s ∈ S.erase r, term r s) = ∑ s ∈ S, term r s := by
    rw [← Finset.sum_erase_add S (term r) hr, hdiag r, add_zero]
  have hpart (r : ℕ) : (∑ s ∈ S, term r s) =
      (∑ s ∈ S.filter (fun s => s < r), term r s) +
      (∑ s ∈ S.filter (fun s => r < s), term r s) := by
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rcases lt_trichotomy s r with h | rfl | h
    · simp [h, h.asymm]
    · simp [hdiag]
    · simp [h, h.asymm]
  have hswap : (∑ r ∈ S, ∑ s ∈ S.filter (fun s => r < s), term r s) =
      ∑ r ∈ S, ∑ s ∈ S.filter (fun s => s < r), term s r := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  have hpair (r s : ℕ) : term r s + term s r =
      (x r * (starRingEnd ℂ) (x s) - x s * (starRingEnd ℂ) (x r)) /
      ((lam r - lam s : ℝ) : ℂ) := by
    have hneg : ((lam s - lam r : ℝ) : ℂ) = -((lam r - lam s : ℝ) : ℂ) := by
      push_cast
      ring
    dsimp only [term]
    rw [hneg, div_neg, sub_div]
    exact (sub_eq_add_neg _ _).symm
  change (∑ r ∈ S, ∑ s ∈ S.erase r, term r s) = _
  calc
    _ = ∑ r ∈ S, ∑ s ∈ S, term r s := Finset.sum_congr rfl hfull
    _ = (∑ r ∈ S, ∑ s ∈ S.filter (fun s => s < r), term r s) +
        (∑ r ∈ S, ∑ s ∈ S.filter (fun s => r < s), term r s) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun r _ => hpart r)
    _ = _ := by
      rw [hswap, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun s _ => hpair r s)

/-- Auxiliary integral identity for the Hilbert inequality route to P0069 page 52. -/
theorem reciprocal_integral : type_of% @DecompF7577.LEAF_reciprocal_integral := by
  intro a b hab
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith : -(b - a) < 0)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- A singleton refutes the integrand equality used by the lab Hilbert split.
The route aims at P0069 page 52 display 5.21. -/
theorem integrand_as_imaginary_part_false :
    ¬ (type_of% DecompF7577.LEAF_integrand_as_imaginary_part) := by
  intro h
  have hf := h ({0} : Finset ℕ) (fun _ => 0) (fun _ => 1) 1
  have him := congrArg Complex.im hf
  norm_num [Finset.filter_singleton, Complex.mul_im] at him

/-- A singleton with a positive frequency refutes the integral estimate in the lab
Hilbert split for P0069 page 52 display 5.21. -/
theorem hilbert_integral_bound_false :
    ¬ (type_of% DecompF7577.LEAF_integral_bound) := by
  intro h
  let S : Finset ℕ := {0}
  have hp : ∀ r ∈ S, (0 : ℝ) < 10 := by norm_num
  have hgap : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → (10 : ℝ) ≤ |1 - 1| := by simp [S]
  have hmono : ∀ r s, r ∈ S → s ∈ S → r < s → (1 : ℝ) < 1 := by simp [S]
  have he := h S (fun _ => 1) (fun _ => 10) (fun _ => 1) hp hgap hmono
  simp only [S, Finset.sum_singleton, one_mul, norm_one] at he
  have hnorm (t : ℝ) :
      ‖Complex.exp (-((1 : ℝ) : ℂ) * (t : ℂ))‖ ^ (2 : ℕ) = Real.exp (-(2 : ℝ) * t) := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    simp
  simp_rw [hnorm] at he
  rw [integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (a := -(2 : ℝ)) (by norm_num) (0 : ℝ)] at he
  norm_num at he
  linarith [Real.pi_lt_four]

/-- Reversing the sign in the exponential gives a nonintegrable term in the
lab Hilbert route for P0069 page 52 display 5.21. -/
theorem sum_integral_exchange_false :
    ¬ (type_of% DecompF7577.LEAF_sum_integral_exchange) := by
  intro h
  classical
  let S : Finset ℕ := {0, 1}
  have hmono : ∀ r s, r ∈ S → s ∈ S → r < s → (r : ℝ) < s := by
    intro r s _ _ hlt
    exact_mod_cast hlt
  have he := h S (fun n => (n : ℝ)) (fun n => if n = 0 then 1 else Complex.I) hmono
  have hEq : 2 * Complex.I =
      ∫ t : ℝ in Set.Ici (0 : ℝ), (2 * Complex.I) * Complex.exp (t : ℂ) := by
    simpa [S, Finset.filter_insert, Finset.filter_singleton, sub_neg_eq_add, two_mul]
      using he
  have hg : ¬ IntegrableOn (fun t : ℝ => (2 * Complex.I) * Complex.exp (t : ℂ))
      (Set.Ici (0 : ℝ)) := by
    intro hint
    have hconst : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Set.Ici (0 : ℝ)) := by
      refine hint.norm.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [norm_mul, norm_mul, Complex.norm_exp]
      norm_num
      exact ht
    simp [integrableOn_const_iff, Real.volume_Ici] at hconst
  rw [integral_undef hg] at hEq
  have him := congrArg Complex.im hEq
  norm_num [Complex.mul_im] at him

end LeanLab.BHP1997.Task792Hilbert
