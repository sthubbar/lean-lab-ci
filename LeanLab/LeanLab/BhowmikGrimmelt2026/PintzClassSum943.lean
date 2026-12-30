/-
Finite class decomposition in Section 6.2, display 6.12 of P0029.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic

namespace LeanLab.BhowmikGrimmelt2026

/-- Section 6.2, page 25, display 6.12. Grouping the allowed zero pairs by class
bounds their weighted sum by the sum of squared class masses. The allowed pairs
must belong to the same class. -/
theorem pintz_zero_class_sum_bound943 {ι κ : Type*} [DecidableEq κ]
    (zeros : Finset ι) (label : ι → κ) (allowed : ι → ι → Prop) [DecidableRel allowed]
    (δ : ι → ℝ) {q : ℝ} (hq : 0 < q) (ϑ : ℝ)
    (hclass : ∀ i ∈ zeros, ∀ j ∈ zeros, allowed i j → label i = label j) :
    (∑ i ∈ zeros, ∑ j ∈ zeros.filter (allowed i),
      q ^ (-(1 / ϑ) * (δ i + δ j))) ≤
        ∑ c ∈ zeros.image label,
          (∑ i ∈ zeros.filter (fun i => label i = c), q ^ (-(1 / ϑ) * δ i)) ^ 2 := by
  let w (i : ι) := q ^ (-(1 / ϑ) * δ i)
  have hw (i : ι) : 0 ≤ w i := Real.rpow_nonneg hq.le _
  calc
    _ ≤ ∑ i ∈ zeros, ∑ j ∈ zeros.filter (fun j => label j = label i), w i * w j := by
      apply Finset.sum_le_sum
      intro i hi
      simp_rw [mul_add, Real.rpow_add hq]
      change (∑ j ∈ zeros.filter (allowed i), w i * w j) ≤ _
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => mul_nonneg (hw i) (hw j))
      intro j hj
      obtain ⟨hj, haj⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj, (hclass i hi j hj haj).symm⟩
    _ = ∑ c ∈ zeros.image label, ∑ i ∈ zeros.filter (fun i => label i = c),
        ∑ j ∈ zeros.filter (fun j => label j = label i), w i * w j := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem label hi) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      change _ = (∑ i ∈ zeros.filter (fun i => label i = c), w i) ^ 2
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2, Finset.mul_sum]

/-- Page 24 after display 6.11. The quotient character of two equivalent characters
has conductor dividing the factorial of the common bound on consecutive conductors. -/
theorem pintz_conductor_chain_dvd943 {q : ℕ} [NeZero q] (K : ℕ)
    {χ ψ : DirichletCharacter ℂ q}
    (hchain : Relation.EqvGen
      (fun α β : DirichletCharacter ℂ q => (α * β⁻¹).conductor ≤ K) χ ψ) :
    (χ * ψ⁻¹).conductor ∣ K.factorial := by
  induction hchain with
  | rel α β h =>
    exact Nat.dvd_factorial (Nat.pos_of_ne_zero (α * β⁻¹).conductor_ne_zero) h
  | refl α => simp [DirichletCharacter.conductor_one]
  | symm α β _ ih =>
    rw [show β * α⁻¹ = (α * β⁻¹)⁻¹ by group, DirichletCharacter.conductor_inv]
    exact ih
  | trans α β γ _ _ hαβ hβγ =>
    rw [show α * γ⁻¹ = (α * β⁻¹) * (β * γ⁻¹) by group]
    exact (DirichletCharacter.conductor_mul_dvd_lcm_conductor _ _).trans (Nat.lcm_dvd hαβ hβγ)

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.pintz_zero_class_sum_bound943
#print axioms LeanLab.BhowmikGrimmelt2026.pintz_conductor_chain_dvd943
