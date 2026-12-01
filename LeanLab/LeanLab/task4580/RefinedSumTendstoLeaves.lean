import LeanLab.ChenDoubleSieve.Decomp349c

/-!
Repair of the branch `free-nv-mistral/task4580`.

The branch edited the existing file `LeanLab/LeanLab/ChenDoubleSieve/Decomp349c.lean`
and replaced the `sorry` of `Task349.refined_sum_tendsto` (Wu 2004 page 41
equation 10.12, prime partial summation) with a split into six `sorry`s whose
limits were still metavariables, and the `if` of `refinedSum` was never
discharged, so the file does not elaborate. Main's statement is restored there
and the open step is re-cut here, one leaf per index of equation 10.12, with the
general split lemma the branch did prove kept alongside. Nothing is closed.

AI wrote the Lean code. Binary Goldbach is open.
-/

noncomputable section
open Real Finset Filter Set
open scoped Classical Topology

namespace LeanLab.ChenDoubleSieve.Task4580

open Task275 Task348 Task349
open Wu04Functional (IsBuchstab)

/-- The one tenth split mechanism of Wu 2004 page 41 equation 10.12: a finite
sum splits into the part its predicate selects and the complementary part, and
the two piece limits add. Proved by the branch and kept here. -/
theorem split_tendsto {α : Type*} (s : ℕ → Finset α) (p : ℕ → α → Prop)
    [∀ N, DecidablePred (p N)] (g : ℕ → α → ℝ) (A B : ℝ)
    (hlo : Tendsto (fun N : ℕ => log N * ∑ x ∈ (s N).filter (p N), g N x)
      atTop (𝓝 A))
    (hhi : Tendsto (fun N : ℕ => log N * ∑ x ∈ (s N).filter (fun x => ¬ p N x), g N x)
      atTop (𝓝 B)) :
    Tendsto (fun N : ℕ => log N * ∑ x ∈ s N, g N x) evenAtTop (𝓝 (A + B)) := by
  refine ((hlo.add hhi).mono_left inf_le_left).congr'
    (Eventually.of_forall fun N => ?_)
  rw [← mul_add, sum_filter_add_sum_filter_not]

/-- LEAF: Wu 2004 page 41 equation 10.12, prime partial summation, index eight.
The one tenth split of the refined weight produces the two printed integral
pieces of `integralTerms F f ω 8`. There is no actual sieve count in this limit. -/
theorem leaf_refined_sum_tendsto_eight (F f ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N * refinedSum ω N 8) evenAtTop
      (𝓝 (integralTerms F f ω 8)) := by
  sorry

/-- LEAF: Wu 2004 page 41 equation 10.12, prime partial summation, index ten.
The one tenth split of the refined weight produces the two printed integral
pieces of `integralTerms F f ω 10`. There is no actual sieve count in this limit. -/
theorem leaf_refined_sum_tendsto_ten (F f ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N * refinedSum ω N 10) evenAtTop
      (𝓝 (integralTerms F f ω 10)) := by
  sorry

/-- LEAF: Wu 2004 page 41 equation 10.12, prime partial summation, index eleven.
The one tenth split of the refined weight produces the two printed integral
pieces of `integralTerms F f ω 11`. There is no actual sieve count in this limit. -/
theorem leaf_refined_sum_tendsto_eleven (F f ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N * refinedSum ω N 11) evenAtTop
      (𝓝 (integralTerms F f ω 11)) := by
  sorry

/-- The statement of `Task349.refined_sum_tendsto`, assembled from the three per
index leaves above and carrying their `sorryAx`. -/
theorem refined_sum_tendsto_of_leaves (F f ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    ∀ i : Fin 12, i ∈ ({8, 10, 11} : Finset (Fin 12)) →
      Tendsto (fun N : ℕ => log N * refinedSum ω N i) evenAtTop
        (𝓝 (integralTerms F f ω i)) := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact leaf_refined_sum_tendsto_eight F f ω hω
  · exact leaf_refined_sum_tendsto_ten F f ω hω
  · exact leaf_refined_sum_tendsto_eleven F f ω hω

end LeanLab.ChenDoubleSieve.Task4580
