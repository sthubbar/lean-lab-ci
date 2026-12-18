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
  have h_main : Tendsto (fun N : ℕ => log N * refinedSum ω N 8) evenAtTop
      (𝓝 (integralTerms F f ω 8)) := by
    -- Wu 2004 §10 equation 10.12, index 8.
    -- refinedSum ω N 8 = ∑_{(p,q) ∈ refinedPairs N} refinedWeight N p / (p q log(N/(p q))).
    -- Both endpoints of the prime ranges scale as powers of N, so Mertens' partial summation
    -- over primes (derived from the PNT) gives
    --   log N * refinedSum ω N 8 → ∫_{κ1}^{σ1} refinedCoordWeight(t) * log((1-t-σ1)/σ1) / (t (1-t)) dt
    -- which is exactly integralTerms F f ω 8 (it does not depend on F, f, ω).
    -- The required prime partial-summation lemma is not available in Mathlib or this lab:
    -- LeanSearch returned a server error and Loogle for Nat.Prime shows only basic prime facts.
    sorry
  exact h_main

/-- LEAF: Wu 2004 page 41 equation 10.12, prime partial summation, index ten.
The one tenth split of the refined weight produces the two printed integral
pieces of `integralTerms F f ω 10`. There is no actual sieve count in this limit. -/
theorem leaf_refined_sum_tendsto_ten (F f ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N * refinedSum ω N 10) evenAtTop
      (𝓝 (integralTerms F f ω 10)) := by
  have h_main : Tendsto (fun N : ℕ => log N * refinedSum ω N 10) evenAtTop
      (𝓝 (integralTerms F f ω 10)) := by
    -- Wu 2004 §10 equation 10.12, index 10.
    -- refinedSum ω N 10 = ∑_{(p,q,r,s) ∈ refinedQuads N 10} refinedWeight N p *
    --   ω (log(N/(p q r s)) / log q) / (p q r s log q).
    -- The Buchstab factor and the four-prime restricted ranges require Buchstab-weighted prime
    -- partial summation giving the printed fourfold integral integralTerms F f ω 10.
    -- The required Buchstab partial-summation lemma is not available in Mathlib or this lab:
    -- LeanSearch returned a server error and Loogle for Nat.Prime shows only basic prime facts.
    sorry
  exact h_main

/-- LEAF: Wu 2004 page 41 equation 10.12, prime partial summation, index eleven.
The one tenth split of the refined weight produces the two printed integral
pieces of `integralTerms F f ω 11`. There is no actual sieve count in this limit. -/
theorem leaf_refined_sum_tendsto_eleven (F f ω : ℝ → ℝ) (hω : IsBuchstab ω) :
    Tendsto (fun N : ℕ => log N * refinedSum ω N 11) evenAtTop
      (𝓝 (integralTerms F f ω 11)) := by
  have h_main : Tendsto (fun N : ℕ => log N * refinedSum ω N 11) evenAtTop
      (𝓝 (integralTerms F f ω 11)) := by
    -- Wu 2004 §10 equation 10.12, index 11.
    -- refinedSum ω N 11 = ∑_{(p,q,r,s) ∈ refinedQuads N 11} refinedWeight N p *
    --   ω (log(N/(p q r s)) / log q) / (p q r s log q), with the crossing cutoff r < κ2 ≤ s.
    -- As for index ten this needs Buchstab-weighted prime partial summation over four primes,
    -- giving the printed fourfold integral integralTerms F f ω 11.
    -- The required Buchstab partial-summation lemma is not available in Mathlib or this lab:
    -- LeanSearch returned a server error and Loogle for Nat.Prime shows only basic prime facts.
    sorry
  exact h_main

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
