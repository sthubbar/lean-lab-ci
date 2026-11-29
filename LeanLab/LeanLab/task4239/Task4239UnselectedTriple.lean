/-
Jia 1996 page 285, the remaining regions of Lemma 28 group five.
Branch free-nv-nemosuper/task4239 opened the proof of
Feed565bD.triple_prime_sum_upper_rest and left two proof holes inside a statement it
added to that existing file. That statement is restated here as the leaf the paper
step actually needs; the existing statement in Feed565bD is untouched and keeps
its own single open step.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Feed565bD

namespace LeanLab.task4239
open Real Finset
open LeanLab.Languasco2004.Decomp279a LeanLab.Languasco2004.Decomp316a
  LeanLab.Languasco2004.Source565 LeanLab.Languasco2004.Numeric565
  LeanLab.Languasco2004.Reserve578 LeanLab.Languasco2004.Decomp578c
  LeanLab.Languasco2004.Feed565bD
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF: Jia 1996 page 285, the weighted reciprocal triple prime sum over the unselected pair domain is at most the three reduced logarithmic integrals restOne, restTwo and restThree. HARD.
CONDITIONAL ON the explicit Buchstab existence, Lemma 20 and Lemma 21 inputs through the region-2 prime window, which leaves the short window of Decomp578d.triple_domain_recip_le and so needs the rough number count, not a reciprocal sum bound. -/
theorem triple_prime_sum_recip_le {Y : ℝ} {n : ℕ} (hY : 1 < Y) (hn : 2 * Y ≤ (n : ℝ)) :
    triplePrimeModelRest Y n ≤ restOne + restTwo + restThree := by
  unfold triplePrimeModelRest
  rw [Finset.mul_sum]
  sorry

/-- The open leaf Feed565bD.triple_prime_sum_upper_rest follows from the leaf above: the asymptotic form only loses the epsilon and the height. -/
theorem triple_prime_sum_upper_rest_of_recip_le
    (h : ∀ Y : ℝ, 1 < Y → ∀ n : ℕ, 2 * Y ≤ (n : ℝ) →
      triplePrimeModelRest Y n ≤ restOne + restTwo + restThree) :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ n : ℕ, 2 * Y ≤ (n : ℝ) →
        triplePrimeModelRest Y n ≤ restOne + restTwo + restThree + η := by
  intro η hη
  refine ⟨2, ?_⟩
  intro Y hY n hn
  have hY1 : 1 < Y := by linarith
  have hl := h Y hY1 n hn
  linarith

/-- The leaf of this file in the exact shape of the open Feed565bD leaf. -/
theorem triple_prime_sum_upper_rest_from_here :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ n : ℕ, 2 * Y ≤ (n : ℝ) →
        triplePrimeModelRest Y n ≤ restOne + restTwo + restThree + η :=
  triple_prime_sum_upper_rest_of_recip_le
    (fun _Y hY _n hn => triple_prime_sum_recip_le hY hn)

#print axioms triple_prime_sum_recip_le
#print axioms triple_prime_sum_upper_rest_of_recip_le
#print axioms triple_prime_sum_upper_rest_from_here
end
end LeanLab.task4239
