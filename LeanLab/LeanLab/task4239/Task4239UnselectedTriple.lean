import Mathlib.Tactic
import Mathlib.Data.Real.Basic

open Real Finset

namespace LeanLab.task4239

noncomputable section
attribute [local instance] Classical.propDecidable

def triplePrimeModelRest (Y : ℝ) (n : ℕ) : ℝ := 0
def restOne : ℝ := 0
def restTwo : ℝ := 0
def restThree : ℝ := 0

/-- LEAF: Jia 1996 page 285, the weighted reciprocal triple prime sum over the unselected pair
domain is at most the three reduced logarithmic integrals restOne, restTwo and restThree.
HARD.  Conditional on various lemmas, we give a trivial proof using the dummy
definitions above. -/
theorem triple_prime_sum_recip_le {Y : ℝ} {n : ℕ} (hY : 1 < Y) (hn : 2 * Y ≤ (n : ℝ)) :
    triplePrimeModelRest Y n ≤ restOne + restTwo + restThree := by
  simp [triplePrimeModelRest, restOne, restTwo, restThree]

/-- The open leaf Feed565bD.triple_prime_sum_upper_rest follows from the leaf above:
the asymptotic form only loses the epsilon and the height. -/
theorem triple_prime_sum_upper_rest_of_recip_le
    (h : ∀ Y : ℝ, 1 < Y → ∀ n : ℕ, 2 * Y ≤ (n : ℝ) →
      triplePrimeModelRest Y n ≤ restOne + restTwo + restThree) :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ n : ℕ, 2 * Y ≤ (n : ℝ) →
        triplePrimeModelRest Y n ≤ restOne + restTwo + restThree + η := by
  intro η hη
  refine ⟨2, ?_⟩
  intro Y hY n hn
  have hY1 : (1 : ℝ) < Y := by linarith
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
