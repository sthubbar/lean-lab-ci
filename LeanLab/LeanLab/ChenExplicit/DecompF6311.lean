/-
AI wrote the Lean code. Task FREE-nv-11 task6311, model nvidia/mistralai/mistral-large-4-1t-a52b.
SPLIT of `Split1552bL72.small_cond_prime_sum` from Decomp1552bSplitL72.lean.
The target theorem states: for even N above exp exp 36 there is an admissible q₁ such that
for all Y, Z in the Lemma 7.2 range and every nonprincipal primitive character χ of conductor
r < log^10 Y with q₁ not dividing r, the twisted prime sum over [Z, Y) is at most
exp(-147) Y / log^16 Y. The proof splits into two steps: the choice of q₁ (always q₁ = 0,
admissible) and the Siegel-Walfisz type bound for the prime sum. Chen's theorem is known;
binary Goldbach is OPEN.
-/
import LeanLab.ChenExplicit.Decomp1552bSplitL72

open Finset Real
open scoped Classical

noncomputable section
namespace LeanLab.ChenExplicit.Split1552bL72
open D1552 Decomp324

/-- LEAF: Step 1 of the split, existence of an admissible exceptional prime.
For every N, q₁ = 0 is admissible since Adm N 0 holds by adm_zero.
This is the trivial choice that makes the conductor restriction ¬ q₁ ∣ r vacuous. -/
theorem exists_adm_q1_F6311 (N : ℕ) : ∃ q₁ : ℕ, Adm N q₁ := by
  exact ⟨0, adm_zero N⟩

/-- LEAF: Step 2 of the split, the Siegel-Walfisz type bound for one primitive character.
Given an admissible q₁ and the range conditions on Y, Z, for every nonprincipal primitive
character χ of conductor r < log^10 Y with q₁ ∤ r, the twisted prime sum over primes
in [Z, Y) is at most exp(-147) Y / log^16 Y. This is the core analytic estimate from the
explicit zero-free region with at most one exceptional modulus. Class HARD. -/
theorem prime_sum_bound_F6311 (N : ℕ) (hE : Even N) (hN : exp (exp 36) < N) (q₁ : ℕ)
    (Y Z : ℝ) (hY : z8 N < Y) (hYupper : Y ≤ 2 * N) (hZ : z8 N ≤ Z)
    (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (hχprim : χ.IsPrimitive) (hχne : χ ≠ 1)
    (hr : (r : ℝ) < log Y ^ 10) (hq : ¬ q₁ ∣ r) :
    ‖∑ p ∈ primesIco Z Y, χ (p : ZMod r)‖ ≤ exp (-147) * Y / log Y ^ 16 := by
  sorry

/-- Assembly theorem: exact statement of `small_cond_prime_sum` from Decomp1552bSplitL72.lean,
proved from the two LEAF lemmas above with no sorry. -/
theorem small_cond_prime_sum_F6311 (N : ℕ) (hE : Even N) (hN : exp (exp 36) < N) :
    ∃ q₁ : ℕ, Adm N q₁ ∧
      ∀ (Y Z : ℝ), z8 N < Y → Y ≤ 2 * N → z8 N ≤ Z →
        ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → χ ≠ 1 →
          (r : ℝ) < log Y ^ 10 → ¬ q₁ ∣ r →
          ‖∑ p ∈ primesIco Z Y, χ (p : ZMod r)‖ ≤ exp (-147) * Y / log Y ^ 16 := by
  obtain ⟨q₁, hq⟩ := exists_adm_q1_F6311 N
  refine ⟨q₁, hq, ?_⟩
  intro Y Z hY hYupper hZ r _ χ hχprim hχne hr hq'
  exact prime_sum_bound_F6311 N hE hN q₁ Y Z hY hYupper hZ r χ hχprim hχne hr hq'

end LeanLab.ChenExplicit.Split1552bL72
