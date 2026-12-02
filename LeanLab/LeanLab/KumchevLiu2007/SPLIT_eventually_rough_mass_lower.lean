/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.SPLIT_dyadic_primes_le_rough_mass
import LeanLab.Languasco2004.Decomp588e

open Filter Real Finset
namespace LeanLab.KumchevLiu2007.Task768
open Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF. Class EASY. P0088 page 8 display 34 and page 15 before display
52. The dyadic prime number theorem gives a lower bound for the rough mass
on the square window of twice N squared. It is uniform for every cutoff at
most N. -/
theorem eventually_rough_mass_lower :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℝ, z ≤ N →
      (N : ℝ) / (2 * Real.log N) ≤
        ∑ m ∈ squareWindow ((2 * (N : ℝ)) ^ 2), ‖roughWeight z m‖ ^ 2 := by
  obtain ⟨T, _, hT⟩ := LeanLab.Languasco2004.Decomp588e.dyadic_prime_number_theorem
    (1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)] with N hN hNT
  intro z hz
  have h := (abs_le.mp (hT N hNT)).1
  have he : (2 : ℝ) * N = ((2 * N : ℕ) : ℝ) := by push_cast; ring
  rw [he, Nat.floor_natCast, Nat.floor_natCast] at h
  calc
    _ = (N : ℝ) / log N / 2 := by ring
    _ ≤ (((Ioc N (2 * N)).filter Nat.Prime).card : ℝ) := by linarith
    _ ≤ _ := dyadic_primes_le_rough_mass hN hz

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.eventually_rough_mass_lower
