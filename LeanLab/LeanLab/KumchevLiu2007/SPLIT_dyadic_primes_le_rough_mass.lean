/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.Decomp556a

namespace LeanLab.KumchevLiu2007.Task768

open Finset Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF. Class EASY. P0088 page 2 display 5 and page 8 display 34.
At Y equal to the square of twice N every prime in the dyadic interval
from N to twice N contributes one to the squared rough mass for z at
most N. The upper endpoint is composite for N at least two. -/
theorem dyadic_primes_le_rough_mass {N : ℕ} (hN : 2 ≤ N) {z : ℝ} (hz : z ≤ N) :
    (((Ioc N (2 * N)).filter Nat.Prime).card : ℝ) ≤
      ∑ m ∈ squareWindow ((2 * (N : ℝ)) ^ 2), ‖roughWeight z m‖ ^ 2 := by
  let s := (Ioc N (2 * N)).filter Nat.Prime
  have hsub : s ⊆ squareWindow ((2 * (N : ℝ)) ^ 2) := by
    intro m hm
    obtain ⟨hi, hp⟩ := mem_filter.mp hm
    obtain ⟨hlo, hup⟩ := mem_Ioc.mp hi
    have hne : m ≠ 2 * N := by
      rintro rfl
      rcases Nat.prime_mul_iff.mp hp with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    have hlt := lt_of_le_of_ne hup hne
    simp only [squareWindow, Real.sqrt_sq (by positivity : 0 ≤ 2 * (N : ℝ)),
      mem_filter, mem_range, Nat.lt_succ_iff]
    refine ⟨Nat.le_floor (by exact_mod_cast hup), ?_, by exact_mod_cast hlt⟩
    have hlow : (N : ℝ) ≤ m := by exact_mod_cast hlo.le
    linarith
  calc
    _ = ∑ m ∈ s, (1 : ℝ) := by simp [s]
    _ = ∑ m ∈ s, ‖roughWeight z m‖ ^ 2 := by
      apply sum_congr rfl
      intro m hm
      obtain ⟨hi, hp⟩ := mem_filter.mp hm
      have hzm : z ≤ m := hz.trans (by exact_mod_cast (mem_Ioc.mp hi).1.le)
      have hw : roughWeight z m = 1 := by
        apply ite_eq_left
        intro p hpp hd
        rwa [(Nat.prime_dvd_prime_iff_eq hpp hp).mp hd]
      simp [hw]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

end LeanLab.KumchevLiu2007.Task768
#print axioms LeanLab.KumchevLiu2007.Task768.dyadic_primes_le_rough_mass
