/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.Definitions
import LeanLab.Routes.R0011Ergodic

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- Page 1 after Theorem 1.1. The represented integers in the two obstructed
residue classes form a set of natural density zero. -/
theorem obstructed_representations_density_zero :
    Filter.Tendsto (fun N : ℕ =>
      ((#((Icc 1 N).filter (fun n => (n % 9 = 5 ∨ n % 9 = 8) ∧ IsPSum2 n)) : ℕ) : ℝ) / N)
      Filter.atTop (nhds 0) := by
  classical
  apply squeeze_zero (fun N => by positivity) _ LeanLab.Routes.R0011.primes_density_zero
  intro N
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show #((Icc 1 N).filter (fun n => (n % 9 = 5 ∨ n % 9 = 8) ∧ IsPSum2 n))
      ≤ Nat.primeCounting N from by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card_of_injOn (fun n => n - 3)
    · intro n hn
      obtain ⟨hi,hmod,p,q,hp,hq,hs⟩ := mem_filter.mp hn
      have hnN := (mem_Icc.mp hi).2
      rcases three_used hp hq hs hmod with rfl | rfl
      · simpa [← hs] using (Nat.mem_primesLE.mpr ⟨by omega, hq.1⟩ : q ∈ Nat.primesLE N)
      · simpa [← hs] using (Nat.mem_primesLE.mpr ⟨by omega, hp.1⟩ : p ∈ Nat.primesLE N)
    · intro n hn m hm heq
      have low (u : ℕ) (hu : u ∈ (Icc 1 N).filter
          (fun n => (n % 9 = 5 ∨ n % 9 = 8) ∧ IsPSum2 n)) : 3 ≤ u := by
        obtain ⟨_,_,p,q,hp,hq,h⟩ := mem_filter.mp hu
        have := hp.1.two_le
        have := hq.1.two_le
        omega
      have := low n hn
      have := low m hm
      change n - 3 = m - 3 at heq
      omega)

end LeanLab.Teravainen2016
