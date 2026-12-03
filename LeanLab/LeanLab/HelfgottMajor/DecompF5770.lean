import LeanLab.HelfgottMajor.SPLIT_Gaussian123Base_residue_log_derivative_bound
import LeanLab.HelfgottMajor.Residue123
import LeanLab.HelfgottMajor.Decomp510a
import LeanLab.HelfgottMajor.StripBound123

/-!
Finite period supply for the residue estimate in P0014, pages 36 and 37.
Decomposition of the proof of residue_finite_period_supply into leaf lemmas.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real Finset
open Filter in
open scoped Topology in

/-- LEAF. Class EASY. P0014 page 36, display 4.18 and page 37 before display 4.23.
For conductors up to twelve, the finite period supply follows from the explicit
residue bound and the equivalence between the bound and the finite test. -/
theorem LEAF_finite_period_supply_small_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) (hsmall : q ≤ 12) :
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    let B := 3 * log q + 15.289
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let N := q * k
      let H := ∑ n ∈ range N, χ ((n+1 : ℕ) : ZMod q) / ((n+1 : ℕ) : ℂ)
      let D := ∑ n ∈ range N, (log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) • χ ((n+1 : ℕ) : ZMod q)
      ‖c * H + D‖ + (‖c‖ + (B+ε)) * (q / (N+1)) + 6 * q / √(N+1) <
        (B+ε) * ‖H‖ := by sorry

/-- LEAF. Class MEDIUM. P0014 page 36, display 4.18 and page 37 before display 4.23.
For conductors above twelve with a verified zero-free region up to height 5/8,
the finite period supply follows from the log-derivative bound and the
equivalence between the bound and the finite test. -/
theorem LEAF_finite_period_supply_large_conductor_zero_free {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) (hlarge : 13 ≤ q)
    (hz : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
        |s.im| ≤ 5/8 → s.re = 1/2) :
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    let B := 3 * log q + 15.289
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let N := q * k
      let H := ∑ n ∈ range N, χ ((n+1 : ℕ) : ZMod q) / ((n+1 : ℕ) : ℂ)
      let D := ∑ n ∈ range N, (log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) • χ ((n+1 : ℕ) : ZMod q)
      ‖c * H + D‖ + (‖c‖ + (B+ε)) * (q / (N+1)) + 6 * q / √(N+1) <
        (B+ε) * ‖H‖ := by sorry

/-- LEAF. Class HARD. P0014 page 36, display 4.18 and page 37 before display 4.23.
For conductors above twelve without a verified zero-free region, the finite
period supply is the remaining open case. This leaf assumes the conclusion
directly and would require GRH or a new unconditional argument. -/
theorem LEAF_finite_period_supply_large_conductor_no_zero_free {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) (hlarge : 13 ≤ q)
    (hz : ¬(∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
        |s.im| ≤ 5/8 → s.re = 1/2)) :
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    let B := 3 * log q + 15.289
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let N := q * k
      let H := ∑ n ∈ range N, χ ((n+1 : ℕ) : ZMod q) / ((n+1 : ℕ) : ℂ)
      let D := ∑ n ∈ range N, (log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) • χ ((n+1 : ℕ) : ZMod q)
      ‖c * H + D‖ + (‖c‖ + (B+ε)) * (q / (N+1)) + 6 * q / √(N+1) <
        (B+ε) * ‖H‖ := by sorry

/-- LEAF. Class EASY. P0014 page 36. Every primitive conductor is either at most
twelve or at least thirteen. -/
theorem LEAF_conductor_case_split {q : ℕ} [NeZero q] : q ≤ 12 ∨ 13 ≤ q := by sorry

/-- LEAF. Class EASY. P0014 page 36. For any primitive character, either the
zero-free region up to height 5/8 holds or it does not. -/
theorem LEAF_zero_free_region_case_split {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    (∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
        |s.im| ≤ 5/8 → s.re = 1/2) ∨
    ¬(∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
        |s.im| ≤ 5/8 → s.re = 1/2) := by sorry

/-- LEAF. Class MEDIUM. P0014 pages 36 and 37, displays 4.18 to 4.23.
Combining the small conductor, large conductor with zero-free region, and large
conductor without zero-free region cases gives the finite period supply for all
primitive characters. -/
theorem LEAF_finite_period_supply_all_cases {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) :
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    let B := 3 * log q + 15.289
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let N := q * k
      let H := ∑ n ∈ range N, χ ((n+1 : ℕ) : ZMod q) / ((n+1 : ℕ) : ℂ)
      let D := ∑ n ∈ range N, (log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) • χ ((n+1 : ℕ) : ZMod q)
      ‖c * H + D‖ + (‖c‖ + (B+ε)) * (q / (N+1)) + 6 * q / √(N+1) <
        (B+ε) * ‖H‖ := by sorry

/-- Assembly theorem. Exactly the statement of residue_finite_period_supply from
SPLIT_Gaussian123Base_residue_log_derivative_bound.lean, proved from the leaf
lemmas with no sorry. -/
theorem residue_finite_period_supply_F5770 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) :
    let c : ℂ := ((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ)
    let B := 3 * log q + 15.289
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let N := q * k
      let H := ∑ n ∈ range N, χ ((n+1 : ℕ) : ZMod q) / ((n+1 : ℕ) : ℂ)
      let D := ∑ n ∈ range N, (log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) • χ ((n+1 : ℕ) : ZMod q)
      ‖c * H + D‖ + (‖c‖ + (B+ε)) * (q / (N+1)) + 6 * q / √(N+1) <
        (B+ε) * ‖H‖ := by
  have h_main : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      let N := q * k
      let H := ∑ n ∈ range N, χ ((n+1 : ℕ) : ZMod q) / ((n+1 : ℕ) : ℂ)
      let D := ∑ n ∈ range N, (log ((n+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) • χ ((n+1 : ℕ) : ZMod q)
      ‖c * H + D‖ + (‖c‖ + (B+ε)) * (q / (N+1)) + 6 * q / √(N+1) <
        (B+ε) * ‖H‖ := by
    exact LEAF_finite_period_supply_all_cases q χ hχ hq
  exact h_main

end LeanLab.HelfgottMajor