/- P0069 page 33. The shared definition of the ordered affine prime cell count. -/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.NumberTheory.Divisors

namespace LeanLab.BHP1997.P02Buchstab

open Classical
open scoped BigOperators

/-- P0069 page 33. An affine cell counts ordered prime tuples with product k. Each prime is
at least x to the power δ. Each row gives a normal vector, a bound and a flag for a strict
boundary, applied to the exponents log p over log x. Same definition as
`LowerSupply795.Recut888.primeCellCount`. -/
noncomputable def primeCellCount (r : ℕ) (δ : ℝ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) (x : ℝ) (k : ℕ) : ℝ :=
  (((Fintype.piFinset fun _ : Fin r => k.divisors).filter
    (fun p : Fin r → ℕ =>
      (∏ i, p i) = k ∧
      (∀ i, (p i).Prime ∧ δ ≤ Real.log (p i) / Real.log x) ∧
      (∀ row ∈ rows,
        let α := ∑ i, row.1 i * (Real.log (p i) / Real.log x)
        if row.2.2 then α < row.2.1 else α ≤ row.2.1))).card : ℝ)

end LeanLab.BHP1997.P02Buchstab
