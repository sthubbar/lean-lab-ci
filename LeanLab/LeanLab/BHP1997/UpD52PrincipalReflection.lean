/-
P0069 page 43 display 5.2. Real coefficients give equal principal Mellin tails.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.PrimeSample905

namespace LeanLab.BHP1997.DecompC165d
open Complex
open scoped BigOperators

/-- In display 5.2 the principal polynomial with real coefficients has equal weighted
square integrals on reflected intervals. -/
theorem upD52_principal_integral_reflect {q : ℕ} (S : Finset ℕ) (c : ℕ → ℝ)
    (T a b : ℝ) :
    (∫ t in (-b)..(-a),
      ‖∑ m ∈ S, (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)) =
    ∫ t in a..b,
      ‖∑ m ∈ S, (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2) := by
  let f (t : ℝ) := ‖∑ m ∈ S, (c m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T ^ 2 + t ^ 2)
  change (∫ t in (-b)..(-a), f t) = ∫ t in a..b, f t
  rw [← intervalIntegral.integral_comp_neg f (a := a) (b := b)]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  have hnorm := LowerSupply795.Recut888.norm_dirichlet_sum_neg_eq_star
    c S (1 : DirichletCharacter ℂ q) t
  simp only [star_one, Thm4.half] at hnorm
  simp only [f, hnorm, neg_sq]

end LeanLab.BHP1997.DecompC165d
