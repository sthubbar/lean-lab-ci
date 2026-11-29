import LeanLab.ChirreHagen2025.Decomp429eSplitTransfer

/-!
Repair of branch `free-or-1/task4419`, unit REPAIR/free-or-1~task4419, split of
`ChirreHagen2025/Decomp429eSplitTransfer`.

That branch replaced the `by sorry` of
`Decomp429eSplitTransfer.mangoldt_partial_summation_identity` with an argument
that does not compile, and left six `sorry` tokens inside it, so an existing
file went from two `sorry` tokens to eight and the gate rejected the branch.
This repair keeps `origin/main`'s version of that file character for character.
The named input and the integrability obligation the attempt inserted are
stated here as the leaves the partial summation step actually needs.

Two inputs are missing, both outside Mathlib 4.35 and outside the lab:

* the Mertens constant identity for the total integral of `(psi t - t) / t^2`,
  which is the prime number theorem in the form this partial summation uses;
* integrability of the same integrand on `Ioi 1`, which the branch attempt
  needed to split the improper integral at `floor x`, and which follows from
  the prime number theorem with a power saving error term.

Neither is obtainable here: Mathlib has `Chebyshev.psi_le` and `psi_ge` style
elementary bounds only, no Laurent expansion of zeta at one, no explicit
formula for psi and no Vinogradov-Korobov region. The parent leaves of the
existing file stay open and untouched.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.task4419
open ArithmeticFunction MeasureTheory LeanLab.ChirreHagen2025.Decomp429e

/-- LEAF: Ramare 2013 pages 118 to 120 and Montgomery-Vaughan Theorem 5.7, the
total integral of the error term of the weighted Mangoldt sum, the integral over
`Ioi 1` of `(psi t - t) / t^2` is `-(1 + gamma)`. This is the Mertens constant
identity and it is equivalent to the prime number theorem, so it is not
available from the imports of the existing file. Class HARD.
CONDITIONAL ON the Laurent expansion of zeta at one with its constant term,
which Mathlib does not have. -/
theorem psi_minus_id_total_integral :
    (∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t - t) / t ^ 2) =
      -(Real.eulerMascheroniConstant + 1) := by
  sorry

/-- LEAF: Ramare 2013 pages 118 to 120, integrability on `Ioi 1` of the
integrand of the tail integral of `mangoldt_partial_summation_identity`, used to
split the improper integral at `floor x`. True from the prime number theorem
with a power saving error term, `psi t - t` being `O(t exp(-c (log t)^(3/5) /
(log log t)^(1/5)))` by the Vinogradov-Korobov zero free region, which Mathlib
does not have. Class HARD.
CONDITIONAL ON that explicit error term for psi. -/
theorem psi_sub_id_tail_integrable :
    IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Set.Ioi (1 : ℝ)) := by
  sorry

end LeanLab.task4419
