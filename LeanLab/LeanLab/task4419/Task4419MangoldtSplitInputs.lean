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
open ArithmeticFunction MeasureTheory Set LeanLab.ChirreHagen2025.Decomp429e

/-- On `(1, 2]` the Mangoldt sum has not started, so the error integrand is exactly `-1/t`.
PROVED FREE-cursor task4775. -/
private theorem integrable_psi_error_Ioc_one_two :
    IntegrableOn (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) (Ioc 1 2) := by
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hpsi : IntervalIntegrable Chebyshev.psi volume 1 2 := Chebyshev.psi_mono.intervalIntegrable
  have hdiff : IntervalIntegrable (fun t : ℝ => Chebyshev.psi t - t) volume 1 2 :=
    hpsi.sub (continuous_id.intervalIntegrable 1 2)
  have hinv : ContinuousOn (fun t : ℝ => t ^ (-2 : ℤ)) (uIcc 1 2) := by
    rw [uIcc_of_le h12]
    exact continuousOn_id.zpow₀ (-2) (fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le one_pos hx.1)))
  have hmul := hdiff.mul_continuousOn hinv
  have hii : IntervalIntegrable (fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2) volume 1 2 :=
    hmul.congr (fun t ht => by simpa [div_eq_mul_inv, zpow_neg, zpow_two])
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le h12] at hii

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
  -- Ramare 2013 Lemma 3.2 route: split at `floor x`, compare to `-zeta'/zeta` near `s = 1`,
  -- then use the Laurent expansion `zeta(s) - 1/(s-1) -> gamma` from Mathlib
  -- `tendsto_riemannZeta_sub_one_div`. The lab lacks the Mellin transform identity linking psi to
  -- that logarithmic derivative on the critical line, and integrability is still missing.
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
  set f := fun t : ℝ => (Chebyshev.psi t - t) / t ^ 2
  have h12 : IntegrableOn f (Ioc 1 2) := integrable_psi_error_Ioc_one_two
  have h2 : IntegrableOn f (Ioi 2) := by
    -- Mathlib `Chebyshev.psi_le_const_mul_self` gives only `|psi t - t| = O(t)`,
    -- hence `|f t| = O(1/t)`, whose tail integral diverges. PNT with error
    -- `O(t / log^(1+eps) t)` is required; absent from Mathlib 4.35 and this import.
    sorry
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)]
  exact IntegrableOn.union h12 h2

end LeanLab.task4419
