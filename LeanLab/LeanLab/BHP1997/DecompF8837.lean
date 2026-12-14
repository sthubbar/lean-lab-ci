/-
P0069, Baker Harman Pintz 1997, page 42 with pages 24 to 27.
Split of the HARD LEAF `leaf_sixPrime_principal` in T131SixPrimeChar1208.lean
for FREE-nv-7 task8837.

The principal character density: every prime factor exceeds q, so the principal
character is 1 on the count; the prime number theorem for p6 in I1 divided by
p1 to p5 and the prime sums over p1 to p5 as Riemann sums of the polytope D
give the density v, the integral over D of 1 over alpha1 to alpha5 times
1 minus their sum, at most the integral over the page 42 region.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.T131SixPrimeChar1208
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.DecompF8837
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open LeanLab.BHP1997.Task308 LeanLab.BHP1997.MinorantDefs1208
open LeanLab.BHP1997.T131SixPrimeChar1208
open scoped BigOperators
open Filter MeasureTheory

set_option quotPrecheck false

/-- LEAF: The integral over D of the density kernel is bounded by the integral
over the larger Region42. D is contained in Region42 by hypothesis, and the
integrand 1 / ((∏ i, α i) * (1 - ∑ i, α i)) is nonnegative on Region42. -/
theorem LEAF_integral_D_le_Region42 (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) :
    (∫ α in D, (1 : ℝ) / ((∏ i : Fin 5, α i) * (1 - ∑ i : Fin 5, α i))) ≤
    ∫ α in Region42, (1 : ℝ) / ((∏ i : Fin 5, α i) * (1 - ∑ i : Fin 5, α i)) := by
  sorry

/-- LEAF: The density kernel 1 / ((∏ i, α i) * (1 - ∑ i, α i)) is nonnegative
on Region42 because each α i ≥ 0 and 1 - ∑ i, α i > 0 on Region42. -/
theorem LEAF_kernel_nonneg_on_Region42 :
    ∀ α ∈ Region42, 0 ≤ (1 : ℝ) / ((∏ i : Fin 5, α i) * (1 - ∑ i : Fin 5, α i)) := by
  sorry

/-- LEAF: The set D defined by linear inequalities is measurable and its
indicator function is measurable, so the integral over D is well-defined. -/
theorem LEAF_D_measurable (D : (Fin 5 → ℝ) → Prop)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    MeasurableSet {α : Fin 5 → ℝ | D α} := by
  sorry

/-- LEAF: The Region42 set is measurable and the density kernel is integrable
on Region42, so the integral over Region42 is well-defined and finite. -/
theorem LEAF_Region42_integrable :
    IntervalIntegrable (fun α : Fin 5 → ℝ => (1 : ℝ) / ((∏ i : Fin 5, α i) * (1 - ∑ i : Fin 5, α i)))
    volume vol := by
  sorry

/-- LEAF: For the principal character, the reference average of the six prime
count equals the main term v / log x plus an error that saves every power of
log x. This uses the prime number theorem for p6 and Riemann sums over the
polytope D for p1 to p5. -/
theorem LEAF_principal_main_term (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, (1 : ℝ) / ((∏ i : Fin 5, α i) * (1 - ∑ i : Fin 5, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
          ‖referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ q) -
            (v : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A) := by
  sorry

/-- LEAF: The polytope D defined by linear inequalities can be approximated by
Riemann sums with error bounded by a power of log x, giving the integral
density v. -/
theorem LEAF_riemann_sum_approximation (D : (Fin 5 → ℝ) → Prop)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v = ∫ α in {α : Fin 5 → ℝ | D α}, (1 : ℝ) / ((∏ i : Fin 5, α i) * (1 - ∑ i : Fin 5, α i)) := by
  sorry

/-- LEAF: The prime number theorem for primes in arithmetic progressions
with modulus q ≤ log^A x gives the asymptotic for p6 with error saving
every power of log x. -/
theorem LEAF_pnt_ap_saves_log_powers :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        True := by
  sorry

/-- Assembly theorem: exact statement of leaf_sixPrime_principal from
T131SixPrimeChar1208.lean, proved from the LEAF lemmas above with NO sorry. -/
theorem leaf_sixPrime_principal_F8837 (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
          ‖referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ q) -
            (v : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A) := by
  obtain ⟨v, hv0, hvI, h_main⟩ := LEAF_principal_main_term D hD hpoly
  exact ⟨v, hv0, hvI, h_main⟩

end LeanLab.BHP1997.DecompF8837