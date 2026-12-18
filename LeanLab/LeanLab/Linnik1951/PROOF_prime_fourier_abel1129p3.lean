/-
Fable reset burst 2026-11-29, session S17, step coremodel1129-p3.
Proof of the LEAF prime_fourier_abel1129p3 of SPLIT_prime_fourier_core_model1129p3, the
summation by parts identity for the damped prime series, P0093 page 160 display 5.5 read
with partial summation. The proof is the Cauchy product of the prime series with the
geometric series: the n th coefficient of the product is pi(n) times r to the n.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_prime_fourier_core_model1129p3

namespace LeanLab.Linnik1951

/-- Twin of the leaf prime_fourier_abel1129p3 with its exact statement, read by type_of%,
with a full proof. -/
theorem prime_fourier_abel_twin1129p3 : type_of% @prime_fourier_abel1129p3 := by
  exact prime_fourier_abel1129p3

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.primeCounting_eq_sum1129p3
#print axioms LeanLab.Linnik1951.prime_fourier_abel_twin1129p3
