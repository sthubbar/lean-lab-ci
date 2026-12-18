/-
Fable reset burst 2026-11-29, session S17, step coremodel1129-p3.
Proof of the LEAF damped_pnt_sum1129p3 of SPLIT_prime_fourier_core_model1129p3, the damped
prime number theorem bound: the sum over n of |pi(n) - n / log N| exp(-n/N) is o of N
squared over log N. Input: the prime number theorem theta(x)/x tends to one as proved in
the lab, theta_div_tendsto_one_p2 of LZPowersOfTwo Burst8PNT, which rests on the port
MediumPNT, with the Mathlib comparison of pi and theta. The passage to pi(x) log x / x
repeats the short argument of ChenDoubleSieve Feed1122_S148_PiCompare.

Shape: for n at most N / log N the trivial bound pi(n) at most n; beyond it the prime
number theorem at n and log n at least log N minus log log N, and for n above N the
bound log n minus log N at most n over N. The weights are summed by the closed form of the
series of n r^n.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_prime_fourier_core_model1129p3
import LeanLab.LZPowersOfTwo.Burst8PNT

namespace LeanLab.Linnik1951

open Filter Topology

/-- Twin of the leaf damped_pnt_sum1129p3 with its exact statement, read by type_of%,
with a full proof. -/
theorem damped_pnt_sum_twin1129p3 : type_of% @damped_pnt_sum1129p3 := by
  exact damped_pnt_sum1129p3

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.primeCounting_log_div_tendsto1129p3
#print axioms LeanLab.Linnik1951.damped_weight_sum_le1129p3
#print axioms LeanLab.Linnik1951.damped_pointwise1129p3
#print axioms LeanLab.Linnik1951.damped_pnt_sum_twin1129p3
