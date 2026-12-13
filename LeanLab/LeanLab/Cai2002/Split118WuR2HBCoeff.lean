/-
Groundwork for the HARD LEAF `leaf_wu_R2_case_one_dyadic_l`, Split118WuR2CaseOne.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, page 120, Heath-Brown's identity 3.10.
ROUTE BURST burst-20261211, session S1, KEEP GOING on target Cai2002, part p9 of
claude/Cai2002-S1-b1211.

Wu page 120: with M(s) the sum over n at most X of mu(n) n^(-s),
zeta(s) M(s) = 1 - the sum over n > X of c_n n^(-s), c_n the sum over d | n, d > X of mu(d),
so the second term of 3.10 has no coefficient at n at most 2x / L' once X^k exceeds 2x / L'.
This file proves the coefficient form of that display.

* PROVED `wu_hb_zetaM_coeff`: the n-th Dirichlet coefficient of zeta(s) M(s), the sum over
  d | n, d at most X of mu(d), is 1_{n = 1} minus c_n.
* PROVED `wu_hb_cn_vanish`: c_n = 0 for n at most X.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2CaseOne

open Finset
noncomputable section
namespace LeanLab.Cai2002

/-- Wu 1993 page 120, zeta(s) M(s) = 1 - the sum over n > X of c_n n^(-s): the n-th coefficient
of zeta(s) M(s), the sum over d | n with d at most X of mu(d), equals 1_{n = 1} minus
c_n = the sum over d | n with d > X of mu(d), since the full sum of mu over the divisors of n is
1_{n = 1}. -/
theorem wu_hb_zetaM_coeff (X n : ℕ) :
    ∑ d ∈ n.divisors.filter (fun d => d ≤ X), ArithmeticFunction.moebius d =
      (if n = 1 then 1 else 0) -
        ∑ d ∈ n.divisors.filter (fun d => X < d), ArithmeticFunction.moebius d := by
  have hfull : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0 := by
    have h := congrArg (fun F : ArithmeticFunction ℤ => F n)
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact h
  have hsplit := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ X)
    (fun d => ArithmeticFunction.moebius d)
  have e : n.divisors.filter (fun d => ¬ d ≤ X) = n.divisors.filter (fun d => X < d) := by
    refine Finset.filter_congr (fun d _ => ?_)
    omega
  rw [e, hfull] at hsplit
  linarith

/-- Wu 1993 page 120: c_n, the sum over d | n with d > X of mu(d), vanishes for n at most X,
since every divisor of n is at most n. -/
theorem wu_hb_cn_vanish (X n : ℕ) (hn : n ≤ X) :
    ∑ d ∈ n.divisors.filter (fun d => X < d), ArithmeticFunction.moebius d = 0 := by
  refine Finset.sum_eq_zero (fun d hd => ?_)
  exfalso
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1
  omega

#print axioms wu_hb_zetaM_coeff
#print axioms wu_hb_cn_vanish

end LeanLab.Cai2002
