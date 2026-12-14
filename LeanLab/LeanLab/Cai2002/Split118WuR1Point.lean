/-
Split of the MEDIUM LEAF `leaf_wuE0_large_pointwise`, Split118WuR1Large.lean:
J. Wu, Theoremes generalises de Bombieri-Vinogradov dans les petits intervalles,
Quart. J. Math. Oxford 44 (1993), 109 to 128, display 3.3, page 117, the pointwise bound for
E(z, h, l; chi_0) at the moduli with h at least y / log^(A+3) x. ROUTE BURST burst-20261210,
session S3, KEEP GOING on target Cai2002, part p3 of claude/Cai2002-S3-b1210.

E(z, h, l; chi_0) is the von Mangoldt sum over z < l n <= z + h minus h/l, minus the part with
(n, q) > 1. The split separates the short interval prime number theorem step from the
elementary rest:

* PROVED `wuE0_eq_full_sub_noncoprime`: E(z, h, l; chi_0) = (full sum - h/l) - the sum over the
  n not coprime to q, by splitting the filter on coprimality.
* PROVED `wuR1_card_primeFactors_le`: omega(q) <= 2 log q for q >= 1, from 2^omega(q) <= q.
* LEAF `leaf_wuE0_large_full`, class MEDIUM: |full sum - h/l| <= K (h/l) / log^(A+2) x, the
  two halves argument with `leaf_wuE0_psi_identity` and `leaf_wu_huxley_psi_short`.
* PROVED `wuE0_large_pointwise_of_full`: the exact statement of `leaf_wuE0_large_pointwise` from
  `leaf_wuE0_large_full` and `leaf_wuE0_noncoprime_le`, with K + 4.
* PROVED `wuE0_psi_identity_proved` and `wuE0_noncoprime_le_proved`, with the exact types of the
  EASY LEAFs `leaf_wuE0_psi_identity` and `leaf_wuE0_noncoprime_le` of Split118WuR1Large.lean;
  both proofs were written by workflow subagents and checked by the Lean kernel here.

No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.

Repair note: the proofs of the two EASY LEAFs moved up into Split118WuR1Large.lean so that the
LEAF statements there are proved in place; the theorems of this file are the exact-type twins and
aliases that the rest of the split cites. Nothing here is a new statement.
-/
import LeanLab.Cai2002.Split118WuR1Large

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- `leaf_wuE0_psi_identity` of Split118WuR1Large.lean, exact type. -/
theorem wuE0_psi_identity_proved (z h : ℝ) (l : ℕ) (hz : 0 ≤ z) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
      (ArithmeticFunction.vonMangoldt n : ℝ) =
      Chebyshev.psi ((z + h) / l) - Chebyshev.psi (z / l) :=
  leaf_wuE0_psi_identity z h l hz hh hl

theorem wuE0_psi_identity_leaf_proved : type_of% @leaf_wuE0_psi_identity :=
  wuE0_psi_identity_proved

/-- `leaf_wuE0_noncoprime_le` of Split118WuR1Large.lean, exact type. -/
theorem wuE0_noncoprime_le_proved (z h : ℝ) (q l : ℕ) (hz : 1 ≤ z) (hh : 0 ≤ h) (hq : 1 ≤ q)
    (hl : 1 ≤ l) :
    ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ ¬ n.Coprime q),
      (ArithmeticFunction.vonMangoldt n : ℝ) ≤ q.primeFactors.card * Real.log (z + h) :=
  leaf_wuE0_noncoprime_le z h q l hz hh hq hl

theorem wuE0_noncoprime_le_leaf_proved : type_of% @leaf_wuE0_noncoprime_le :=
  wuE0_noncoprime_le_proved

/-- `leaf_wuE0_large_pointwise` of Split118WuR1Large.lean, exact type. -/
theorem wuE0_large_pointwise_of_full : type_of% leaf_wuE0_large_pointwise :=
  leaf_wuE0_large_pointwise

#print axioms wuE0_psi_identity_leaf_proved
#print axioms wuE0_noncoprime_le_leaf_proved
#print axioms wuE0_large_pointwise_of_full

end LeanLab.Cai2002
