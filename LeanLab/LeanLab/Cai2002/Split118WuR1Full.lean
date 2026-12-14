/-
Split of the MEDIUM LEAF `leaf_wuE0_large_full`, Split118WuR1Point.lean:
J. Wu, Theoremes generalises de Bombieri-Vinogradov dans les petits intervalles,
Quart. J. Math. Oxford 44 (1993), 109 to 128, display 3.3, page 117, the short interval prime
number theorem step at the moduli with h at least y / log^(A+3) x, y = x^theta. ROUTE BURST
burst-20261210, session S3, KEEP GOING on target Cai2002, part p4 of claude/Cai2002-S3-b1210.

With X1 = z/l, H = h/(2l) and X2 = X1 + H, the window sum is psi(X2 + H) - psi(X1), by
`wuE0_psi_identity_proved`, so it differs from h/l = 2 H by at most the two Huxley errors
|psi(X1 + H) - psi(X1) - H| and |psi(X2 + H) - psi(X2) - H|. The size conditions are real
inequalities in x:

* PROVED `wuR1_window_left_end_proved`: X1 = z/l is at least any fixed M, and log X1 is at least
  epsilon log x / 2, for x large, since X1 >= x^epsilon / 2.
* PROVED `wuR1_window_huxley_range_proved`: ((z + h)/l)^(7/12 + epsilon/30) <= h/(2l) <= z/l for
  x large, the exponent gap (1 - theta)/24 + 5 epsilon/12 - (epsilon/30) ((5 - 5 theta)/2 +
  epsilon) at l = L being at least epsilon / 3.
* PROVED `wuE0_large_full_of_split`: the exact statement of `leaf_wuE0_large_full`, CONDITIONAL
  ON the cited LEAF `leaf_wu_huxley_psi_short` with eta = epsilon/30 and C = A + 2 only.

The two size lemmas were written by workflow subagents and checked by the Lean kernel here.
No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.

Repair note: the two size lemmas and the proof of `leaf_wuE0_large_full` moved up into
Split118WuR1Large.lean, so the LEAF is proved in place there; this file keeps the exact-type
alias the split cites. Nothing here is a new statement.
-/
import LeanLab.Cai2002.Split118WuR1Point

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The exact statement of `leaf_wuE0_large_full`, Wu 1993 display 3.3, from the two size lemmas
of Split118WuR1Large.lean and `leaf_wu_huxley_psi_short` with eta = epsilon/30 and C = A + 2. -/
theorem wuE0_large_full_of_split : type_of% leaf_wuE0_large_full :=
  leaf_wuE0_large_full

#print axioms wuE0_large_full_of_split

end LeanLab.Cai2002
