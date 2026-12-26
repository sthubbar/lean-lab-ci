import LeanLab.HelfgottMajor.SPLIT_leaf_theta_eq_of_forall_prime_le_F6575

/-!
# Refutation of `leaf_le_of_forall_prime_le_F6575`

The leaf is false at the degenerate pair `n = 2`, `p = 3`: the only prime
`q ≤ 2` is `q = 2`, which satisfies `2 ≤ 3`, so the hypothesis holds, but
the conclusion `3 ≤ 2` fails.
-/

namespace LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6575

theorem not_leaf_le_of_forall_prime_le_F6575 :
    ¬ (type_of% @leaf_le_of_forall_prime_le_F6575) := by
  intro h
  have h32 : (3 : ℕ) ≤ 2 := h 2 3 (fun q _ hq => by omega)
  omega

end LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6575
