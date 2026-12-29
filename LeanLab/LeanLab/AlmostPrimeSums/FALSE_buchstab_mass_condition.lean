/-
Refutation of the leaf `buchstab_mass_condition` in `DecompF6285`.
The target file already proves `buchstab_mass_condition_counterexample`: a
single-prime sieve at K = 5 with nu 2 = 5 / (5 + log 2), z = exp 7, D = z^100
satisfies all the hypotheses but has Selberg mass 5 / log 2, and
2 + 2 e^2 * (5 / log 2) > 100 = log D / log z.
-/
import LeanLab.AlmostPrimeSums.DecompF6285

open LeanLab.AlmostPrimeSums.Decomp1527b

theorem not_buchstab_mass_condition :
    ¬ (type_of% @buchstab_mass_condition) := by
  intro h
  obtain ⟨K, hK, s, z, D, hz, hBz, hD, hP, hden, hL, hfail⟩ :=
    buchstab_mass_condition_counterexample
  exact hfail (h K hK s z D hz hBz hD hP hden hL)
