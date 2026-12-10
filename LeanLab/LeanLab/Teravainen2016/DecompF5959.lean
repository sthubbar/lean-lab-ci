/-
Decomposition of `paper_half_interval_input` (the half interval `N/3 < n < N/2` variant of
Proposition 3.2) into four estimates from the weighted prime distribution route.
The assembly theorem has the sealed statement and uses only the leaves.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.MainInputs
import LeanLab.Teravainen2016.WeightedPrimeSplit

namespace LeanLab.Teravainen2016

open Finset
open scoped Classical

/-- LEAF. The weighted distribution estimate for the half interval `N/3 < n < N/2`.
It supplies a positive weighted lower bound after the scale parameters and the admissible
residue classes are fixed. -/
theorem leaf_prop51_half_F5959 : Prop51On half := by
  exact prop51_half

/-- LEAF. The residue class equidistribution estimate for the half interval. It bounds the
error caused by splitting the cutoff sum into admissible residue classes. -/
theorem leaf_lemma52_half_F5959 : Lemma52On half := by
  exact lemma52_half

/-- LEAF. The exponential sum estimate over the admissible residue classes. It bounds the
Fourier sum used to control the admissible classes. -/
theorem leaf_lemma53_F5959 : Lemma53 := by
  exact lemma53

/-- LEAF. The nonemptiness estimate for the admissible residue classes. It ensures that the
average over the residue classes in the equidistribution estimate is well defined. -/
theorem leaf_qres_nonempty_F5959 : QResNonempty := by
  exact qres_nonempty

/-- The sealed half interval input statement, assembled from the four estimates. -/
theorem paper_half_interval_input_F5959 : Prop32Half := by
  apply prop32On_of_split half _ leaf_prop51_half_F5959 leaf_lemma52_half_F5959
    leaf_lemma53_F5959 leaf_qres_nonempty_F5959
  intro N
  refine ⟨0, fun n hn _ => ?_⟩
  simp only [half, mem_filter] at hn
  refine ⟨hn.2.1, ?_⟩
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith [hn.2.2]

end LeanLab.Teravainen2016
