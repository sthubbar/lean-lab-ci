/-
Decomposition of `paper_weighted_prime_input` into the four estimates used by the weighted
prime distribution route. The assembly theorem has the sealed statement and uses only the
leaves. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.MainInputs
import LeanLab.Teravainen2016.WeightedPrimeSplit

namespace LeanLab.Teravainen2016

open Finset
open scoped Classical

/-- LEAF. The weighted lower-bound estimate on the dyadic range. This supplies the positive
prime density used in the middle third. -/
theorem leaf_prop51_weighted_lower_F8445 : Prop51On dyad := by
  exact prop51_dyad

/-- LEAF. The residue-class equidistribution estimate on the dyadic range. It bounds the
error from splitting the cutoff sum by residue classes. -/
theorem leaf_residue_equidistribution_F8445 : Lemma52On dyad :=
  lemma52_dyad

/-- LEAF. The exponential-sum estimate for the admissible residue classes. It bounds the
Fourier sum that controls those classes. -/
theorem leaf_exponential_sum_bound_F8445 : Lemma53 :=
  lemma53

/-- LEAF. The nonemptiness estimate for the admissible residue classes. It ensures that the
average over the classes is defined. -/
theorem leaf_admissible_residue_nonempty_F8445 : QResNonempty :=
  qres_nonempty

/-- The sealed weighted prime input statement, assembled from the four estimates. -/
theorem paper_weighted_prime_input_F8445 : Prop32 := by
  apply prop32On_of_split dyad _ leaf_prop51_weighted_lower_F8445
    leaf_residue_equidistribution_F8445 leaf_exponential_sum_bound_F8445
    leaf_admissible_residue_nonempty_F8445
  intro N
  refine ⟨Nat.ceil ((N : ℝ) / 3), fun n hn hnm => ?_⟩
  simp only [dyad, mem_filter] at hn
  refine ⟨lt_of_le_of_ne hn.2.1 ?_, hn.2.2⟩
  intro h
  apply hnm
  rw [h, Nat.ceil_natCast]

end LeanLab.Teravainen2016
