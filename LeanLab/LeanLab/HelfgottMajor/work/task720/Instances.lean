import LeanLab.HelfgottMajor.LowerWindowWitness720
open LeanLab.HelfgottMajor.LowerWindowWitness720
example : ¬ (∑' _ : Unit, (Set.univ : Set Unit).indicator (fun _ => (1 : ℝ)) ()) ≤ 0 := by
  simpa using not_indicator_bound_of_atom (Set.univ : Set Unit) (fun _ => (1 : ℝ))
    (fun _ => by norm_num) () (Set.mem_univ _) 0 (by norm_num)
#print axioms LeanLab.HelfgottMajor.LowerWindowWitness720.not_indicator_bound_of_atom
#print axioms LeanLab.HelfgottMajor.LowerWindowWitness720.not_far_bound_of_zero
#print axioms LeanLab.HelfgottMajor.LowerWindowWitness720.not_near_bound_of_zero
#print axioms LeanLab.HelfgottMajor.Decomp431a.negative_bulk_mass_lower_window_partition
#print axioms LeanLab.HelfgottMajor.Decomp431a.negative_bulk_mass_lower_window_far_le
#print axioms LeanLab.HelfgottMajor.Decomp431a.negative_bulk_mass_lower_window_near_le
#print axioms LeanLab.HelfgottMajor.Decomp431a.negative_bulk_mass_lower_window_le_split
