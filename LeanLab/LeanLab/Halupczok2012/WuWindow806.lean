import LeanLab.Halupczok2012.SPLIT_leaf_wu2004_thm5_sifted

/-!
Elementary steps in the short interval Chen prime input on Halupczok page 345.
The exponent is from Wu 2004 Theorem 5 on arXiv page 5.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompJ219LeavesWu

open Finset
open scoped Classical

/-- LEAF: Halupczok page 345 and Wu 2004 arXiv page 5, the divisor form of sifting. Class EASY. -/
theorem split_sifted_iff_no_small_divisor_proved :
    type_of% split_sifted_iff_no_small_divisor := by
  intro n Z
  constructor
  · intro h r hp hz hd
    exact (not_lt_of_ge (h r hp hd)) hz
  · intro h r hp hd
    exact le_of_not_gt (fun hz => h r hp hz hd)

/-- LEAF: Halupczok page 345 and Wu 2004 arXiv page 5, enlarging the counted window. Class EASY. -/
theorem split_bound_of_upper_half_proved :
    type_of% @split_bound_of_upper_half := by
  intro δ x c h
  refine h.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro p hp
  obtain ⟨hpWindow, hpPrime, hpP2, hpSift, _⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hpWindow, hpPrime, hpP2, hpSift⟩

end LeanLab.Halupczok2012.DecompJ219LeavesWu
