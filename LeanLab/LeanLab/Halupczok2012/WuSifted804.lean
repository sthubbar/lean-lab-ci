import LeanLab.Halupczok2012.SPLIT_leaf_wu2004_thm5_sifted

/-!
Elementary reductions for the sieve condition used in Halupczok page 345.
The cited short interval theorem is Wu 2004 Theorem 5.
Source https://arxiv.org/abs/0705.1652.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Task804WuSifted

open Finset
open scoped Classical
open LeanLab.Halupczok2012.DecompJ219LeavesWu

/-- Halupczok page 345, proof of Corollary 1.3. The divisor bound and the absence
of a smaller prime divisor are equivalent. -/
theorem sifted_iff_no_small_divisor : type_of% @split_sifted_iff_no_small_divisor := by
  intro n Z
  constructor
  · intro h r hr hsmall hdiv
    exact (not_lt_of_ge (h r hr hdiv)) hsmall
  · intro h r hr hdiv
    exact le_of_not_gt fun hsmall => h r hr hsmall hdiv

/-- Halupczok page 345, proof of Corollary 1.3. An upper half lower bound also
holds on the whole interval. -/
theorem bound_of_upper_half : type_of% @split_bound_of_upper_half := by
  intro δ x c h
  apply h.trans
  exact_mod_cast Finset.card_le_card (by
    intro p hp
    obtain ⟨hp, hprime, hP, hs, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, hprime, hP, hs⟩)

end LeanLab.Halupczok2012.Task804WuSifted
