import LeanLab.Halupczok2012.SPLIT_leaf_wu2004_thm5_sifted

/-!
Elementary consequences of the sifting condition on Halupczok page 345.
https://doi.org/10.5802/jtnb.839
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.WuElementary831

open Finset
open scoped Classical

/-- Halupczok page 345, the sifting condition used in the Chen prime count.
A lower bound on every prime divisor is equivalent to forbidding smaller prime divisors. -/
theorem sifted_iff_no_small_divisor :
    type_of% @DecompJ219LeavesWu.split_sifted_iff_no_small_divisor := by
  intro n Z
  constructor
  · intro h r hp hlt hd
    exact (not_lt_of_ge (h r hp hd)) hlt
  · intro h r hp hd
    exact le_of_not_gt fun hlt => h r hp hlt hd

/-- Halupczok page 345, the short interval count in the proof of Corollary 1.3.
The upper half contributes no more than the whole window with the same sifting condition. -/
theorem bound_of_upper_half :
    type_of% @DecompJ219LeavesWu.split_bound_of_upper_half := by
  intro δ x c h
  apply h.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hwin, hprime, hP2, hsift, _⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hwin, hprime, hP2, hsift⟩

end LeanLab.Halupczok2012.WuElementary831
