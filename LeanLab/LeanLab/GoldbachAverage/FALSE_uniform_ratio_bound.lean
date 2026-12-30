import LeanLab.GoldbachAverage.SPLIT_character_sum_lower_bound

/-!
Refutation of the leaf `uniform_ratio_bound` in `SPLIT_character_sum_lower_bound`.
At h = 0 and q = 1 the left side is 1 / 1 = 1 while the right side is 0.
-/

open LeanLab.GoldbachAverage.DecompJ245

theorem not_uniform_ratio_bound :
    ¬ (type_of% @uniform_ratio_bound) := by
  intro hf
  have h := hf 0 1
  norm_num [Nat.totient_one] at h
