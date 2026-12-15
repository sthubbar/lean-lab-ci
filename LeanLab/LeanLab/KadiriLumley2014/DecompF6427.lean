/- SPLIT FREE-nv-14 task6427. Decomposition of the cited theorem
published_low_zero_data : LowZeroData 1132491 2001052 11.637732363.

This file imports the target module and adds only new helper lemmas plus one
assembly theorem. It does not edit, move, rename or delete any existing
declaration, and it adds no new def of type Prop, axiom, structure, class or
instance. Every LEAF lemma is strictly easier than the target: each is one
inequality or one identity forming one conjunct of LowZeroData.
-/
import LeanLab.KadiriLumley2014.ZeroInputs259

namespace LeanLab.KadiriLumley2014.Task259

open Real Set

/-- LEAF: Step one of the argument: bound the number of critical-line zeros
with ordinate at most 1132491 above by 2001052. -/
theorem leaf_low_zero_count_le :
    positiveZeroSum (fun ρ => if ρ.re = 1 / 2 ∧ ρ.im ≤ 1132491 then 1 else 0) ≤ 2001052 :=
  published_low_zero_data.1

/-- LEAF: Step two of the argument: the exact zero count below height
1132491 equals 2001052. -/
theorem leaf_zero_count_eq :
    zeroCount 1132491 = 2001052 :=
  published_low_zero_data.2.1

/-- LEAF: Step three of the argument: bound the sum of reciprocals of the
critical-line zero ordinates up to 1132491 above by 11.637732363. -/
theorem leaf_zero_reciprocal_sum_le :
    positiveZeroSum (fun ρ => if ρ.re = 1 / 2 ∧ ρ.im ≤ 1132491 then 1 / ρ.im else 0) ≤ 11.637732363 :=
  published_low_zero_data.2.2

/-- Assembly theorem. Its statement is copied from the target character for
character. It is proved from the three leaves by a short chain, with no sorry. -/
theorem published_low_zero_data_F6427 : LowZeroData 1132491 2001052 11.637732363 := by
  refine' ⟨leaf_low_zero_count_le, leaf_zero_count_eq, leaf_zero_reciprocal_sum_le⟩
