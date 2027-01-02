/-!
# Retired split of `zero_free_region_near_real_axis`

This file held six sorried leaves, one for each part of the region `0 < Re ρ < 1`,
`0 < |Im ρ| < (1 / 10) / log q`, and an assembly by case analysis. The split was retired on
2027-01-01 and the leaves were removed. The parent is unchanged in DecompF10073.lean.

* `split_leaf_left_half_neg_im` and `split_leaf_left_half_pos_im` are false as stated. The left
  half contains the line `Re ρ = 1 / 2`. For `q = 101` and the primitive character with
  `χ 2 = exp (2 π i * 15 / 100)` there is a zero at height `-5.5425064e-5`, and the bound
  `(1 / 10) / log 101` is above `0.0216`. The inverse character has the mirror zero. This was
  checked by computation with 40 digits and is not a Lean proof.
* The same zero refutes the parent, which was already retired as false on 2026-12-27.
* The four leaves for `1 / 2 < Re ρ` follow from the Generalized Riemann Hypothesis. No proof is
  known for the whole range `1 / 2 < Re ρ < 1` with an explicit height. Their only use was the
  assembly of the false parent.

AI wrote this file. Binary Goldbach is open.
-/
