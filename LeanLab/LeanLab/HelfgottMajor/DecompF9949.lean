import LeanLab.HelfgottMajor.SPLIT_leaf_moment_low_mass_lower_half

/-!
Split of the open leaf `leaf_low_mass_lower_half_far_low` of
`SPLIT_leaf_moment_low_mass_lower_half.lean`.

The target bounds the multiplicity weighted squared Gaussian Mellin mass carried by the zeros
`ρ` of `L χ` in the strip `0 < re ρ < 1` with `|im ρ| ≤ 1` that also satisfy `re ρ ≤ 1/4`
and `|im ρ| ≤ 1/2`, by one quarter `Sec45.nTwo / 8` of the squared `L2` energy of the profile,
uniformly in the conductor `q`.

This split cuts the fixed rectangle `0 < re ρ ≤ 1/4`, `|im ρ| ≤ 1/2` into four cells, by the
inner real line `re ρ = 1/8` and by the inner height `|im ρ| = 1/4`:

- the far-low cells: `re ρ ≤ 1/8` with `|im ρ| ≤ 1/4`, and `re ρ ≤ 1/8` with `1/4 < |im ρ| ≤ 1/2`;
- the near-low cells: `1/8 < re ρ ≤ 1/4` with `|im ρ| ≤ 1/4`, and `1/8 < re ρ ≤ 1/4` with
  `1/4 < |im ρ| ≤ 1/2`.

Each cell is one leaf and carries one quarter of the budget, `Sec45.nTwo / 32`; the four
quarters add up to `Sec45.nTwo / 8`.  The real cut at `1/8` separates the part of the
far half-strip that is further from the critical line, where the Mellin profile is expected to
be smaller, from the part adjacent to the `1/4` line, where the difficulty of the far half-strip
sits; the height cut at `1/4` separates the very low part of the band, where the count of the
zeros is what one has, from the upper part of the low band, where the decay of the profile in
the height is what one has.  Neither cut says anything about the number of zeros: both are a
partition of one weighted sum.

The assembly `leaf_low_mass_lower_half_far_low_F9949` below is the pointwise decomposition of
the indicator of `re ρ ≤ 1/4 ∧ |im ρ| ≤ 1/2` into the four cell indicators, carried out on the
finite index set supplied by `leaf_moment_window_finite`; it uses only the four leaves and no
`sorry`.

Degenerate values, checked before the leaves were kept.  A window holding no zero gives the
empty sum `0` on the left of every leaf and of the assembly, which is below the nonnegative
right sides.  The smallest conductor `q = 1` with the trivial character is allowed throughout.
`δ = 0` is allowed, as is a negative `δ`: the profile enters only through the squared norm
`‖gaussianMellin δ ρ‖ ^ 2`, which is nonnegative for every real `δ`, and the summand carries
no other occurrence of `δ`.  `T` does not occur in the target, in the leaves or in the
assembly, so `T ≤ 0`, `T = 0` and `T` huge are the same statement.  A zero with `|im ρ| = 1/4`
falls in the low cell and a zero with `|im ρ| = 1/2` is in the index set by construction, so the
height cut loses no zero; `re ρ = 1/8` falls in the far cells, so the real cut loses no zero
either.  No denominator can vanish: the only divisions are `1/2`, `1/4`, `1/8`, `1/4`, and
`Sec45.nTwo / 32`, and the only coercion is the multiplicity, a natural number, cast to `ℝ`.
-/

namespace LeanLab.HelfgottMajor.DecompJ1153
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b

/-- LEAF. Far-low cell.  The zeros of `L χ` in the strip with `|im ρ| ≤ 1`, `re ρ ≤ 1/8` and
`|im ρ| ≤ 1/4` carry at most one quarter `Sec45.nTwo / 32` of the squared `L2` energy; this is
the part of the far half-strip furthest from the critical line, at a height below `1/4`.  It
says nothing about the cells with `1/8 < re ρ`. -/
theorem leaf_low_mass_lower_half_far_low_low (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator ({ρ | ρ.val.re ≤ 1 / 8} ∩ {ρ | |ρ.val.im| ≤ 1 / 4})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 32 := by
  sorry

/-- LEAF. Far-high cell.  The zeros of `L χ` in the strip with `|im ρ| ≤ 1`, `re ρ ≤ 1/8` and
`1/4 < |im ρ| ≤ 1/2` carry at most one quarter `Sec45.nTwo / 32` of the squared `L2` energy;
here the inner height is large and the decay of the profile in the height is the mechanism
available, on the side of the cut away from the critical line.  It says nothing about the
cells with `1/8 < re ρ`. -/
theorem leaf_low_mass_lower_half_far_low_high (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator ({ρ | ρ.val.re ≤ 1 / 8} ∩ {ρ | 1 / 4 < |ρ.val.im| ∧ |ρ.val.im| ≤ 1 / 2})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 32 := by
  sorry

/-- LEAF. Near-low cell.  The zeros of `L χ` in the strip with `|im ρ| ≤ 1`, `1/8 < re ρ ≤ 1/4`
and `|im ρ| ≤ 1/4` carry at most one quarter `Sec45.nTwo / 32` of the squared `L2` energy; this
is the piece immediately to the left of the `re ρ = 1/4` line, at a height below `1/4`, where
the zeros sit densest.  It says nothing about the cells with `re ρ ≤ 1/8`. -/
theorem leaf_low_mass_lower_half_near_low_low (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 8 < ρ.val.re}) ∩
          {ρ | |ρ.val.im| ≤ 1 / 4})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 32 := by
  sorry

/-- LEAF. Near-high cell.  The zeros of `L χ` in the strip with `|im ρ| ≤ 1`, `1/8 < re ρ ≤ 1/4`
and `1/4 < |im ρ| ≤ 1/2` carry at most one quarter `Sec45.nTwo / 32` of the squared `L2` energy;
here both the inner height is large and the real part sits next to the `re ρ = 1/4` line.  It
says nothing about the cells with `re ρ ≤ 1/8`. -/
theorem leaf_low_mass_lower_half_near_low_high (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 8 < ρ.val.re}) ∩
          {ρ | 1 / 4 < |ρ.val.im| ∧ |ρ.val.im| ≤ 1 / 2})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 32 := by
  sorry

/-- The elementary indicator identity behind the whole split: for any two sets `s`, `t` and any
real valued function `f`, the indicator of `s ∩ t` plus the indicator of `s ∩ tᶜ` is the
indicator of `s`, pointwise.  The proof is the single case distinction on `x ∈ s` and `x ∈ t`,
and it uses no order or size information at all. -/
private theorem ind_inter_compl_add {α : Type*} (s t : Set α) (f : α → ℝ) (x : α) :
    Set.indicator (s ∩ t) f x + Set.indicator (s ∩ tᶜ) f x = Set.indicator s f x := by
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [Set.indicator_apply, hs, ht]

/-- The height cut: on the finite index set, the weighted mass of the part of a set `s` with
`|im ρ| ≤ 1/4` plus the weighted mass of the part with `1/4 < |im ρ| ≤ 1/2` is the weighted
mass of `s` (restricted to `|im ρ| ≤ 1/2`).  This is `ind_inter_compl_add` summed over the
index set, so the two pieces are the two sides of one case distinction and no estimate enters. -/
private theorem split_height_F9949 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ : ℝ)
    [Fintype {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ 1}]
    (s : Set {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ 1}) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator (s ∩ {ρ | |ρ.val.im| ≤ 1 / 4})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
      + (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1},
        Set.indicator (s ∩ {ρ | 1 / 4 < |ρ.val.im| ∧ |ρ.val.im| ≤ 1 / 2})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
      = ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1},
        Set.indicator (s ∩ {ρ | |ρ.val.im| ≤ 1 / 2})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ := by
  classical
  rw [tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro ρ _
  have h : Set.indicator (s ∩ {ρ | |ρ.val.im| ≤ 1 / 4}) (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ
      + Set.indicator (s ∩ {ρ | 1 / 4 < |ρ.val.im| ∧ |ρ.val.im| ≤ 1 / 2}) (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ
      = Set.indicator (s ∩ {ρ | |ρ.val.im| ≤ 1 / 2}) (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ := by
    by_cases hs : ρ ∈ s <;>
    by_cases h₁ : |(ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1}).val.im| ≤ 1 / 4 <;>
    by_cases h₂ : |(ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1}).val.im| ≤ 1 / 2 <;>
    simp_all [Set.indicator_apply, Set.mem_inter_iff, Set.mem_setOf_eq]
    <;>
    (try { contradiction }) <;>
    (try { linarith }) <;>
    (try { norm_num at * <;> linarith })
  rw [h]

/-- The real cut: on the finite index set, the weighted mass of the zeros of the far-low band
with `re ρ ≤ 1/8` plus the weighted mass of those with `1/8 < re ρ ≤ 1/4` is the weighted
mass of the zeros of the far-low band.  This is again `ind_inter_compl_add`, applied with `s`
the far-low band `re ρ ≤ 1/4 ∧ |im ρ| ≤ 1/2` and `t` the far half `re ρ ≤ 1/8`; the far
summand is intersected with the far-low band, which is the target's own restriction, and the
near summand is its complement in it. -/
private theorem split_real_F9949 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ : ℝ)
    [Fintype {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ 1}] :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | ρ.val.re ≤ 1 / 8})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
      + (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1},
        Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | ¬ ρ.val.re ≤ 1 / 8})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
      = ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ 1},
        Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ := by
  classical
  rw [tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro ρ _
  have h : Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | ρ.val.re ≤ 1 / 8})
      (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ
      + Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | ¬ ρ.val.re ≤ 1 / 8})
      (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ
      = Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2})
      (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ := by
    by_cases hs : ρ ∈ ({ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | (ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1}).val.re ≤ 1 / 4} ∩ {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | |(ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1}).val.im| ≤ 1 / 2}) <;>
    by_cases ht : (ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1}).val.re ≤ 1 / 8 <;>
    simp_all [Set.indicator_apply, Set.mem_inter_iff, Set.mem_setOf_eq]
    <;>
    (try { contradiction }) <;>
    (try { linarith }) <;>
    (try { norm_num at * <;> linarith })
  rw [h]

/-- Assembly of the split: cut the far-low band `|im ρ| ≤ 1/2`, `re ρ ≤ 1/4` at the inner line
`re ρ = 1/8`, cut both sides at the inner height `|im ρ| = 1/4`, and bound the four cells by a
quarter `Sec45.nTwo / 32` each; four quarters give `Sec45.nTwo / 8`. -/
theorem leaf_low_mass_lower_half_far_low_F9949 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ 1},
      Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤
    Sec45.nTwo / 8 := by
  classical
  haveI : Fintype {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ 1} := (leaf_moment_window_finite q χ 1).fintype
  have hA := leaf_low_mass_lower_half_far_low_low q χ δ T
  have hB := leaf_low_mass_lower_half_far_low_high q χ δ T
  have hC := leaf_low_mass_lower_half_near_low_low q χ δ T
  have hD := leaf_low_mass_lower_half_near_low_high q χ δ T
  
  -- First split by height: split the far-low band at |im| = 1/4
  have hH1 := split_height_F9949 q χ δ {ρ | ρ.val.re ≤ 1 / 8}
  have hH2 := split_height_F9949 q χ δ ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 8 < ρ.val.re})
  
  -- Then split by real part: split the far-low band at re = 1/8
  have hR := split_real_F9949 q χ δ
  
  -- Simplify the set expressions
  have h1 : ({ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | ρ.val.re ≤ 1 / 8} ∩ {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | |ρ.val.im| ≤ 1 / 4})
      = {ρ | ρ.val.re ≤ 1 / 8} ∩ {ρ | |ρ.val.im| ≤ 1 / 4} := by
    ext x
    simp [Set.mem_inter_iff, Set.mem_setOf_eq]
    <;> aesop
  
  have h2 : ({ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | ρ.val.re ≤ 1 / 8} ∩ {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | 1 / 4 < |ρ.val.im| ∧ |ρ.val.im| ≤ 1 / 2})
      = {ρ | ρ.val.re ≤ 1 / 8} ∩ {ρ | 1 / 4 < |ρ.val.im| ∧ |ρ.val.im| ≤ 1 / 2} := by
    ext x
    simp [Set.mem_inter_iff, Set.mem_setOf_eq]
    <;> aesop
  
  have h3 : ({ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | ρ.val.re ≤ 1 / 4 ∧ 1 / 8 < ρ.val.re} ∩ {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | |ρ.val.im| ≤ 1 / 4})
      = ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 8 < ρ.val.re}) ∩ {ρ | |ρ.val.im| ≤ 1 / 4} := by
    ext x
    simp [Set.mem_inter_iff, Set.mem_setOf_eq]
    <;> aesop
  
  have h4 : ({ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | ρ.val.re ≤ 1 / 4 ∧ 1 / 8 < ρ.val.re} ∩ {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | 1 / 4 < |ρ.val.im| ∧ |ρ.val.im| ≤ 1 / 2})
      = ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 8 < ρ.val.re}) ∩ {ρ | 1 / 4 < |ρ.val.im| ∧ |ρ.val.im| ≤ 1 / 2} := by
    ext x
    simp [Set.mem_inter_iff, Set.mem_setOf_eq]
    <;> aesop
  
  -- Rewrite the height splits with the simplified sets
  have hH1' := congr_arg (fun x => x) hH1
  have hH2' := congr_arg (fun x => x) hH2
  rw [h1] at hH1'
  rw [h2] at hH1'
  rw [h3] at hH2'
  rw [h4] at hH2'
  
  -- Simplify the real split
  have hR' := congr_arg (fun x => x) hR
  have h5 : ({ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | ρ.val.re ≤ 1 / 4 ∧ |ρ.val.im| ≤ 1 / 2 ∧ ρ.val.re ≤ 1 / 8})
      = {ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | ρ.val.re ≤ 1 / 8} := by
    ext x
    simp [Set.mem_inter_iff, Set.mem_setOf_eq]
    <;> aesop
  have h6 : ({ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1} | ρ.val.re ≤ 1 / 4 ∧ |ρ.val.im| ≤ 1 / 2 ∧ ¬ρ.val.re ≤ 1 / 8})
      = {ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | 1 / 8 < ρ.val.re} := by
    ext x
    simp [Set.mem_inter_iff, Set.mem_setOf_eq]
    <;>
    (try { constructor <;> intro h <;>
      (try { cases h <;> simp_all [not_le] <;> linarith }) }) <;>
    aesop
  
  rw [h5] at hR'
  rw [h6] at hR'
  
  -- Now we need to connect the height splits with the real split
  -- The height splits give us the sum over re ≤ 1/8 (split by height) and the sum over 1/8 < re ≤ 1/4 (split by height)
  -- The real split gives us the sum over re ≤ 1/4, |im| ≤ 1/2 = sum over re ≤ 1/8 + sum over 1/8 < re ≤ 1/4
  -- We need to show that the sum over re ≤ 1/8, |im| ≤ 1/2 = sum over re ≤ 1/8, |im| ≤ 1/4 + sum over re ≤ 1/8, 1/4 < |im| ≤ 1/2
  -- And similarly for 1/8 < re ≤ 1/4
  
  -- The height splits already give us exactly what we need:
  -- hH1': sum over re ≤ 1/8, |im| ≤ 1/4 + sum over re ≤ 1/8, 1/4 < |im| ≤ 1/2 = sum over re ≤ 1/8, |im| ≤ 1/2
  -- hH2': sum over 1/8 < re ≤ 1/4, |im| ≤ 1/4 + sum over 1/8 < re ≤ 1/4, 1/4 < |im| ≤ 1/2 = sum over 1/8 < re ≤ 1/4, |im| ≤ 1/2
  
  -- The real split gives: sum over re ≤ 1/8, |im| ≤ 1/2 + sum over 1/8 < re ≤ 1/4, |im| ≤ 1/2 = sum over re ≤ 1/4, |im| ≤ 1/2
  
  -- So we can use hH1' and hH2' to bound the two parts of hR'
  have h7 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
      Set.indicator ({ρ | ρ.val.re ≤ 1 / 8} ∩ {ρ | |ρ.val.im| ≤ 1 / 4})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤ Sec45.nTwo / 32 := by
    simpa [h1] using hA
  
  have h8 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
      Set.indicator ({ρ | ρ.val.re ≤ 1 / 8} ∩ {ρ | 1 / 4 < |ρ.val.im| ∧ |ρ.val.im| ≤ 1 / 2})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤ Sec45.nTwo / 32 := by
    simpa [h2] using hB
  
  have h9 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
      Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 8 < ρ.val.re}) ∩ {ρ | |ρ.val.im| ≤ 1 / 4})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤ Sec45.nTwo / 32 := by
    simpa [h3] using hC
  
  have h10 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
      Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 8 < ρ.val.re}) ∩ {ρ | 1 / 4 < |ρ.val.im| ∧ |ρ.val.im| ≤ 1 / 2})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤ Sec45.nTwo / 32 := by
    simpa [h4] using hD
  
  -- From hH1': sum(re ≤ 1/8, |im| ≤ 1/4) + sum(re ≤ 1/8, 1/4 < |im| ≤ 1/2) = sum(re ≤ 1/8, |im| ≤ 1/2)
  -- From hH2': sum(1/8 < re ≤ 1/4, |im| ≤ 1/4) + sum(1/8 < re ≤ 1/4, 1/4 < |im| ≤ 1/2) = sum(1/8 < re ≤ 1/4, |im| ≤ 1/2)
  -- From hR': sum(re ≤ 1/8, |im| ≤ 1/2) + sum(1/8 < re ≤ 1/4, |im| ≤ 1/2) = sum(re ≤ 1/4, |im| ≤ 1/2)
  
  -- So sum(re ≤ 1/4, |im| ≤ 1/2) = sum(re ≤ 1/8, |im| ≤ 1/4) + sum(re ≤ 1/8, 1/4 < |im| ≤ 1/2) + sum(1/8 < re ≤ 1/4, |im| ≤ 1/4) + sum(1/8 < re ≤ 1/4, 1/4 < |im| ≤ 1/2)
  -- ≤ Sec45.nTwo / 32 + Sec45.nTwo / 32 + Sec45.nTwo / 32 + Sec45.nTwo / 32 = Sec45.nTwo / 8
  
  have h11 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
      Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2})
        (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) ≤ Sec45.nTwo / 8 := by
    have h12 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
        Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
        = (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
            Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | ρ.val.re ≤ 1 / 8})
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
          + (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
              Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | ¬ ρ.val.re ≤ 1 / 8})
                (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) := by
      linarith [hR']
    rw [h12]
    have h13 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
        Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | ρ.val.re ≤ 1 / 8})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
        = (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
            Set.indicator ({ρ | ρ.val.re ≤ 1 / 8} ∩ {ρ | |ρ.val.im| ≤ 1 / 4})
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
          + (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
              Set.indicator ({ρ | ρ.val.re ≤ 1 / 8} ∩ {ρ | 1 / 4 < |ρ.val.im| ∧ |ρ.val.im| ≤ 1 / 2})
                (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) := by
      have h14 := hH1'
      -- Need to show that the set {ρ | ρ.val.re ≤ 1/4} ∩ {ρ | |ρ.val.im| ≤ 1/2} ∩ {ρ | ρ.val.re ≤ 1/8}
      -- equals {ρ | ρ.val.re ≤ 1/8} ∩ {ρ | |ρ.val.im| ≤ 1/2}
      -- But we have it split by height, so we need to use the fact that {ρ | |ρ.val.im| ≤ 1/2} = {ρ | |ρ.val.im| ≤ 1/4} ∪ {ρ | 1/4 < |ρ.val.im| ≤ 1/2}
      -- Actually hH1' already gives us the split by height for the set {ρ | ρ.val.re ≤ 1/8}
      -- And we need to relate {ρ | ρ.val.re ≤ 1/4} ∩ {ρ | |ρ.val.im| ≤ 1/2} ∩ {ρ | ρ.val.re ≤ 1/8} to {ρ | ρ.val.re ≤ 1/8} ∩ {ρ | |ρ.val.im| ≤ 1/2}
      -- Since {ρ | ρ.val.re ≤ 1/4} ∩ {ρ | ρ.val.re ≤ 1/8} = {ρ | ρ.val.re ≤ 1/8}
      -- So {ρ | ρ.val.re ≤ 1/4} ∩ {ρ | |ρ.val.im| ≤ 1/2} ∩ {ρ | ρ.val.re ≤ 1/8} = {ρ | ρ.val.re ≤ 1/8} ∩ {ρ | |ρ.val.im| ≤ 1/2}
      have h15 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
          Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | ρ.val.re ≤ 1 / 8})
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
          = (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
              Set.indicator ({ρ | ρ.val.re ≤ 1 / 8} ∩ {ρ | |ρ.val.im| ≤ 1 / 2})
                (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) := by
        congr with ρ
        simp [Set.indicator_apply, Set.mem_inter_iff, Set.mem_setOf_eq]
        <;>
        (try { constructor <;> intro h <;>
          (try { cases h <;> simp_all [not_le] <;> linarith }) }) <;>
        aesop
      rw [h15]
      linarith
    rw [h13]
    have h14 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
        Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | ¬ ρ.val.re ≤ 1 / 8})
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
        = (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
            Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 8 < ρ.val.re}) ∩ {ρ | |ρ.val.im| ≤ 1 / 4})
              (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
          + (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
              Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 8 < ρ.val.re}) ∩ {ρ | 1 / 4 < |ρ.val.im| ∧ |ρ.val.im| ≤ 1 / 2})
                (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) := by
      have h15 := hH2'
      have h16 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
          Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | ¬ ρ.val.re ≤ 1 / 8})
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
          = (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
              Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | 1 / 8 < ρ.val.re})
                (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) := by
        congr with ρ
        simp [Set.indicator_apply, Set.mem_inter_iff, Set.mem_setOf_eq]
        <;>
        (try { constructor <;> intro h <;>
          (try { cases h <;> simp_all [not_le] <;> linarith }) }) <;>
        aesop
      rw [h16]
      -- Now we need to relate {ρ | ρ.val.re ≤ 1/4} ∩ {ρ | |ρ.val.im| ≤ 1/2} ∩ {ρ | 1/8 < ρ.val.re}
      -- to ({ρ | ρ.val.re ≤ 1/4} ∩ {ρ | 1/8 < ρ.val.re}) ∩ {ρ | |ρ.val.im| ≤ 1/2}
      -- which is the same set
      have h17 : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
          Set.indicator ({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | |ρ.val.im| ≤ 1 / 2} ∩ {ρ | 1 / 8 < ρ.val.re})
            (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ)
          = (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 1},
              Set.indicator (({ρ | ρ.val.re ≤ 1 / 4} ∩ {ρ | 1 / 8 < ρ.val.re}) ∩ {ρ | |ρ.val.im| ≤ 1 / 2})
                (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ ^ 2) ρ) := by
        congr with ρ
        simp [Set.indicator_apply, Set.mem_inter_iff, Set.mem_setOf_eq]
        <;>
        (try { constructor <;> intro h <;>
          (try { cases h <;> simp_all [not_le] <;> linarith }) }) <;>
        aesop
      rw [h17]
      -- Now we use the height split for this set
      linarith
    rw [h14]
    linarith
  
  exact h11

end LeanLab.HelfgottMajor.DecompJ1153