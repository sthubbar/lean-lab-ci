/-
Split of the oscillatory arc kernel bound into smaller pieces. Each LEAF is
one identity or one estimate. The assembly rebuilds the sealed statement from
the leaves. AI wrote the Lean code.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_one_root_band_size

namespace LeanLab.KumchevLiu2007.Task972

open Filter Real Complex MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: phase rotation, the first step of the oscillatory kernel estimate.
A complex integral is rotated by a phase so that its norm equals the real
part of the rotated integral, which is the integral of a shifted cosine. -/
theorem leaf_arc_phase_rotation (E : Set ℝ) (hE : MeasurableSet E)
    (hsub : E ⊆ Set.Ioc (0 : ℝ) 1) (t : ℤ) :
    ∃ θ : ℝ,
      ‖∫ α in E, fourier t (α : AddCircle (1 : ℝ))‖ =
        ∫ α in E, Real.cos (2 * Real.pi * (t : ℝ) * α - θ) := by
  sorry

/-- LEAF: pointwise cosine majorant, the second step of the oscillatory
kernel estimate. The integral of the shifted cosine over the measurable set
is at most the integral over the whole unit interval of the positive part of
that cosine, because the positive part dominates the cosine on the set and
is nonnegative outside it. -/
theorem leaf_arc_cosine_pointwise_majorant (E : Set ℝ) (hE : MeasurableSet E)
    (hsub : E ⊆ Set.Ioc (0 : ℝ) 1) (t : ℤ) (θ : ℝ) :
    ∫ α in E, Real.cos (2 * Real.pi * (t : ℝ) * α - θ) ≤
      ∫ α in Set.Ioc (0 : ℝ) 1,
        max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 := by
  sorry

/-- LEAF: unit frequency positive-part integral, the third step of the
oscillatory kernel estimate. When the integer frequency has absolute value
one, the shifted cosine runs through one period on the unit interval, and
the integral of its positive part equals one over pi. -/
theorem leaf_arc_cosine_positive_part_unit (t : ℤ) (ht : |t| = 1) (θ : ℝ) :
    ∫ α in Set.Ioc (0 : ℝ) 1,
      max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 =
        1 / Real.pi := by
  sorry

/-- LEAF: large frequency positive-part integral, the fourth step of the
oscillatory kernel estimate. This records the proposed value of the
positive-part cosine integral when the absolute frequency is at least two,
dividing the single-period value by the absolute frequency. -/
theorem leaf_arc_cosine_positive_part_large (t : ℤ) (ht : 2 ≤ |t|) (θ : ℝ) :
    ∫ α in Set.Ioc (0 : ℝ) 1,
      max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 =
        1 / (Real.pi * ((|t| : ℤ) : ℝ)) := by
  sorry

/-- Assembly of the oscillatory arc kernel bound from the leaves above.
The norm of the integral is written as a shifted cosine integral, dominated
by the positive part of the cosine on the unit interval, and evaluated by the
unit frequency or large frequency leaf according to the absolute value of t. -/
theorem leaf_arc_kernel_nonzero_split (E : Set ℝ) (hE : MeasurableSet E)
    (hsub : E ⊆ Set.Ioc (0 : ℝ) 1) (t : ℤ) (ht : t ≠ 0) :
    ‖∫ α in E, fourier t (α : AddCircle (1 : ℝ))‖ ≤ 1 / (Real.pi * ((|t| : ℤ) : ℝ)) := by
  by_cases h1 : |t| = 1
  · obtain ⟨θ, hθ⟩ := leaf_arc_phase_rotation E hE hsub t
    calc ‖∫ α in E, fourier t (α : AddCircle (1 : ℝ))‖
        = ∫ α in E, Real.cos (2 * Real.pi * (t : ℝ) * α - θ) := hθ
      _ ≤ ∫ α in Set.Ioc (0 : ℝ) 1,
            max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 :=
          leaf_arc_cosine_pointwise_majorant E hE hsub t θ
      _ = 1 / Real.pi := leaf_arc_cosine_positive_part_unit t h1 θ
      _ = 1 / (Real.pi * ((|t| : ℤ) : ℝ)) := by
          rw [h1]
          norm_num
  · have h2 : (2 : ℤ) ≤ |t| := by
      have hpos : (0 : ℤ) < |t| := abs_pos.mpr ht
      omega
    obtain ⟨θ, hθ⟩ := leaf_arc_phase_rotation E hE hsub t
    calc ‖∫ α in E, fourier t (α : AddCircle (1 : ℝ))‖
        = ∫ α in E, Real.cos (2 * Real.pi * (t : ℝ) * α - θ) := hθ
      _ ≤ ∫ α in Set.Ioc (0 : ℝ) 1,
            max (Real.cos (2 * Real.pi * (t : ℝ) * α - θ)) 0 :=
          leaf_arc_cosine_pointwise_majorant E hE hsub t θ
      _ = 1 / (Real.pi * ((|t| : ℤ) : ℝ)) :=
          leaf_arc_cosine_positive_part_large t h2 θ

end LeanLab.KumchevLiu2007.Task972
