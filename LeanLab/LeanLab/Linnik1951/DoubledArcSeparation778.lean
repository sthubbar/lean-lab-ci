/-
P0093 page 166. Overlap of doubled arcs at distinct reduced rational centres.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Geometry491

namespace LeanLab.Linnik1951

/-- P0093 page 166 before equation 9.1. If doubled arcs at distinct reduced
rational centres meet, the larger denominator is at least one fourth of tau. -/
theorem doubled_arcs_overlap_denominator778 (r s : ℚ) (hrs : r ≠ s) (τ : ℝ)
    (h : (Set.Icc ((r : ℝ) - 2 / ((r.den : ℝ) * τ)) ((r : ℝ) + 2 / ((r.den : ℝ) * τ)) ∩
      Set.Icc ((s : ℝ) - 2 / ((s.den : ℝ) * τ)) ((s : ℝ) + 2 / ((s.den : ℝ) * τ))).Nonempty) :
    τ / 4 ≤ max (r.den : ℝ) (s.den : ℝ) := by
  by_contra! hτ
  have hsum : (r.den : ℝ) + s.den < τ / 2 := by
    linarith [le_max_left (r.den : ℝ) (s.den : ℝ), le_max_right (r.den : ℝ) (s.den : ℝ)]
  have hdet : r.num * (s.den : ℤ) - s.num * (r.den : ℤ) ≠ 0 :=
    sub_ne_zero.mpr (fun heq => hrs (Rat.eq_iff_mul_eq_mul.mpr heq))
  have hd := rational_arcs_disjoint491 r.num s.num r.den s.den r.den_pos s.den_pos hdet
    (τ / 2) hsum
  have radius (q : ℕ) : 1 / ((q : ℝ) * (τ / 2)) = 2 / ((q : ℝ) * τ) := by
    rw [← mul_div_assoc, div_div_eq_mul_div, one_mul]
  simp only [radius, ← Rat.cast_def] at hd
  rcases h with ⟨x, hxr, hxs⟩
  exact Set.disjoint_left.mp hd hxr hxs


end LeanLab.Linnik1951
