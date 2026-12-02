import LeanLab.LanguascoPintzZaccagnini2007.ZeroFacts481

/-!
P0045 journal page 774, display 8. At fixed height a conductor cutoff bounded
independently of X contributes no exceptional zeros for large X.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- A consequence of the shrinking strip in display 8 of journal page 774.
For fixed height and fixed upper conductor bound, the box is eventually empty
below that bound uniformly in the choice of P. -/
theorem zeroBox_eventually_excludes_bounded_conductor758 (H T R : ℝ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ P : ℝ, ∀ z ∈ zeroBox481 X H T P, R < z.1 := by
  let F := zeroBox481 2 (Real.log 2) T R
  have hfin : F.Finite := zeroBox_finite481 _ _ _ _
  obtain ⟨δ, hδ, hδ₁, hgap⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z ∈ F, δ ≤ 1 - z.2.2.re := by
    by_cases hnonempty : F.Nonempty
    · obtain ⟨z, hz, hmin⟩ := Set.exists_min_image F (fun z => 1 - z.2.2.re)
        hfin hnonempty
      have hzlt : z.2.2.re < 1 := hz.2.2.2.2.2.1
      exact ⟨min 1 (1 - z.2.2.re), lt_min zero_lt_one (sub_pos.mpr hzlt),
        min_le_left _ _, fun w hw => (min_le_right _ _).trans (hmin w hw)⟩
    · exact ⟨1, zero_lt_one, le_rfl, fun z hz => (hnonempty ⟨z, hz⟩).elim⟩
  have hlim : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Filter.eventually_ge_atTop (|H| / δ + 1)))
  refine ⟨X₀, fun X hX P z hz => ?_⟩
  have hlog : |H| / δ + 1 ≤ Real.log (X : ℝ) := hX₀ X hX
  have hlogpos : 0 < Real.log (X : ℝ) := by
    have h := div_nonneg (abs_nonneg H) hδ.le
    linarith
  have hδlog : H < δ * Real.log (X : ℝ) := by
    have hleft : δ * (|H| / δ + 1) = |H| + δ := by field_simp
    have h := mul_le_mul_of_nonneg_left hlog hδ.le
    rw [hleft] at h
    linarith [le_abs_self H]
  have hsmall : H / Real.log (X : ℝ) < δ := (div_lt_iff₀ hlogpos).mpr hδlog
  obtain ⟨hr, -, hprim, hzfun, hlower, hupper, hheight⟩ := hz
  by_contra hR
  have hmem : z ∈ F := by
    have hlog₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hlo : 0 ≤ z.2.2.re := by linarith
    have hzero : 1 - Real.log 2 / Real.log ((2 : ℕ) : ℝ) = 0 := by
      norm_num [div_self hlog₂]
    exact ⟨hr, le_of_not_gt hR, hprim, hzfun, hzero.symm ▸ hlo, hupper, hheight⟩
  linarith only [hgap z hmem, hsmall, hlower]

end LeanLab.LPZ2007
