import LeanLab.HelfgottMajor.ZetaFirstGlobal748

/-!
The first zeta zero used in Helfgott Part I page 86 just after display 3.95.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroWindow757
open ZeroCount1623 Complex

/-- The half weighted zeta count is zero through 14.134. -/
theorem book_count_eq_zero_before_first (χ : DirichletCharacter ℂ 1) {T : ℝ}
    (hT : T ≤ 14.134) : bookCount χ T = 0 := by
  unfold bookCount
  apply Finset.sum_eq_zero
  intro ρ hρ
  obtain ⟨hz, hre0, hre1, him⟩ :=
    (stripZeros_finite χ T).mem_toFinset.mp (Finset.mem_filter.mp hρ).1
  rw [DirichletCharacter.LFunction_modOne_eq] at hz
  exact (not_lt_of_ge (him.trans hT) (zeta_all_ordinates_first_bound hz hre0 hre1)).elim

/-- The half weighted modulus one count through height 14.2, with its step at the first zero. -/
theorem book_count_first_zero_step (χ : DirichletCharacter ℂ 1) :
    ∃ t : ℝ, 14.134 < t ∧ t < 14.135 ∧
      ∀ T : ℝ, T ≤ 14.2 →
        bookCount χ T = if T < t then 0 else if T = t then (1 / 2 : ℝ) else 1 := by
  classical
  obtain ⟨t, ht0, ht1, hz, ho, hu⟩ := zeta_first_strip_zero_global
  let z : ℂ := 1 / 2 + (t : ℂ) * I
  have hzre : z.re = 1 / 2 := by simp [z, Complex.add_re, Complex.mul_re]
  have hzim : z.im = t := by simp [z, Complex.add_im, Complex.mul_im]
  have htp : 0 < t := by linarith
  refine ⟨t, ht0, ht1, ?_⟩
  intro T hT
  let F := (stripZeros_finite χ T).toFinset.filter (fun ρ => 0 ≤ ρ.im)
  have hzχ : DirichletCharacter.LFunction χ z = 0 := by
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact hz
  have hm : mult χ z = 1 := by
    unfold mult
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact ho
  have hsub : F ⊆ {z} := by
    intro ρ hρ
    obtain ⟨hρmem, hρim⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hρz, hρ0, hρ1, hρabs⟩ := (stripZeros_finite χ T).mem_toFinset.mp hρmem
    rw [DirichletCharacter.LFunction_modOne_eq] at hρz
    have hρpos : 0 < ρ.im := by
      have hn := zeta_all_ordinates_first_bound hρz hρ0 hρ1
      rw [abs_of_nonneg hρim] at hn
      linarith
    rw [abs_of_pos hρpos] at hρabs
    exact Finset.mem_singleton.mpr (hu ρ hρz hρ0 hρ1 hρpos (hρabs.trans hT))
  change (∑ ρ ∈ F, halfWeight T ρ.im * (mult χ ρ : ℝ)) = _
  by_cases ht : T < t
  · have hF : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun ρ hρ => by
      obtain rfl := Finset.mem_singleton.mp (hsub hρ)
      have hh := ((stripZeros_finite χ T).mem_toFinset.mp (Finset.mem_filter.mp hρ).1).2.2.2
      rw [hzim, abs_of_pos htp] at hh
      exact (not_le_of_gt ht) hh)
    simp [hF, ht]
  · have hzmem : z ∈ F := Finset.mem_filter.mpr
      ⟨(stripZeros_finite χ T).mem_toFinset.mpr
        ⟨hzχ, by rw [hzre]; norm_num, by rw [hzre]; norm_num,
          by rw [hzim, abs_of_pos htp]; exact le_of_not_gt ht⟩,
        by rw [hzim]; exact htp.le⟩
    have hF : F = {z} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hzmem)
    rw [hF, Finset.sum_singleton, hzim, hm, ite_eq_right ht]
    by_cases he : T = t
    · subst T
      norm_num [halfWeight]
    · have hne : t ≠ T := Ne.symm he
      norm_num [halfWeight, he, hne, htp.ne']

end LeanLab.HelfgottMajor.BookZeroWindow757
