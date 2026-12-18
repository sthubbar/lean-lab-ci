import LeanLab.LanguascoPintzZaccagnini2007.JutilaSrc481
import LeanLab.LanguascoPintzZaccagnini2007.ZeroFacts481

namespace LeanLab.LPZ2007

noncomputable section

/-- The bounded-scale case of Jutila 1977 page 46 display 1.8.
The admissible triples lie in one finite box with at most one additional triple at the zeta pole.
The sum of multiplicities over this finite set bounds each subsum.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_bounded_scale864 (D₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε α T Q : ℝ, 0 < ε → 4 / 5 ≤ α → α ≤ 1 → 1 ≤ T →
      Q ^ 2 * T ≤ D₀ → ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  classical
  let R := max 2 D₀
  let hbox := zeroBox_finite481 2 (Real.log 2) R R
  let pole : Σ r : ℕ, DirichletCharacter ℂ r × ℂ := ⟨1, 1, 1⟩
  let B := insert pole hbox.toFinset
  let multiplicity : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → ℝ :=
    fun z => analyticOrderNatAt (Lfun481 z.2.1) z.2.2
  let C := ∑ z ∈ B, multiplicity z
  have hC : 0 ≤ C := Finset.sum_nonneg fun z _ => Nat.cast_nonneg _
  refine ⟨C, hC, ?_⟩
  intro ε α T Q hε hα hα1 hT hD F hF
  by_cases hEmpty : F = ∅
  · rw [hEmpty, Finset.sum_empty]
    exact mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
  have hq₀ : 1 ≤ z₀.1 := (hF z₀ hz₀).1
  have hQ : 1 ≤ Q := (by exact_mod_cast hq₀ : (1 : ℝ) ≤ z₀.1).trans (hF z₀ hz₀).2.1
  have hQQ : Q ≤ Q ^ 2 := by nlinarith [mul_nonneg (zero_le_one.trans hQ) (sub_nonneg.mpr hQ)]
  have hQsq : 1 ≤ Q ^ 2 := hQ.trans hQQ
  have hTD : T ≤ Q ^ 2 * T := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hQsq (zero_le_one.trans hT)
  have hQD : Q ≤ Q ^ 2 * T := hQQ.trans (by
    simpa using mul_le_mul_of_nonneg_left hT (sq_nonneg Q))
  have hR : D₀ ≤ R := le_max_right _ _
  have hsubset : F ⊆ B := by
    intro z hz
    by_cases hPole : z.1 = 1 ∧ z.2.2 = 1
    · rcases z with ⟨r, χ, ρ⟩
      change r = 1 ∧ ρ = 1 at hPole
      rcases hPole with ⟨rfl, rfl⟩
      have hχ : χ = 1 := Subsingleton.elim _ _
      subst χ
      exact Finset.mem_insert_self pole _
    obtain ⟨hr, hqr, hp, hzero, hαz, _, hzT⟩ := hF z hz
    have hr0 : z.1 ≠ 0 := by omega
    have : NeZero z.1 := ⟨hr0⟩
    have hregular : z.2.1 ≠ 1 ∨ z.2.2 ≠ 1 := by
      by_cases hχ : z.2.1 = 1
      · right
        intro hρ
        rw [DirichletCharacter.isPrimitive_def, hχ, DirichletCharacter.conductor_one] at hp
        exact hPole ⟨hp.symm, hρ⟩
      · exact Or.inl hχ
    have hzlt : z.2.2.re < 1 := by
      by_contra! hge
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re z.2.1 hregular hge
        (by simpa [Lfun481, hr0] using hzero)
    have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    refine Finset.mem_insert_of_mem (hbox.mem_toFinset.mpr ⟨hr, hqr.trans (hQD.trans (hD.trans hR)), hp, hzero,
      ?_, hzlt, hzT.trans (hTD.trans (hD.trans hR))⟩)
    change 1 - Real.log 2 / Real.log 2 ≤ z.2.2.re
    rw [div_self hlog]
    linarith
  calc
    ∑ z ∈ F, multiplicity z ≤ C :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun z _ _ => Nat.cast_nonneg _)
    _ ≤ C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
      simpa using mul_le_mul_of_nonneg_left
        (Real.one_le_rpow (hT.trans hTD) (mul_nonneg (by linarith) (sub_nonneg.mpr hα1))) hC

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_bounded_scale864
