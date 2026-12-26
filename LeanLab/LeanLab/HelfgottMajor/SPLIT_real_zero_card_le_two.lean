import LeanLab.HelfgottMajor.SPLIT_at_most_two_real_zeros_in_strip

namespace LeanLab.HelfgottMajor.DecompF10073
open Real DecompJ1153
open LeanLab.HelfgottMajor.Decomp388a

/-- LEAF: At most one real zero of the L function of chi in the critical strip, up to the cutoff height, has real part strictly greater than one half. This is the right half count step: two distinct real zeros above one half would reflect through the functional equation and already exceed the two zero budget. -/
theorem real_zero_right_half_card_le_one (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    ((((ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset.filter
      (fun ρ => ρ.im = 0)).filter (fun ρ => (1 / 2 : ℝ) < ρ.re)).card) ≤ 1 := by
  sorry

/-- LEAF: At most one real zero of the L function of chi in the critical strip, up to the cutoff height, has real part strictly less than one half. This is the left half count step: the lower half of the strip contributes at most one point, mirroring the right half. -/
theorem real_zero_left_half_card_le_one (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    ((((ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset.filter
      (fun ρ => ρ.im = 0)).filter (fun ρ => ρ.re < (1 / 2 : ℝ))).card) ≤ 1 := by
  sorry

/-- LEAF: If the L function of chi vanishes at the central point one half, then no real zero in the critical strip up to the cutoff has real part strictly greater than one half. This is the right half exclusivity step: a central zero and a right half real zero cannot coexist, so the central point never adds a third point. -/
theorem real_zero_center_excludes_right_half (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive)
    (h0 : DirichletCharacter.LFunction χ (1 / 2 : ℂ) = 0) :
    (((ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset.filter
      (fun ρ => ρ.im = 0)).filter (fun ρ => (1 / 2 : ℝ) < ρ.re)) = ∅ := by
  sorry

/-- LEAF: If the L function of chi vanishes at the central point one half, then no real zero in the critical strip up to the cutoff has real part strictly less than one half. This is the left half exclusivity step, companion to the right half exclusion, so both open halves are empty whenever the center is present. -/
theorem real_zero_center_excludes_left_half (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive)
    (h0 : DirichletCharacter.LFunction χ (1 / 2 : ℂ) = 0) :
    (((ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset.filter
      (fun ρ => ρ.im = 0)).filter (fun ρ => ρ.re < (1 / 2 : ℝ))) = ∅ := by
  sorry

/-- Assembly: the exact target statement follows from the four leaves by splitting the real zeros into the left half, the central point one half, and the right half of the crucial strip. -/
theorem real_zero_card_le_two_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) : (((ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset.filter (fun ρ => ρ.im = 0)).card) ≤ 2 := by
  classical
  let F : Finset ℂ := (ZeroCount1623.stripZeros_finite χ
    (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset.filter (fun ρ => ρ.im = 0)
  let L : Finset ℂ := F.filter (fun ρ => ρ.re < (1 / 2 : ℝ))
  let C : Finset ℂ := F.filter (fun ρ => ρ.re = (1 / 2 : ℝ))
  let R : Finset ℂ := F.filter (fun ρ => (1 / 2 : ℝ) < ρ.re)
  change F.card ≤ 2
  have hLcard : L.card ≤ 1 := by
    dsimp [L, F]
    exact real_zero_left_half_card_le_one q χ hχ
  have hRcard : R.card ≤ 1 := by
    dsimp [R, F]
    exact real_zero_right_half_card_le_one q χ hχ
  have hCsub : C ⊆ ({((1 / 2 : ℝ) : ℂ)} : Finset ℂ) := by
    intro ρ hρ
    rw [Finset.mem_singleton]
    have hρF : ρ ∈ F := (Finset.mem_filter.mp hρ).1
    have hre : ρ.re = (1 / 2 : ℝ) := (Finset.mem_filter.mp hρ).2
    have him : ρ.im = 0 := (Finset.mem_filter.mp hρF).2
    apply Complex.ext
    · simpa using hre
    · simpa using him
  have hCcard : C.card ≤ 1 := by
    have := Finset.card_le_card hCsub
    simpa using this
  have hcover : F ⊆ L ∪ C ∪ R := by
    intro ρ hρ
    simp only [Finset.mem_union]
    rcases lt_trichotomy ρ.re (1 / 2 : ℝ) with hlt | heq | hgt
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hρ, hlt⟩))
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hρ, heq⟩))
    · exact Or.inr (Finset.mem_filter.mpr ⟨hρ, hgt⟩)
  by_cases hCempty : C = ∅
  · have hsub : F ⊆ L ∪ R := by
      intro ρ hρ
      have h := hcover hρ
      simp only [Finset.mem_union] at h ⊢
      rcases h with (hL | hC) | hR
      · exact Or.inl hL
      · rw [hCempty] at hC
        simp at hC
      · exact Or.inr hR
    have hcard : F.card ≤ 2 := by
      calc F.card ≤ (L ∪ R).card := Finset.card_le_card hsub
        _ ≤ L.card + R.card := Finset.card_union_le L R
        _ ≤ 2 := by omega
    exact hcard
  · obtain ⟨ρ0, hρ0C⟩ := Finset.nonempty_iff_ne_empty.mpr hCempty
    have hρ0F : ρ0 ∈ F := (Finset.mem_filter.mp hρ0C).1
    have hre0 : ρ0.re = (1 / 2 : ℝ) := (Finset.mem_filter.mp hρ0C).2
    have him0 : ρ0.im = 0 := (Finset.mem_filter.mp hρ0F).2
    have hρ0eq : ρ0 = ((1 / 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simpa using hre0
      · simpa using him0
    have hstrip0 : ρ0 ∈ ZeroCount1623.stripZeros χ
        (2 * π * exp 1 * exp 1 * exp 1 / q) := by
      have hmem : ρ0 ∈ (ZeroCount1623.stripZeros_finite χ
          (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset :=
        (Finset.mem_filter.mp hρ0F).1
      exact (ZeroCount1623.stripZeros_finite χ _).mem_toFinset.mp hmem
    have hz0 : DirichletCharacter.LFunction χ (1 / 2 : ℂ) = 0 := by
      have hz := hstrip0.1
      have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      rw [hρ0eq, hcast] at hz
      exact hz
    have hLempty : L = ∅ := by
      dsimp [L, F]
      exact real_zero_center_excludes_left_half q χ hχ hz0
    have hRempty : R = ∅ := by
      dsimp [R, F]
      exact real_zero_center_excludes_right_half q χ hχ hz0
    have hsubC : F ⊆ C := by
      intro ρ hρ
      rcases lt_trichotomy ρ.re (1 / 2 : ℝ) with hlt | heq | hgt
      · have : ρ ∈ L := Finset.mem_filter.mpr ⟨hρ, hlt⟩
        rw [hLempty] at this
        simp at this
      · exact Finset.mem_filter.mpr ⟨hρ, heq⟩
      · have : ρ ∈ R := Finset.mem_filter.mpr ⟨hρ, hgt⟩
        rw [hRempty] at this
        simp at this
    have hcard : F.card ≤ C.card := Finset.card_le_card hsubC
    exact hcard.trans (hCcard.trans (by norm_num))

end LeanLab.HelfgottMajor.DecompF10073
