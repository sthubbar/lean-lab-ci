import LeanLab.KumchevLiu2007.P09NonprincipalFactorFourthLeaves_t372

/-!
Split of the sealed OPEN leaf `leaf_P09_factor_fourth_offdiag_t372` of
KumchevLiu2007. The off-diagonal oscillatory fourth-moment estimate is cut
into the algebraic expansion of the fourth moment into its diagonal and
strictly off-diagonal parts, and two frequency-range estimates for the
middle band and the upper band. The assembly splits the symmetric band at
the high cutoff and adds the two quarter budgets.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of `leaf_P09_factor_fourth_offdiag_t372`: the pointwise
algebraic expansion of the fourth power of the twisted prime factor
polynomial. For a finite set `S` of primes, a character `χ` and a frequency
`t`, the fourth power of `logPolynomial S (fun p => χ p) t` is the diagonal
sum over equal products plus the real part of the strictly off-diagonal
double exponential sum. This is an identity with no analytic input. -/
theorem leaf_P09_offdiag_expansion_t372 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
        (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re =
    ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
      ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0 := by
  exact p09_factor_fourth_weighted_expansion_t959 S hS (fun p => χ p) t

/-- LEAF. Step 2 of `leaf_P09_factor_fourth_offdiag_t372`: the middle-band
estimate on frequencies `P ^ 64 / 2 ≤ |t| ≤ T'`. The expanded fourth moment
minus its equal-product diagonal is bounded by a quarter of the target
budget `Y * P ^ (-12 : ℤ) / 2` over this smaller frequency range. -/
theorem leaf_P09_offdiag_middle_band_t372 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
              ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
                if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
            Y * P ^ (-12 : ℤ) / 4 := by
  sorry

/-- LEAF. Step 3 of `leaf_P09_factor_fourth_offdiag_t372`: the upper-band
estimate on frequencies `P ^ 64 / 2 ≤ |t|`, `T' < |t| ≤ 2 * T'`. The
expanded fourth moment minus its equal-product diagonal is bounded by a
quarter of the target budget over the upper part of the frequency range,
where T' is the high cutoff. -/
theorem leaf_P09_offdiag_upper_band_t372 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ T' < |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
              ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
                if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
            Y * P ^ (-12 : ℤ) / 4 := by
  sorry

/-- Assembly of `leaf_P09_factor_fourth_offdiag_t372` from the expansion
leaf and the two band estimates. The frequency band splits into the middle
band up to `T'` and the upper band above `T'`, and the two quarter budgets
add to the half budget. -/
theorem leaf_P09_factor_fourth_offdiag_t372_split (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
              if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
                (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
                  LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
                  star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re) ≤
            Y * P ^ (-12 : ℤ) / 2 := by
  obtain ⟨X₁, h₁⟩ := Filter.eventually_atTop.mp
    (leaf_P09_offdiag_middle_band_t372 B ε hB hε hε')
  obtain ⟨X₂, h₂⟩ := Filter.eventually_atTop.mp
    (leaf_P09_offdiag_upper_band_t372 B ε hB hε hε')
  refine Filter.eventually_atTop.mpr ⟨max X₁ X₂, ?_⟩
  intro X hX
  have hX₁ : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX₂ : X₂ ≤ X := (le_max_right _ _).trans hX
  dsimp only
  intro q hq hqP χ hχ
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T' := highCutoff Y P * P ^ 2
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let F : ℝ → ℝ := fun t =>
    ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
      ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0
  let G : ℝ → ℝ := fun t =>
    (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
        (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re
  let band : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'}
  let inner : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ T'}
  let outer : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ T' < |t| ∧ |t| ≤ 2 * T'}
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  have hGF : ∀ t : ℝ, G t = F t := by
    intro t
    exact leaf_P09_offdiag_expansion_t372 S hS q χ t
  have hinner_meas : MeasurableSet inner := by
    have hset : inner = (fun t : ℝ => |t|) ⁻¹' Icc (P ^ (64 : ℕ) / 2) T' := by
      ext t; simp [inner, Set.mem_Icc]
    rw [hset]
    exact measurableSet_Icc.preimage continuous_abs.measurable
  have houter_meas : MeasurableSet outer := by
    have hset : outer = (fun t : ℝ => |t|) ⁻¹'
        (Ioi T' ∩ Ici (P ^ (64 : ℕ) / 2) ∩ Iic (2 * T')) := by
      ext t; simp [outer, and_left_comm, and_comm]
    rw [hset]
    exact MeasurableSet.preimage
      (measurableSet_Ioi.inter measurableSet_Ici |>.inter measurableSet_Iic)
      continuous_abs.measurable
  have hdisj : Disjoint inner outer := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have h1 : |t| ≤ T' := ht1.2
    have h2 : T' < |t| := ht2.2.1
    linarith
  have hband_union : band = inner ∪ outer := by
    ext t
    simp only [band, inner, outer, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hle : |t| ≤ T'
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨h1, lt_of_not_ge hle, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · have hT : 0 ≤ T' := le_trans (abs_nonneg t) h2
        exact ⟨h1, by linarith⟩
      · exact ⟨h1, h3⟩
  have hinner_band : inner ⊆ band := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    have hT : 0 ≤ T' := le_trans (abs_nonneg t) ht.2
    linarith [ht.2, hT]
  have houter_band : outer ⊆ band := by
    intro t ht
    exact ⟨ht.1, ht.2.2⟩
  have hFcont : Continuous F := by
    have hpoly : Continuous (fun t : ℝ => logPolynomial S (fun p => χ p) t) := by
      unfold logPolynomial
      refine continuous_finsetSum _ ?_
      intro m hm
      refine continuous_const.mul ?_
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
    have hpow : Continuous (fun t : ℝ => ‖logPolynomial S (fun p => χ p) t‖ ^ 4) :=
      (hpoly.norm).pow 4
    dsimp only [F]
    exact hpow.sub continuous_const
  have hintIcc : IntegrableOn F (Icc (-(2 * T')) (2 * T')) :=
    hFcont.integrableOn_Icc
  have hband_subIcc : band ⊆ Icc (-(2 * T')) (2 * T') := by
    intro t ht
    refine ⟨?_, le_trans (le_abs_self t) ht.2⟩
    have hneg : -|t| ≤ t := neg_abs_le t
    linarith [abs_nonneg t, ht.2]
  have hbandInt : IntegrableOn F band := hintIcc.mono_set hband_subIcc
  have hinnerInt : IntegrableOn F inner := hbandInt.mono_set hinner_band
  have houterInt : IntegrableOn F outer := hbandInt.mono_set houter_band
  have hEqIntegral : (∫ t in band, G t) = ∫ t in band, F t :=
    setIntegral_congr_fun (by
      have hset : band = (fun t : ℝ => |t|) ⁻¹' Icc (P ^ (64 : ℕ) / 2) (2 * T') := by
        ext t; simp [band, Set.mem_Icc]
      rw [hset]
      exact measurableSet_Icc.preimage continuous_abs.measurable)
      (fun t _ => hGF t)
  have hSplit : (∫ t in band, F t) =
      (∫ t in inner, F t) + (∫ t in outer, F t) := by
    rw [hband_union]
    exact setIntegral_union hdisj houter_meas hinnerInt houterInt
  change (∫ t in band, G t) ≤ Y * P ^ (-12 : ℤ) / 2
  rw [hEqIntegral, hSplit]
  have hi : (∫ t in inner, F t) ≤ Y * P ^ (-12 : ℤ) / 4 :=
    h₁ X hX₁ q hq hqP χ hχ
  have ho : (∫ t in outer, F t) ≤ Y * P ^ (-12 : ℤ) / 4 :=
    h₂ X hX₂ q hq hqP χ hχ
  calc (∫ t in inner, F t) + (∫ t in outer, F t)
      ≤ Y * P ^ (-12 : ℤ) / 4 + Y * P ^ (-12 : ℤ) / 4 := add_le_add hi ho
    _ = Y * P ^ (-12 : ℤ) / 2 := by ring

end

end LeanLab.KumchevLiu2007.BlockSplit628
