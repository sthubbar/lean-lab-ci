import LeanLab.KumchevLiu2007.SPLIT_leaf_P09_factor_fourth_offdiag_t372

/-!
Split of the sealed OPEN leaf `leaf_P09_offdiag_middle_band_t372` of
KumchevLiu2007. The middle-band fourth-moment estimate is cut into the pointwise
expansion into the strictly off-diagonal exponential double sum, the eventual
comparison of the cutoff `P ^ 64` with the high cutoff `T'`, and the lower and
upper pieces of the frequency band split at `P ^ 64`, each carrying half of the
middle-band budget.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Pointwise algebraic expansion of the middle-band integrand: for a
finite set `S` of primes, a character `χ` and a frequency `t`, the difference
between the fourth power of `logPolynomial S (fun p => χ p) t` and the
equal-product diagonal norm-square sum is the real part of the strictly
off-diagonal double exponential sum. -/
theorem leaf_P09_middle_band_expansion_t372_m7q3 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
        (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re =
    ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
      ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0 := by
  sorry

/-- LEAF. Eventual cutoff ordering for the middle band: the split frequency
`P ^ 64` eventually lies below the high cutoff `T' = highCutoff Y P * P ^ 2`.
This isolates the elementary growth comparison between the logarithmic cutoff
and the polynomial window cutoff. -/
theorem leaf_P09_middle_band_cutoff_le_t372_m7q3 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      P ^ (64 : ℕ) ≤ T' := by
  sorry

/-- LEAF. Lower piece of the middle-band estimate: eventually, for every
primitive character of conductor `q` with `2 ≤ q ≤ P`, the integral of the
fourth norm minus its equal-product diagonal over the lower frequency piece
`P ^ (64 : ℕ) / 2 ≤ |t| ≤ P ^ (64 : ℕ)` is at most one eighth of the target
budget `Y * P ^ (-12 : ℤ)`. -/
theorem leaf_P09_middle_band_lower_t372_m7q3 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ P ^ (64 : ℕ)},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
              ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
                if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
            Y * P ^ (-12 : ℤ) / 8 := by
  sorry

/-- LEAF. Upper piece of the middle-band estimate: eventually, for every
primitive character of conductor `q` with `2 ≤ q ≤ P`, the integral of the
fourth norm minus its equal-product diagonal over the upper frequency piece
`P ^ (64 : ℕ) < |t| ≤ T'` is at most one eighth of the target budget
`Y * P ^ (-12 : ℤ)`. -/
theorem leaf_P09_middle_band_upper_t372_m7q3 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) < |t| ∧ |t| ≤ T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
              ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
                if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
            Y * P ^ (-12 : ℤ) / 8 := by
  sorry

/-- Assembly of `leaf_P09_offdiag_middle_band_t372` from the pointwise
expansion, the cutoff ordering and the two frequency pieces. The middle band
splits at `P ^ 64` into the lower piece `P ^ 64 / 2 ≤ |t| ≤ P ^ 64` and the
upper piece `P ^ 64 < |t| ≤ T'`, and the two eighth budgets add to the quarter
budget. -/
theorem leaf_P09_offdiag_middle_band_t372_split (B ε : ℝ)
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
  obtain ⟨Xord, hord⟩ := Filter.eventually_atTop.mp
    (leaf_P09_middle_band_cutoff_le_t372_m7q3 B ε hB hε hε')
  obtain ⟨XL, hL⟩ := Filter.eventually_atTop.mp
    (leaf_P09_middle_band_lower_t372_m7q3 B ε hB hε hε')
  obtain ⟨XU, hU⟩ := Filter.eventually_atTop.mp
    (leaf_P09_middle_band_upper_t372_m7q3 B ε hB hε hε')
  refine Filter.eventually_atTop.mpr ⟨max (max Xord XL) XU, ?_⟩
  intro X hX
  have hXord : Xord ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXL : XL ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXU : XU ≤ X := (le_max_right _ _).trans hX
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
  let inner : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ P ^ (64 : ℕ)}
  let outer : Set ℝ := {t : ℝ | P ^ (64 : ℕ) < |t| ∧ |t| ≤ T'}
  let band : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ T'}
  have hPord : P ^ (64 : ℕ) ≤ T' := by
    have h := hord X hXord
    dsimp only at h
    exact h
  have hnonneg : 0 ≤ P ^ (64 : ℕ) := by positivity
  have hTnonneg : 0 ≤ T' := le_trans hnonneg hPord
  have hinner_meas : MeasurableSet inner := by
    have hset : inner = (fun t : ℝ => |t|) ⁻¹' Icc (P ^ (64 : ℕ) / 2) (P ^ (64 : ℕ)) := by
      ext t; simp [inner, Set.mem_Icc]
    rw [hset]
    exact measurableSet_Icc.preimage continuous_abs.measurable
  have houter_meas : MeasurableSet outer := by
    have hset : outer = (fun t : ℝ => |t|) ⁻¹'
        (Ioi (P ^ (64 : ℕ)) ∩ Iic T') := by
      ext t; simp [outer]
    rw [hset]
    exact MeasurableSet.preimage
      (measurableSet_Ioi.inter measurableSet_Iic)
      continuous_abs.measurable
  have hdisj : Disjoint inner outer := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have h1 : |t| ≤ P ^ (64 : ℕ) := ht1.2
    have h2 : P ^ (64 : ℕ) < |t| := ht2.1
    linarith
  have hband_union : band = inner ∪ outer := by
    ext t
    simp only [band, inner, outer, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hle : |t| ≤ P ^ (64 : ℕ)
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨lt_of_not_ge hle, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, le_trans h2 hPord⟩
      · exact ⟨by linarith, h2⟩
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
  have hinnerInt : IntegrableOn F inner := by
    apply (hFcont.integrableOn_Icc (a := -(P ^ (64 : ℕ))) (b := P ^ (64 : ℕ))).mono_set ?_
    intro t ht
    exact abs_le.mp ht.2
  have houterInt : IntegrableOn F outer := by
    apply (hFcont.integrableOn_Icc (a := -T') (b := T')).mono_set ?_
    intro t ht
    exact abs_le.mp ht.2
  have hSplit : (∫ t in band, F t) =
      (∫ t in inner, F t) + (∫ t in outer, F t) := by
    rw [hband_union]
    exact setIntegral_union hdisj houter_meas hinnerInt houterInt
  change (∫ t in band, F t) ≤ Y * P ^ (-12 : ℤ) / 4
  rw [hSplit]
  have hi : (∫ t in inner, F t) ≤ Y * P ^ (-12 : ℤ) / 8 :=
    hL X hXL q hq hqP χ hχ
  have ho : (∫ t in outer, F t) ≤ Y * P ^ (-12 : ℤ) / 8 :=
    hU X hXU q hq hqP χ hχ
  calc (∫ t in inner, F t) + (∫ t in outer, F t)
      ≤ Y * P ^ (-12 : ℤ) / 8 + Y * P ^ (-12 : ℤ) / 8 := add_le_add hi ho
    _ = Y * P ^ (-12 : ℤ) / 4 := by ring

end

end LeanLab.KumchevLiu2007.BlockSplit628
