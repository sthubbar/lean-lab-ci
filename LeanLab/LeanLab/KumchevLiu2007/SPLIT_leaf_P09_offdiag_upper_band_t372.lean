import LeanLab.KumchevLiu2007.SPLIT_leaf_P09_factor_fourth_offdiag_t372

/-!
Split the upper frequency band at `3 * T' / 2`. The assembly uses an
eventual cutoff comparison and two disjoint integral estimates.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of the upper-band split: the lower frequency endpoint is
eventually below the high cutoff. This is the elementary growth comparison
between the logarithmic scale `P` and the window scale `Y`. -/
theorem leaf_P09_upper_band_cutoff_le_t372_u8r2 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      P ^ (64 : ℕ) / 2 ≤ T' := by
  let c : ℝ := 7 / 12 + ε / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hexp : 0 < 3 * c / 8 := by positivity
  have hgrowth := (isLittleO_log_rpow_rpow_atTop (60 * B) hexp).bound
    (show (0 : ℝ) < 2 by norm_num)
  filter_upwards [hgrowth, Filter.eventually_gt_atTop (1 : ℝ)] with X hg hX
  intro Y P T'
  let L := Real.log X
  have hX0 : 0 < X := by linarith
  have hL : 0 < L := Real.log_pos hX
  have hY : 0 < Y := by
    dsimp only [Y, windowY]
    exact Real.rpow_pos_of_pos hX0 _
  have hP : 0 < P := by
    dsimp only [P, L]
    exact Real.rpow_pos_of_pos hL _
  let E := Y ^ (1 / 8 : ℝ)
  have hE : 0 < E := Real.rpow_pos_of_pos hY _
  have hpowE (k : ℕ) : Y ^ ((1 / 8 : ℝ) * k) = E ^ k :=
    Real.rpow_mul_natCast hY.le (1 / 8 : ℝ) k
  have hY2 : Real.sqrt Y = E ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← hpowE 4]
    norm_num
  have hTeq : T' = E ^ 3 * P ^ 4 := by
    change highCutoff Y P * P ^ 2 = _
    unfold highCutoff
    rw [hY2, show Y ^ (1 / 8 : ℝ) = E from rfl]
    field_simp [hE.ne']
  have hEdef : E = X ^ (c * (1 / 8 : ℝ)) := by
    dsimp only [E, Y, windowY, c]
    rw [← Real.rpow_mul hX0.le]
  have hE3 : E ^ 3 = X ^ (3 * c / 8) := by
    rw [hEdef, ← Real.rpow_mul_natCast hX0.le]
    congr 1
    push_cast
    ring
  have hP60 : P ^ (60 : ℕ) = L ^ (60 * B) := by
    dsimp only [P]
    rw [← Real.rpow_mul_natCast hL.le]
    congr 1
    push_cast
    ring
  have hg' : L ^ (60 * B) ≤ 2 * X ^ (3 * c / 8) := by
    have hL' : 0 < Real.log X := hL
    dsimp only [L]
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL' _),
      abs_of_pos (Real.rpow_pos_of_pos hX0 _)] using hg
  have hP64 : P ^ (64 : ℕ) = P ^ (60 : ℕ) * P ^ (4 : ℕ) := by
    rw [show 64 = 60 + 4 by norm_num, pow_add]
  rw [hTeq, hP64, hP60, hE3]
  calc
    L ^ (60 * B) * P ^ 4 / 2 ≤ (2 * X ^ (3 * c / 8)) * P ^ 4 / 2 := by
      gcongr
    _ = X ^ (3 * c / 8) * P ^ 4 := by ring

/-- LEAF. Step 2 of the upper-band split: the lower subband estimate. The
frequency range is `P ^ 64 / 2 ≤ |t|`, `T' < |t|` and
`|t| ≤ 3 * T' / 2`, and its integral carries one eighth of the budget. -/
theorem leaf_P09_upper_band_lower_t372_u8r2 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ T' < |t| ∧ |t| ≤ 3 * T' / 2},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
              ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
                if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
            Y * P ^ (-12 : ℤ) / 8 := by
  sorry

/-- LEAF. Step 3 of the upper-band split: the upper subband estimate. The
frequency range is `3 * T' / 2 < |t| ≤ 2 * T'`, and its integral carries one
eighth of the budget. The cutoff leaf places this piece inside the upper band.
-/
theorem leaf_P09_upper_band_upper_t372_u8r2 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | 3 * T' / 2 < |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial S (fun p => χ p) t‖ ^ 4 -
              ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
                if x.1 * x.2 = y.1 * y.2 then ‖χ x.1 * χ x.2‖ ^ 2 else 0) ≤
            Y * P ^ (-12 : ℤ) / 8 := by
  sorry

/-- Assembly of the upper-band estimate from the cutoff ordering and the
lower and upper subband estimates. The two eighth budgets add to the quarter
budget. -/
theorem leaf_P09_offdiag_upper_band_t372_split (B ε : ℝ)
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
  obtain ⟨Xord, hord⟩ := Filter.eventually_atTop.mp
    (leaf_P09_upper_band_cutoff_le_t372_u8r2 B ε hB hε hε')
  obtain ⟨XL, hL⟩ := Filter.eventually_atTop.mp
    (leaf_P09_upper_band_lower_t372_u8r2 B ε hB hε hε')
  obtain ⟨XU, hU⟩ := Filter.eventually_atTop.mp
    (leaf_P09_upper_band_upper_t372_u8r2 B ε hB hε hε')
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
  let inner : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ T' < |t| ∧ |t| ≤ 3 * T' / 2}
  let outer : Set ℝ := {t : ℝ | 3 * T' / 2 < |t| ∧ |t| ≤ 2 * T'}
  let band : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ T' < |t| ∧ |t| ≤ 2 * T'}
  have hPord : P ^ (64 : ℕ) / 2 ≤ T' := by
    have h := hord X hXord
    dsimp only at h
    exact h
  have hPnonneg : 0 ≤ P ^ (64 : ℕ) / 2 := by positivity
  have hTnonneg : 0 ≤ T' := hPnonneg.trans hPord
  have hTmid : T' ≤ 3 * T' / 2 := by linarith
  have hmidTwice : 3 * T' / 2 ≤ 2 * T' := by linarith
  have hinner_meas : MeasurableSet inner := by
    have hset : inner = (fun t : ℝ => |t|) ⁻¹'
        (Ioi T' ∩ Ici (P ^ (64 : ℕ) / 2) ∩ Iic (3 * T' / 2)) := by
      ext t; simp [inner, and_left_comm, and_comm]
    rw [hset]
    exact MeasurableSet.preimage
      (measurableSet_Ioi.inter measurableSet_Ici |>.inter measurableSet_Iic)
      continuous_abs.measurable
  have houter_meas : MeasurableSet outer := by
    have hset : outer = (fun t : ℝ => |t|) ⁻¹'
        (Ioi (3 * T' / 2) ∩ Iic (2 * T')) := by
      ext t; simp [outer]
    rw [hset]
    exact MeasurableSet.preimage
      (measurableSet_Ioi.inter measurableSet_Iic)
      continuous_abs.measurable
  have hdisj : Disjoint inner outer := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have h1 : |t| ≤ 3 * T' / 2 := ht1.2.2
    have h2 : 3 * T' / 2 < |t| := ht2.1
    linarith
  have hband_union : band = inner ∪ outer := by
    ext t
    simp only [band, inner, outer, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hle : |t| ≤ 3 * T' / 2
      · exact Or.inl ⟨h1, h2, hle⟩
      · exact Or.inr ⟨lt_of_not_ge hle, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2, h3.trans hmidTwice⟩
      · have hTlt : T' < |t| := hTmid.trans_lt h1
        have hA : P ^ (64 : ℕ) / 2 ≤ |t| :=
          hPord.trans (hTmid.trans (le_of_lt h1))
        exact ⟨hA, hTlt, h2⟩
  have hinner_band : inner ⊆ band := by
    intro t ht
    exact ⟨ht.1, ht.2.1, ht.2.2.trans hmidTwice⟩
  have houter_band : outer ⊆ band := by
    intro t ht
    have hTlt : T' < |t| := hTmid.trans_lt ht.1
    have hA : P ^ (64 : ℕ) / 2 ≤ |t| :=
      hPord.trans (hTmid.trans (le_of_lt ht.1))
    exact ⟨hA, hTlt, ht.2⟩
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
    refine ⟨?_, le_trans (le_abs_self t) ht.2.2⟩
    have hneg : -|t| ≤ t := neg_abs_le t
    linarith [abs_nonneg t, ht.2.2]
  have hbandInt : IntegrableOn F band := hintIcc.mono_set hband_subIcc
  have hinnerInt : IntegrableOn F inner := hbandInt.mono_set hinner_band
  have houterInt : IntegrableOn F outer := hbandInt.mono_set houter_band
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
