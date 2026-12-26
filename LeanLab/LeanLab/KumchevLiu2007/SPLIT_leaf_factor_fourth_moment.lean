import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.Linnik.U1394Fejer
open LeanLab.PNTPort.LargeSieve (e norm_e)
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Growth comparison of the band endpoints: eventually the sixty-fourth
power of P divided by two is at most twice the high frequency cutoff T, where
Y is the square window, P is the logarithm power and T is the high cutoff.
This is the elementary parameter step showing that the integration band has
ordered endpoints. -/
theorem leaf_factor_fourth_moment_band_order (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T := by
  have hc : 0 < 7 / 12 + ε / 2 := by linarith
  have hs : (0 : ℝ) < (7 / 12 + ε / 2) * (3 / 8) := by positivity
  have hlittle := (isLittleO_log_rpow_rpow_atTop (62 * B) hs).bound one_pos
  have hbig : ∀ᶠ X : ℝ in atTop, (100 : ℝ) ≤ X ∧ 1 ≤ Real.log X := by
    filter_upwards [Filter.eventually_ge_atTop (100 : ℝ),
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with X hX hlog
    exact ⟨hX, hlog⟩
  filter_upwards [hlittle, hbig] with X hX hbigX
  obtain ⟨hX100, hlog1⟩ := hbigX
  have hXpos : 0 < X := by linarith
  have hlog0 : 0 ≤ Real.log X := by linarith
  let c : ℝ := 7 / 12 + ε / 2
  let s : ℝ := c * (3 / 8)
  let Y : ℝ := windowY X ε
  let P : ℝ := Real.log X ^ B
  let T : ℝ := highCutoff Y P
  have hYeq : Y = X ^ c := rfl
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := by
    rw [hYeq]
    exact Real.one_le_rpow (by linarith) hc.le
  have hPpos : 0 < P := Real.rpow_pos_of_pos (by linarith) B
  have hP1 : 1 ≤ P := by
    dsimp [P]
    exact Real.one_le_rpow hlog1 _hB.le
  have hval : (Real.log X) ^ (62 * B : ℝ) ≤ X ^ s := by
    have h := hX
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _), one_mul] at h
    exact h
  have hP62 : P ^ (62 : ℕ) = Real.log X ^ (62 * B : ℝ) := by
    calc P ^ (62 : ℕ) = (Real.log X ^ B) ^ (62 : ℝ) := (Real.rpow_natCast _ 62).symm
      _ = Real.log X ^ (B * 62) := (Real.rpow_mul hlog0 B 62).symm
      _ = Real.log X ^ (62 * B) := by congr 1; ring
  have hXs : X ^ s = Y ^ (3 / 8 : ℝ) := by
    dsimp [Y, windowY, s, c]
    rw [Real.rpow_mul hXpos.le]
  have hY38pos : 0 < Y ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos hYpos _
  have hY38one : 1 ≤ Y ^ (3 / 8 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hP62le : P ^ (62 : ℕ) ≤ 4 * Y ^ (3 / 8 : ℝ) := by
    rw [hP62]
    calc (Real.log X) ^ (62 * B : ℝ) ≤ X ^ s := hval
      _ = Y ^ (3 / 8 : ℝ) := hXs
      _ ≤ 4 * Y ^ (3 / 8 : ℝ) := by linarith
  have hT : T = Y ^ (3 / 8 : ℝ) * P ^ 2 := by
    dsimp [T, highCutoff]
    rw [Real.sqrt_eq_rpow]
    have hYne : Y ≠ 0 := ne_of_gt hYpos
    rw [div_eq_mul_inv, ← Real.rpow_neg hYpos.le]
    rw [mul_right_comm (Y ^ (1 / 2 : ℝ)) (P ^ 2) (Y ^ (-(1 / 8 : ℝ))),
      ← Real.rpow_add hYpos]
    congr 1
    norm_num
  change P ^ (64 : ℕ) / 2 ≤ 2 * T
  rw [hT, show (64 : ℕ) = 62 + 2 by norm_num, pow_add]
  have hp2 : 0 < P ^ 2 := pow_pos hPpos 2
  have hmul : P ^ 62 * P ^ 2 ≤ (4 * Y ^ (3 / 8 : ℝ)) * P ^ 2 :=
    mul_le_mul_of_nonneg_right hP62le hp2.le
  linarith

/-- LEAF. Conductor one case of the fourth-moment bound: for q equal to one,
under the ordered band endpoint condition, the unique primitive character at
conductor one satisfies the fourth-moment bound over the band with right side
Y times P to the power minus twelve. -/
theorem leaf_factor_fourth_moment_principal (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → q = 1 →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- LEAF. Small conductor nonprincipal case of the fourth-moment bound: for
conductors q between two and P to the one quarter, under the ordered band
endpoint condition, every primitive character satisfies the fourth-moment
bound over the band with right side Y times P to the power minus twelve. -/
theorem leaf_factor_fourth_moment_small (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → 2 ≤ q → (q : ℝ) ≤ P ^ (1 / 4 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- LEAF. Middle conductor nonprincipal case of the fourth-moment bound: for
conductors q strictly above P to the one quarter and at most P to the one half,
under the ordered band endpoint condition, every primitive character satisfies
the fourth-moment bound over the band with right side Y times P to the power
minus twelve. -/
theorem leaf_factor_fourth_moment_middle (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → 2 ≤ q →
        P ^ (1 / 4 : ℝ) < (q : ℝ) → (q : ℝ) ≤ P ^ (1 / 2 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- LEAF. Large conductor nonprincipal case of the fourth-moment bound: for
conductors q strictly above P to the one half and at most P, under the ordered
band endpoint condition, every primitive character satisfies the fourth-moment
bound over the band with right side Y times P to the power minus twelve. -/
theorem leaf_factor_fourth_moment_large (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      P ^ (64 : ℕ) / 2 ≤ 2 * T →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P → 2 ≤ q →
        P ^ (1 / 2 : ℝ) < (q : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  sorry

/-- Assembly of the full fourth-moment estimate from the band endpoint
comparison, the conductor one case and the three nonprincipal conductor
ranges. The conductor ranges cover every modulus between one and P, so the
four bounds combine by a case split without any unresolved step. -/
theorem leaf_factor_fourth_moment_split (B ε : ℝ) (_hB : 0 < B) (_hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by
  filter_upwards [leaf_factor_fourth_moment_band_order B ε _hB _hε,
    leaf_factor_fourth_moment_principal B ε _hB _hε,
    leaf_factor_fourth_moment_small B ε _hB _hε,
    leaf_factor_fourth_moment_middle B ε _hB _hε,
    leaf_factor_fourth_moment_large B ε _hB _hε] with X hband h1 h2 h3 h4
  intro Y P T q hq hqP χ hχ
  by_cases hq1 : q = 1
  · exact h1 hband q hq hqP hq1 χ hχ
  · have hq2 : 2 ≤ q := by omega
    by_cases hsmall : (q : ℝ) ≤ P ^ (1 / 4 : ℝ)
    · exact h2 hband q hq hqP hq2 hsmall χ hχ
    · have hgt : P ^ (1 / 4 : ℝ) < (q : ℝ) := lt_of_not_ge hsmall
      by_cases hmid : (q : ℝ) ≤ P ^ (1 / 2 : ℝ)
      · exact h3 hband q hq hqP hq2 hgt hmid χ hχ
      · have hgt2 : P ^ (1 / 2 : ℝ) < (q : ℝ) := lt_of_not_ge hmid
        exact h4 hband q hq hqP hq2 hgt2 χ hχ

end
end LeanLab.KumchevLiu2007.BlockSplit628.Recut893
