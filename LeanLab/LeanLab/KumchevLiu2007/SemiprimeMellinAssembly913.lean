import LeanLab.KumchevLiu2007.SemiprimeMellinPrincipal913
import LeanLab.KumchevLiu2007.SemiprimeMellinNonprincipal913

/-!
The low-band and energy assemblies for the distinct semiprime term.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task913

open Filter Task556a BlockSplit628 Finset
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

open MeasureTheory Set
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893

/-- P0088 page 5 hypothesis A2.2 and page 15. The complete Recut893
low band follows by the prime number theorem at conductor one and
Siegel Walfisz for the nonprincipal characters. -/
theorem leaf_centered_low_checked (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let P := Real.log X ^ B
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ)), centeredSpectrum X B ε χ t) ≤
            windowY X ε * P ^ (-4 : ℤ) := by
  let A : ℝ := 98 * B + 2
  have hA : 0 < A := by dsimp [A]; positivity
  filter_upwards [distinctSemiprimePrefix_principal A B ε hA hB hε,
    distinctSemiprimeLow_nonprincipal B ε hB hε, eventually_gt_atTop (Real.exp 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * (1 + 2 * Real.pi * (7 / 24 + ε / 4)))]
    with X hprincipal hnonprincipal hX hlarge
  intro P q hq hqP χ hχ
  by_cases heq : χ = 1
  · haveI : NeZero q := ⟨by omega⟩
    have hlevel : q = 1 := by
      rw [DirichletCharacter.isPrimitive_def, heq, DirichletCharacter.conductor_one] at hχ
      exact hχ.symm
    subst q
    subst χ
    have hone (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right n))
    have hS : squareWindow (windowY X ε) ⊆ Finset.range
        (⌊Real.sqrt (windowY X ε)⌋₊ + 1) := Finset.filter_subset _ _
    let c (m : ℕ) : ℂ := (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
      ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)
    have hraw := logSpectrum_low_of_logSaving_prefix hX hB hε hlarge c hS hprincipal
    simpa only [centeredSpectrum, logPolynomial, centeredCoefficient, ite_true, hone, mul_one,
      c, P, windowY] using hraw
  · exact hnonprincipal q hq hqP χ heq

/-- P0088 pages 5 and 15. The exact sealed energy estimate after
proving the low band. CONDITIONAL on the supplied fourth moment. -/
theorem distinctSemiprimePrimitiveEnergy_of_fourth_moment
    (B ε : ℝ) (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18)
    (hFourth : type_of% (leaf_factor_fourth_moment B ε hB hε)) :
    type_of% (BlockSplit628.leaf_block_square_distinct_semiprime_primitive_energy B ε hB hBig hε hε') := by
  classical
  obtain ⟨D, hD, htail⟩ := leaf_mellin_tail
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    ((leaf_tail_budget B ε hB hε).and
      ((leaf_centered_coefficient_bound B ε hB hε hε').and
        ((leaf_centered_low_checked B ε hB hε).and
          (hFourth.and (leaf_centered_middle B ε hB hε)))))
  refine ⟨8 + 8 * D, X0, by linarith, ?_⟩
  intro X hX W hW _ q hq hqP χ hχ δ hδ _ hδhi
  obtain ⟨⟨hY, hP, hT, hbudget⟩, hcoeff, hlow, hfourth, hmid⟩ := hX0 X hX
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T := highCutoff Y P
  let F := centeredSpectrum X B ε χ
  let s : Set ℝ := Set.Icc (-T) T
  let low : Set ℝ := Set.Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ))
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hlow' : (∫ t in low, F t) ≤ Y * P ^ (-4 : ℤ) := hlow q hq hqP χ hχ
  have hmid' : (∫ t in s \ low, F t) ≤ Y * P ^ (-4 : ℤ) :=
    hmid q hq hqP χ hχ (hfourth q hq hqP χ hχ)
  have hcont : Continuous F := by
    unfold F centeredSpectrum logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hIs : IntegrableOn F s := hcont.integrableOn_Icc
  have hIlow : IntegrableOn F low := hcont.integrableOn_Icc
  have hmeas : MeasurableSet (s ∩ low) := measurableSet_Icc.inter measurableSet_Icc
  have hpart := setIntegral_sdiff hmeas hIs (inter_subset_left : s ∩ low ⊆ s)
  have hset : s \ (s ∩ low) = s \ low := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hset] at hpart
  have hinter : (∫ t in s ∩ low, F t) ≤ ∫ t in low, F t :=
    setIntegral_mono_set hIlow (Filter.Eventually.of_forall fun t => sq_nonneg _)
      (Filter.Eventually.of_forall inter_subset_right)
  have hband : (∫ t in s, F t) ≤ 2 * Y * P ^ (-4 : ℤ) := by linarith
  let c := centeredCoefficient X B ε χ
  have hlast := htail Y T hY hT c (hcoeff χ)
  have hDtail : Y * (∫ t in {t : ℝ | T < |t|}, ‖logPolynomial (squareWindow Y) c t‖ ^ 2 / t ^ 2) ≤
      D * (2 * W ^ 2 * P ^ (-4 : ℤ)) := calc
    _ ≤ Y * (D * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2)) :=
      mul_le_mul_of_nonneg_left hlast hY0.le
    _ = D * (Y * (Real.sqrt Y / T + (Real.sqrt Y / T) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbudget W hW) hD.le
  have hδW : δ * Y ≤ W := (le_div_iff₀ hY0).mp hδhi
  have hbandScaled : Y * (δ ^ 2 * (∫ t in s, F t)) ≤ 2 * W ^ 2 * P ^ (-4 : ℤ) := calc
    _ ≤ Y * (δ ^ 2 * (2 * Y * P ^ (-4 : ℤ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hband (sq_nonneg δ)) hY0.le
    _ = 2 * (δ * Y) ^ 2 * P ^ (-4 : ℤ) := by ring
    _ ≤ _ := by gcongr
  change relativeSquareEnergy Y δ c ≤ _
  calc
    _ ≤ 4 * Y * (δ ^ 2 * (∫ t in s, F t) +
        ∫ t in {t : ℝ | T < |t|}, ‖logPolynomial (squareWindow Y) c t‖ ^ 2 / t ^ 2) :=
      leaf_mellin_window hY0 hT0 hδ c
    _ ≤ _ := by linarith


end LeanLab.KumchevLiu2007.Task913
