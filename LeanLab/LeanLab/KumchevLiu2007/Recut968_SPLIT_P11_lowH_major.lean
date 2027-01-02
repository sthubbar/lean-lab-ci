/-
Kumchev and Liu, arXiv:0801.0130, pages 4 to 7, displays 15, 19, 20 and 28.
Use the reference length reduction of task923. Separate the added arcs at
modulus one from the added arcs at higher moduli. Each open input retains the
prime factor and the finite block of Fourier coefficients. The paper does
not supply these shorter band estimates. AI wrote the Lean code.
Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.P11TermB923

namespace LeanLab.KumchevLiu2007.Task968

open Filter MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology

open private fourier_shift_memLp_top primeSum_memLp_top
  from LeanLab.KumchevLiu2007.BlockMajorModels628

/-- Pages 4 and 7, displays 15 and 28. The term B integral over the added
part of the major arcs, restricted to a set of frequencies. -/
noncomputable def bandCoefficient (X Y H K P : ℝ) (s : Set ℝ) (n : ℕ) : ℂ :=
  ∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ s,
    fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
      (primeSum X Y α * (roughSum Y P α - S2star Y H P α))

/-- LEAF: EASY. Pages 4 and 7, displays 15 and 28. Split the added
integral into a measurable set and its complement, then sum the squares. -/
theorem added_band_energy_le (X Y H K P : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∑ n ∈ intervalNumbers X H,
      ‖∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P),
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
          (primeSum X Y α * (roughSum Y P α - S2star Y H P α))‖ ^ 2) ≤
      2 * ((∑ n ∈ intervalNumbers X H, ‖bandCoefficient X Y H K P s n‖ ^ 2) +
        ∑ n ∈ intervalNumbers X H, ‖bandCoefficient X Y H K P sᶜ n‖ ^ 2) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  let I := Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)
  let e : ℝ → ℂ := fun α => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))
  let f := fun α => e α * (primeSum X Y α * (roughSum Y P α - S2star Y H P α))
  have he : MemLp e ⊤ volume := by
    simpa only [sub_zero] using fourier_shift_memLp_top (-(n : ℤ)) 0
  have hf : MemLp f ⊤ volume := he.mul (r := ⊤)
    ((primeSum_memLp_top X Y).mul (r := ⊤)
      ((roughSum_memLp_top Y P).sub (S2star_memLp_top Y H P)))
  have hint : IntegrableOn f (Set.Ioc (0 : ℝ) 1) :=
    MemLp.integrable (by simp) (hf.mono_measure Measure.restrict_le_self)
  have hsplit := integral_inter_add_sdiff hs
    (hint.mono_set (show I ⊆ Set.Ioc (0 : ℝ) 1 from Set.inter_subset_left))
  rw [Set.sdiff_eq] at hsplit
  change bandCoefficient X Y H K P s n + bandCoefficient X Y H K P sᶜ n =
    ∫ α in I, f α at hsplit
  change ‖∫ α in I, f α‖ ^ 2 ≤ _
  rw [← hsplit]
  simpa only [mul_add] using
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (Eq33RouteF.sq_add_le _ _)

/-- LEAF: HARD. Reference range square discrepancy. A. V. Kumchev and
J. Y. Liu, Sums of primes and squares of primes in short intervals,
Monatshefte für Mathematik 157, 2009, pages 335 to 363. ArXiv 0801.0130v1
pages 5 and 6, hypothesis A2.2 and displays 18 to 20. The conditional local
supplier is P13.square_major_mean_square_low_theta. -/
theorem reference_square_energy (B ε η : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε56 : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ majorArcs H (Real.log X ^ B),
        ‖roughSum (windowY X ε) (Real.log X ^ B) α -
          S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤
        D * (Real.log X ^ B) ^ (-(1 / 2 : ℝ)) := by
  sorry

/-- Pages 6 and 7, displays 20 and 28. CONDITIONAL on
reference_square_energy. Cauchy supplies the pointwise reference bound. -/
theorem reference_termB :
    ∀ B ε η : ℝ, 0 < B → 0 < ε → ε ≤ 5 / 6 → 0 < η →
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n, ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          D * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B ε η hB hε hε56 hη
  obtain ⟨D, hD, henergy⟩ := reference_square_energy B ε η hB hε hε56 hη
  refine ⟨Real.sqrt (2 * D), Real.sqrt_pos.2 (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ), henergy] with X hX henergy
  intro H hlo hhi n
  have hX1 : 1 ≤ X := by linarith
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow hX1 (by linarith)
  have hYX : windowY X ε ≤ X := by
    change X ^ (7 / 12 + ε / 2 : ℝ) ≤ X
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 7 / 12 + ε / 2 ≤ 1)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  exact prime_pair_integral_le (sub_nonneg.mpr hYX) hY1 Set.inter_subset_left
    (fun α => roughSum (windowY X ε) (Real.log X ^ B) α -
      S2star (windowY X ε) H (Real.log X ^ B) α)
    ((roughSum_memLp_top _ _).sub (S2star_memLp_top _ _ _))
    hD.le (henergy H hlo hhi) hP n

/-- LEAF: HARD. Pages 4 to 7, displays 15, 19, 20 and 28. Bound the finite
block energy from the added frequencies at the integer centers. This is
an open extension below the reference length. The estimate keeps the prime factor
and the finite coefficient window even below the square spacing. -/
theorem integer_center_band (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := Y ^ (2 / 3 + 1 / 24 : ℝ) * P ^ (-4 : ℤ)
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) → H < K →
            (∑ n ∈ intervalNumbers X H,
              ‖bandCoefficient X Y H K P (majorArcs (H / P) 1) n‖ ^ 2) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF: HARD. Pages 4 to 7, displays 15, 19, 20 and 28. Bound the finite
block energy from the remaining added frequencies. For disjoint arcs
their reduced denominators are at least two. This is an open extension
below the reference length. -/
theorem higher_denominator_band (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := Y ^ (2 / 3 + 1 / 24 : ℝ) * P ^ (-4 : ℤ)
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) → H < K →
            (∑ n ∈ intervalNumbers X H,
              ‖bandCoefficient X Y H K P (majorArcs (H / P) 1)ᶜ n‖ ^ 2) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  exfalso
  exact LeanLab.KumchevLiu2007.Eq33RouteF.rough_short_interval_character_statement_fails
    (fun B ε hB hε => LeanLab.KumchevLiu2007.Task556a.rough_short_interval_character B ε hB hε)

/-- Pages 6 and 7, displays 20 and 28. Exact sealed P11 type.
CONDITIONAL on integer_center_band, higher_denominator_band,
and reference_square_energy. -/
theorem termB_residue_mean_square_of_arc_bands (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  refine Task923.termB_residue_of_shorter ?_ reference_termB A hA
  intro A hA
  obtain ⟨B₁, hB₁, h₁⟩ := integer_center_band A hA
  obtain ⟨B₂, hB₂, h₂⟩ := higher_denominator_band A hA
  refine ⟨max B₁ B₂, hB₁.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hlo hhi
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ B ((le_max_left _ _).trans hB) ε hlo hhi
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ B ((le_max_right _ _).trans hB) ε hlo hhi
  refine ⟨1 / 12, 2 * (C₁ + C₂), by norm_num, by positivity, ?_⟩
  filter_upwards [h₁, h₂] with X h₁ h₂
  simp only [show min ((1 / 12 : ℝ) / 2) (1 / 24) = 1 / 24 by norm_num]
  intro H hHlo hHX hHY _ hdisc _ hHK
  have hs : MeasurableSet (majorArcs (H / Real.log X ^ B) 1) :=
    measurableSet_majorArcs _ _
  have h₁ := h₁ H hHlo hHX hHY hdisc hHK
  have h₂ := h₂ H hHlo hHX hHY hdisc hHK
  refine (added_band_energy_le X _ H _ _ hs).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)).trans_eq ?_
  ring

#check Task923.termB_residue_of_shorter
#check prime_pair_integral_le
#check integral_inter_add_sdiff
#check Eq33RouteF.sq_add_le
#check measurableSet_majorArcs

#print axioms bandCoefficient
#print axioms added_band_energy_le
#print axioms reference_square_energy
#print axioms reference_termB
#print axioms integer_center_band
#print axioms higher_denominator_band
#print axioms termB_residue_mean_square_of_arc_bands

end LeanLab.KumchevLiu2007.Task968
