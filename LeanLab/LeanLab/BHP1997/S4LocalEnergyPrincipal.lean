/-
P0069 Baker Harman Pintz 1997, Section 2, pages 9 and 10, displays 2.11 to 2.15.
ROUTE BURST fable-20261129 session S4: split of the HARD leaf
S130CoprimeLocalEnergy.leaf_local_energy_from_characters_coprime along the paper.
This file: display 2.14, the integral of the principal model over a punctured arc.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp512a
import LeanLab.BHP1997.Decomp561d

namespace LeanLab.BHP1997.S4LocalEnergy
open Classical Complex Thm2 MeasureTheory Set
open LeanLab.BHP1997.Section2MS

/-- P0069 page 9 display 2.14, the antiderivative step: the integral of 1/(4 η^2) over
an interval [a, b] not containing zero is (1/4)(1/a - 1/b). -/
theorem s4_integral_quarter_inv_sq (a b : ℝ) (hab : a ≤ b) (h0 : 0 < a ∨ b < 0) :
    IntegrableOn (fun η : ℝ => 1 / 4 * (η ^ 2)⁻¹) (Icc a b) ∧
      ∫ η in Icc a b, 1 / 4 * (η ^ 2)⁻¹ = 1 / 4 * (a⁻¹ - b⁻¹) := by
  have hne : ∀ η ∈ Icc a b, η ≠ 0 := by
    intro η hη
    rcases h0 with h | h
    · exact (lt_of_lt_of_le h hη.1).ne'
    · exact (lt_of_le_of_lt hη.2 h).ne
  have hcont : ContinuousOn (fun η : ℝ => 1 / 4 * (η ^ 2)⁻¹) (Icc a b) := by
    intro η hη
    have : η ^ 2 ≠ 0 := pow_ne_zero 2 (hne η hη)
    exact (continuousAt_const.mul
      ((continuousAt_id.pow 2).inv₀ this)).continuousWithinAt
  refine ⟨hcont.integrableOn_Icc, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ η ∈ uIcc a b,
      HasDerivAt (fun η : ℝ => -(1 / 4) * η⁻¹) (1 / 4 * (η ^ 2)⁻¹) η := by
    intro η hη
    rw [uIcc_of_le hab] at hη
    have h := (hasDerivAt_inv (hne η hη)).const_mul (-(1 / 4 : ℝ))
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by
      have := hcont.intervalIntegrable_of_Icc (μ := volume) hab
      exact this)]
  ring

/-- P0069 page 9 display 2.14 with I(η) = [δ, 1/2], the case q ≤ L^(2A): the unweighted
exponential sum over J has norm at most 1/(2|η|), so its energy over any measurable set of η
with δ ≤ |η| ≤ 1/2 is at most 1/(2δ). Class MEDIUM. PROVED fable-20261129 S4. -/
theorem s4_principal_far (Y δ : ℝ) (hδ : 0 < δ) (A : Set ℝ) (hA : MeasurableSet A)
    (hsub : ∀ η ∈ A, δ ≤ |η| ∧ |η| ≤ 1 / 2) :
    ∫ η in A, ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2 ≤ 1 / (2 * δ) := by
  have hfc : Continuous (fun η : ℝ =>
      ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2) :=
    (continuous_polynomial512 _ _).norm.pow 2
  by_cases hd : δ ≤ 1 / 2
  · have hpt : ∀ η ∈ A, ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2 ≤
        1 / 4 * (η ^ 2)⁻¹ := by
      intro η hη
      obtain ⟨h1, h2⟩ := hsub η hη
      have hpos : 0 < |η| := lt_of_lt_of_le hδ h1
      have h0 : η ≠ 0 := abs_pos.mp hpos
      have hg := LeanLab.BHP1997.Route512.geom_norm_le512 η h0 h2 ⌊Y⌋₊ ⌊2 * Y⌋₊
      have hn : ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ≤ 1 / (2 * |η|) := hg
      calc ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2
          ≤ (1 / (2 * |η|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = 1 / 4 * (η ^ 2)⁻¹ := by
          rw [div_pow, mul_pow, sq_abs]
          field_simp
          norm_num
    obtain ⟨hi1, he1⟩ := s4_integral_quarter_inv_sq δ (1 / 2) hd (Or.inl hδ)
    obtain ⟨hi2, he2⟩ := s4_integral_quarter_inv_sq (-(1 / 2)) (-δ) (by linarith)
      (Or.inr (by linarith))
    have hAB : A ⊆ Icc (-(1 / 2)) (-δ) ∪ Icc δ (1 / 2) := by
      intro η hη
      obtain ⟨h1, h2⟩ := hsub η hη
      rcases le_abs'.mp h1 with h | h
      · exact Or.inl ⟨by linarith [(abs_le.mp h2).1], h⟩
      · exact Or.inr ⟨h, (abs_le.mp h2).2⟩
    have hiB : IntegrableOn (fun η : ℝ => 1 / 4 * (η ^ 2)⁻¹)
        (Icc (-(1 / 2)) (-δ) ∪ Icc δ (1 / 2)) := hi2.union hi1
    have hfA : IntegrableOn (fun η : ℝ =>
        ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2) A := by
      refine (hfc.continuousOn.integrableOn_Icc (a := -(1 / 2)) (b := 1 / 2)).mono_set ?_
      intro η hη
      exact abs_le.mp (hsub η hη).2
    have hdisj : Disjoint (Icc (-(1 / 2)) (-δ)) (Icc δ (1 / 2)) := by
      rw [Set.disjoint_left]
      intro η h1 h2
      linarith [h1.2, h2.1]
    calc ∫ η in A, ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2
        ≤ ∫ η in A, 1 / 4 * (η ^ 2)⁻¹ :=
          setIntegral_mono_on hfA (hiB.mono_set hAB) hA hpt
      _ ≤ ∫ η in Icc (-(1 / 2)) (-δ) ∪ Icc δ (1 / 2), 1 / 4 * (η ^ 2)⁻¹ :=
          setIntegral_mono_set hiB
            (Filter.Eventually.of_forall fun η => by
              show (0 : ℝ) ≤ 1 / 4 * (η ^ 2)⁻¹
              positivity)
            (Filter.Eventually.of_forall hAB)
      _ = 1 / 4 * ((-(1 / 2 : ℝ))⁻¹ - (-δ)⁻¹) + 1 / 4 * (δ⁻¹ - (1 / 2 : ℝ)⁻¹) := by
          rw [setIntegral_union hdisj measurableSet_Icc hi2 hi1, he1, he2]
      _ ≤ 1 / (2 * δ) := by
          have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
          have e : 1 / (2 * δ) = 1 / 2 * δ⁻¹ := by
            field_simp
          rw [e, inv_neg, inv_neg]
          norm_num
          nlinarith
  · have hAe : A = ∅ := by
      ext η
      simp only [mem_empty_iff_false, iff_false]
      intro hη
      obtain ⟨h1, h2⟩ := hsub η hη
      exact hd (h1.trans h2)
    rw [hAe, Measure.restrict_empty, integral_zero_measure]
    positivity

/-- P0069 page 9 display 2.14 with I(η) = [0, 1/2], the case q > L^(2A): the energy of
the unweighted exponential sum over J on any measurable subset of [-1/2, 1/2] is at most the
number of terms, by Parseval, which is the bound min(Y^2, η^(-2)) integrated. Class EASY.
PROVED fable-20261129 S4. -/
theorem s4_principal_all (Y : ℝ) (A : Set ℝ) (hA : MeasurableSet A)
    (hsub : A ⊆ Icc (-1 / 2) (1 / 2)) :
    ∫ η in A, ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2 ≤
      ((Decomp561d.support561 Y).card : ℝ) := by
  have hfc : Continuous (fun η : ℝ =>
      ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2) :=
    (continuous_polynomial512 _ _).norm.pow 2
  have hint : IntegrableOn (fun η : ℝ =>
      ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2) (Icc (-1 / 2) (1 / 2)) :=
    hfc.continuousOn.integrableOn_Icc
  have hpar := parseval512 (Decomp561d.support561 Y) (fun _ => 1) (-1 / 2)
  have e : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [e, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at hpar
  calc ∫ η in A, ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2
      ≤ ∫ η in Icc (-1 / 2) (1 / 2),
          ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2 :=
        setIntegral_mono_set hint
          (Filter.Eventually.of_forall fun η => by
            show (0 : ℝ) ≤ ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2
            positivity)
          (Filter.Eventually.of_forall hsub)
    _ = ((Decomp561d.support561 Y).card : ℝ) := by
        rw [hpar]
        simp

end LeanLab.BHP1997.S4LocalEnergy
