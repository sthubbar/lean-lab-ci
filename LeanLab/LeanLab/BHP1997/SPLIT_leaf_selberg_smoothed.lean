/-
Split of theorem leaf_selberg_smoothed in LeanLab.BHP1997.GrhRoute1227: the
mean square of the character window over the real line, cut into the left
tail past minus h, the bulk between minus h and three times X in the
principal and the nonprincipal cases, and the right tail past three times X.
The assembly restates the statement with the window written out inline, since
the window definition in the parent file is private to that file. AI wrote
the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.GrhRoute1227

namespace LeanLab.BHP1997.GrhRoute1227

open ArithmeticFunction Classical Filter Finset MeasureTheory
open LeanLab.ExceptionalSet.BG2026
open LeanLab.ExceptionalSet.BG2026.Supply385

noncomputable section

/-- LEAF. The left-tail step of the argument. When the left edge of the
window range is at or before minus h both floors vanish, so the window sum is
empty and the integrand is zero on the whole left tail; any nonnegative
multiple of the target right-hand side then bounds the integral over that
range. This is the support step, one inequality, strictly easier than the
target because the integrand is identically zero on that range. -/
theorem leaf_selberg_smoothed_left_tail :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (X h : ℝ), 2 ≤ X → 1 / 2 ≤ h → h ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X → ∀ χ : DirichletCharacter ℂ q,
        (∫ t in Set.Iic (-h), ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ≤
          C₁ * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 := by
  sorry

/-- LEAF. The bulk step for a nonprincipal character. Between minus h and
three times X the window is a finite exponential sum in n, and its mean
square over the real interval is bounded, under the generalized Riemann
hypothesis for Dirichlet L-functions, by a constant times X times h times the
log square. This is the analytic heart of the argument in the nonprincipal
case, one inequality, strictly easier than the target because the integration
range is restricted to a bounded interval and to one character case. -/
theorem leaf_selberg_smoothed_bulk_nonprincipal (hG : LeanLab.DERZ1997.GRH) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (X h : ℝ), 2 ≤ X → 1 / 2 ≤ h → h ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        (∫ t in Set.Ioc (-h) (3 * X), ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ≤
          C₂ * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 := by
  sorry

/-- LEAF. The bulk step for the principal character. Between minus h and
three times X the window is a finite exponential sum in n, and in the
principal case its mean square over the real interval is bounded, under the
generalized Riemann hypothesis, by a constant times X times h times the log
square. The principal term has an arithmetic main part which cancels against
the character term inside the sum. This is one inequality, strictly easier
than the target because the integration range is restricted to a bounded
interval and to the principal case. -/
theorem leaf_selberg_smoothed_bulk_principal (hG : LeanLab.DERZ1997.GRH) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (X h : ℝ), 2 ≤ X → 1 / 2 ≤ h → h ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X → ∀ χ : DirichletCharacter ℂ q, χ = 1 →
        (∫ t in Set.Ioc (-h) (3 * X), ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ≤
          C₃ * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 := by
  sorry

/-- LEAF. The right-tail step. Past three times X every index in the window
exceeds three times X, so the exponential weight in each term decays like
exp(-n/X), and the tail contribution to the mean square is bounded by a
constant times X times h times the log square. This is the decay step, one
inequality, strictly easier than the target because the integrand carries a
super-polynomial exponential decay on this range. -/
theorem leaf_selberg_smoothed_right_tail :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ (X h : ℝ), 2 ≤ X → 1 / 2 ≤ h → h ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X → ∀ χ : DirichletCharacter ℂ q,
        (∫ t in Set.Ioi (3 * X), ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ≤
          C₄ * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 := by
  sorry

private theorem win_at_eq_sub_selberg {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (X h : ℝ) (hh : 0 ≤ h) (t : ℝ) :
    (∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
        (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
          (Real.exp (-(n : ℝ) / X) : ℂ)) =
      (∑ n ∈ Finset.range (⌊t + h⌋₊ + 1),
          (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
            (Real.exp (-(n : ℝ) / X) : ℂ)) -
        (∑ n ∈ Finset.range (⌊t⌋₊ + 1),
          (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
            (Real.exp (-(n : ℝ) / X) : ℂ)) := by
  have hab : ⌊t⌋₊ ≤ ⌊t + h⌋₊ := Nat.floor_mono (by linarith)
  have hIoc : Finset.Ioc ⌊t⌋₊ ⌊t + h⌋₊ =
      Finset.range (⌊t + h⌋₊ + 1) \ Finset.range (⌊t⌋₊ + 1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
    omega
  have hsub : Finset.range (⌊t⌋₊ + 1) ⊆ Finset.range (⌊t + h⌋₊ + 1) := by
    apply Finset.range_mono
    omega
  rw [hIoc]
  have hsdiff := Finset.sum_sdiff hsub (f := fun n =>
    (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
      (Real.exp (-(n : ℝ) / X) : ℂ))
  rw [← hsdiff, add_sub_cancel_right]

private theorem measurable_selberg_integrand {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {X h : ℝ} (hh : 0 ≤ h) :
    Measurable fun t : ℝ => ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
        (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
          (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2 := by
  have hfun : (fun t : ℝ => ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
        (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
          (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) =
      fun t : ℝ => ‖(∑ n ∈ Finset.range (⌊t + h⌋₊ + 1),
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ)) -
        (∑ n ∈ Finset.range (⌊t⌋₊ + 1),
          (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
            (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2 := by
    funext t
    rw [win_at_eq_sub_selberg χ X h hh t]
  have hA1 : Measurable fun t : ℝ => ∑ n ∈ Finset.range (⌊t + h⌋₊ + 1),
      (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
        (Real.exp (-(n : ℝ) / X) : ℂ) :=
    (measurable_of_countable fun m : ℕ => ∑ n ∈ Finset.range (m + 1),
        (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
          (Real.exp (-(n : ℝ) / X) : ℂ)).comp
      ((measurable_id.add measurable_const).nat_floor)
  have hA2 : Measurable fun t : ℝ => ∑ n ∈ Finset.range (⌊t⌋₊ + 1),
      (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
        (Real.exp (-(n : ℝ) / X) : ℂ) :=
    (measurable_of_countable fun m : ℕ => ∑ n ∈ Finset.range (m + 1),
        (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
          (Real.exp (-(n : ℝ) / X) : ℂ)).comp measurable_id.nat_floor
  rw [hfun]
  exact (hA1.sub hA2).norm.pow_const 2

theorem leaf_selberg_smoothed_split (hG : LeanLab.DERZ1997.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X h : ℝ), 2 ≤ X → 1 / 2 ≤ h → h ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X → ∀ χ : DirichletCharacter ℂ q,
        (∫ t : ℝ, ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ≤
          C * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 := by
  obtain ⟨C₁, hC₁, hL₁⟩ := leaf_selberg_smoothed_left_tail
  obtain ⟨C₂, hC₂, hL₂⟩ := leaf_selberg_smoothed_bulk_nonprincipal hG
  obtain ⟨C₃, hC₃, hL₃⟩ := leaf_selberg_smoothed_bulk_principal hG
  obtain ⟨C₄, hC₄, hL₄⟩ := leaf_selberg_smoothed_right_tail
  have hCfg : (0 : ℝ) < C₁ + C₂ + C₃ + C₄ := by linarith
  refine ⟨C₁ + C₂ + C₃ + C₄, hCfg, fun X h hX hh0 hhX q _ hqX χ => ?_⟩
  have hX' : (0 : ℝ) < X := by linarith
  have hh' : (0 : ℝ) < h := by linarith
  have hlog_nn : (0 : ℝ) ≤ Real.log (2 * (q : ℝ) * X) ^ 2 := sq_nonneg _
  have hK_nn : (0 : ℝ) ≤ X * h * Real.log (2 * (q : ℝ) * X) ^ 2 :=
    mul_nonneg (mul_nonneg hX'.le hh'.le) hlog_nn
  have hRHS_nn : (0 : ℝ) ≤
      (C₁ + C₂ + C₃ + C₄) * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hCfg.le hX'.le) hh'.le) hlog_nn
  have hh02 : (0 : ℝ) ≤ h := by linarith
  have hmeas := measurable_selberg_integrand (X := X) (h := h) χ hh02
  have hφae : AEStronglyMeasurable
      (fun t : ℝ => ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
          (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
            (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) volume :=
    hmeas.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume]
      (fun t : ℝ => ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
          (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
            (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) :=
    .of_forall fun _ => sq_nonneg _
  have hnn_s : ∀ s : Set ℝ, 0 ≤ᵐ[volume.restrict s]
      (fun t : ℝ => ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
          (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
            (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) :=
    fun s => .of_forall fun _ => sq_nonneg _
  have hset : Set.Ioi (-h) = Set.Ioc (-h) (3 * X) ∪ Set.Ioi (3 * X) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_Ioc, Set.mem_union]
    constructor
    · intro ht
      rcases le_or_gt t (3 * X) with ht3 | ht3
      · exact Or.inl ⟨ht, ht3⟩
      · exact Or.inr ht3
    · rintro (⟨htlt, -⟩ | ht3)
      · exact htlt
      · have h0 : (0 : ℝ) ≤ 3 * X := by linarith
        linarith
  have hdisj : Disjoint (Set.Ioc (-h) (3 * X)) (Set.Ioi (3 * X)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [Set.mem_Ioc] at ht1
    simp only [Set.mem_Ioi] at ht2
    linarith
  have htot : ∫⁻ t, ENNReal.ofReal
        (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume =
      ∫⁻ t in Set.Iic (-h), ENNReal.ofReal
          (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume +
        (∫⁻ t in Set.Ioc (-h) (3 * X), ENNReal.ofReal
            (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
              (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume +
          ∫⁻ t in Set.Ioi (3 * X), ENNReal.ofReal
            (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
              (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume) := by
    have h1 := lintegral_add_compl (μ := volume) (s := Set.Iic (-h)) measurableSet_Iic
      (f := fun t : ℝ => ENNReal.ofReal
        (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2))
    rw [Set.compl_Iic, hset, lintegral_union measurableSet_Ioi hdisj] at h1
    rw [← h1]
  have hB : ∫ t : ℝ, ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2 =
      (∫⁻ t, ENNReal.ofReal
        (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume).toReal :=
    integral_eq_lintegral_of_nonneg_ae hnn hφae
  have hpiece_left : ∫ t in Set.Iic (-h), ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2 =
      (∫⁻ t in Set.Iic (-h), ENNReal.ofReal
        (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume).toReal :=
    integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict _) (hnn_s _) hφae.restrict
  have hpiece_mid : ∫ t in Set.Ioc (-h) (3 * X), ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2 =
      (∫⁻ t in Set.Ioc (-h) (3 * X), ENNReal.ofReal
        (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume).toReal :=
    integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict _) (hnn_s _) hφae.restrict
  have hpiece_right : ∫ t in Set.Ioi (3 * X), ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2 =
      (∫⁻ t in Set.Ioi (3 * X), ENNReal.ofReal
        (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume).toReal :=
    integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict _) (hnn_s _) hφae.restrict
  by_cases htop : (∫⁻ t in Set.Iic (-h), ENNReal.ofReal
        (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume) = ⊤ ∨
      (∫⁻ t in Set.Ioc (-h) (3 * X), ENNReal.ofReal
        (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume) = ⊤ ∨
      (∫⁻ t in Set.Ioi (3 * X), ENNReal.ofReal
        (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume) = ⊤
  · rcases htop with hltop | hmtop | hrtop
    · have htop_total : ∫⁻ t, ENNReal.ofReal
          (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
              (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume = ⊤ := by
        rw [htot]
        exact ENNReal.add_eq_top.mpr (Or.inl hltop)
      rw [hB, htop_total, ENNReal.toReal_top]
      exact hRHS_nn
    · have htop_total : ∫⁻ t, ENNReal.ofReal
          (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
              (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume = ⊤ := by
        rw [htot]
        exact ENNReal.add_eq_top.mpr (Or.inr (ENNReal.add_eq_top.mpr (Or.inl hmtop)))
      rw [hB, htop_total, ENNReal.toReal_top]
      exact hRHS_nn
    · have htop_total : ∫⁻ t, ENNReal.ofReal
          (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
              (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume = ⊤ := by
        rw [htot]
        exact ENNReal.add_eq_top.mpr (Or.inr (ENNReal.add_eq_top.mpr (Or.inr hrtop)))
      rw [hB, htop_total, ENNReal.toReal_top]
      exact hRHS_nn
  · have hl : (∫⁻ t in Set.Iic (-h), ENNReal.ofReal
          (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
              (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume) ≠ ⊤ :=
        fun h => htop (Or.inl h)
    have hm' : (∫⁻ t in Set.Ioc (-h) (3 * X), ENNReal.ofReal
          (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
              (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume) ≠ ⊤ :=
        fun h => htop (Or.inr (Or.inl h))
    have hr : (∫⁻ t in Set.Ioi (3 * X), ENNReal.ofReal
          (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
              (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume) ≠ ⊤ :=
        fun h => htop (Or.inr (Or.inr h))
    have hadd : (∫⁻ t in Set.Iic (-h), ENNReal.ofReal
            (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                  (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume +
          (∫⁻ t in Set.Ioc (-h) (3 * X), ENNReal.ofReal
              (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                  (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                    (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume +
            ∫⁻ t in Set.Ioi (3 * X), ENNReal.ofReal
              (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                  (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                    (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume)).toReal =
        (∫⁻ t in Set.Iic (-h), ENNReal.ofReal
            (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                  (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume).toReal +
          (∫⁻ t in Set.Ioc (-h) (3 * X), ENNReal.ofReal
            (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                  (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume).toReal +
          (∫⁻ t in Set.Ioi (3 * X), ENNReal.ofReal
            (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                  (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume).toReal := by
      have hne : (∫⁻ t in Set.Ioc (-h) (3 * X), ENNReal.ofReal
            (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                  (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume +
          ∫⁻ t in Set.Ioi (3 * X), ENNReal.ofReal
            (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                  (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hm', hr⟩
      rw [ENNReal.toReal_add hl hne, ENNReal.toReal_add hm' hr]
      ring
    have hmid_le : ∫ t in Set.Ioc (-h) (3 * X), ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2 ≤
        (C₂ + C₃) * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 := by
      by_cases hχ : χ = 1
      · have hb := hL₃ X h hX hh0 hhX q hqX χ hχ
        have e : (C₂ + C₃) * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 =
            C₃ * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 +
              C₂ * (X * h * Real.log (2 * (q : ℝ) * X) ^ 2) := by ring
        have hle2 : 0 ≤ C₂ * (X * h * Real.log (2 * (q : ℝ) * X) ^ 2) :=
          mul_nonneg hC₂.le hK_nn
        rw [e]
        linarith
      · have hb := hL₂ X h hX hh0 hhX q hqX χ hχ
        have e : (C₂ + C₃) * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 =
            C₂ * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 +
              C₃ * (X * h * Real.log (2 * (q : ℝ) * X) ^ 2) := by ring
        have hle3 : 0 ≤ C₃ * (X * h * Real.log (2 * (q : ℝ) * X) ^ 2) :=
          mul_nonneg hC₃.le hK_nn
        rw [e]
        linarith
    calc ∫ t : ℝ, ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
            (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
              (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2
        = (∫⁻ t, ENNReal.ofReal
            (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                  (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume).toReal := hB
      _ = (∫⁻ t in Set.Iic (-h), ENNReal.ofReal
              (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                  (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                    (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume).toReal +
          (∫⁻ t in Set.Ioc (-h) (3 * X), ENNReal.ofReal
              (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                  (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                    (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume).toReal +
          (∫⁻ t in Set.Ioi (3 * X), ENNReal.ofReal
              (‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                  (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                    (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) ∂volume).toReal := by
          rw [htot]
          exact hadd
      _ = (∫ t in Set.Iic (-h), ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                  (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) +
          (∫ t in Set.Ioc (-h) (3 * X), ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                  (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) +
          (∫ t in Set.Ioi (3 * X), ‖(∑ n ∈ Ioc ⌊t⌋₊ ⌊t + h⌋₊,
                (((Λ n : ℝ) : ℂ) * χ (n : ZMod q) - (if χ = 1 then (1 : ℂ) else 0)) *
                  (Real.exp (-(n : ℝ) / X) : ℂ))‖ ^ 2) := by
          rw [← hpiece_left, ← hpiece_mid, ← hpiece_right]
      _ ≤ C₁ * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 +
          (C₂ + C₃) * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 +
          C₄ * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 := by
          have e1 := hL₁ X h hX hh0 hhX q hqX χ
          have e3 := hL₄ X h hX hh0 hhX q hqX χ
          linarith
      _ = (C₁ + C₂ + C₃ + C₄) * X * h * Real.log (2 * (q : ℝ) * X) ^ 2 := by ring

end

end LeanLab.BHP1997.GrhRoute1227
