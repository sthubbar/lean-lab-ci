import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7
import LeanLab.HelfgottMajor.ZeroCount1623
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12P1_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12G_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12M_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12C_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12L0_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12L1_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12L2_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12L3_z4q7
/-!
# Helper module for Feed1122BandZeroFree: conductor twelve (tag z4q7)
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
set_option maxHeartbeats 40000000
set_option Elab.async false
variable {q : ℕ} [NeZero q]
lemma EL_main_beats_window_twelve_z4q7 (χ : DirichletCharacter ℂ 12) (hχ : χ.IsPrimitive) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 1 < s.im → s.im ≤ 2 * Real.pi * Real.exp 1 / (12 : ℝ) →
      ‖s‖ * ‖s + 1‖ / 12 * (12 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 12) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(12 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 12) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 12) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 12) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 12) ^ (-s - 1) / 12)‖ := by
  intro s hσ₀ hσ₁ ht₀ ht₁
  have hTb : s.im ≤ (143/100 : ℝ) := ht₁.trans height_twelve_le_z4q7
  have hlow : 1 ≤ s.im := le_of_lt ht₀
  rcases le_or_gt s.re ((((5:ℚ)/(8)) : ℚ) : ℝ) with hre0 | hre0
  · have h0 : s.re ≤ ((5:ℝ)/8) := by rwa [hc_5_8_z4q7] at hre0
    exact EL_part0_z4q7 χ hχ s hσ₀ hσ₁ ht₀ ht₁ h0
  · have h0 : ((5:ℝ)/8) < s.re := by rwa [hc_5_8_z4q7] at hre0
    by_cases h1 : s.re ≤ ((3:ℝ)/4)
    · exact EL_part1_z4q7 χ hχ s hσ₀ hσ₁ ht₀ ht₁ h0 h1
    · push_neg at h1
      by_cases h2 : s.re ≤ ((7:ℝ)/8)
      · exact EL_part2_z4q7 χ hχ s hσ₀ hσ₁ ht₀ ht₁ h1 h2
      · push_neg at h2
        exact EL_part3_z4q7 χ hχ s hσ₀ hσ₁ ht₀ ht₁ h2
lemma LFunction_ne_zero_right_twelve_z4q7 (χ : DirichletCharacter ℂ 12) (hχ : χ.IsPrimitive)
    {s : ℂ} (hsre0 : 1/2 ≤ s.re) (hsre1 : s.re ≤ 1) (hsim0 : 1 < s.im)
    (hsimT : s.im ≤ 2 * Real.pi * Real.exp 1 / (12 : ℝ)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hLzero
  have hs1 : s ≠ 1 := by
    intro h; have hi := congrArg Complex.im h; simp at hi; linarith
  have hsrepos : 0 < s.re := by linarith
  have hEM := LFunction_sub_Tactual_bound_z4q7 (q := 12) χ hsrepos hs1
  have hB := EL_main_beats_window_twelve_z4q7 χ hχ s hsre0 hsre1 hsim0 hsimT
  let Ta : ℕ → ℂ := fun a =>
    (Finset.range 3).sum (fun n => (((12*n+a : ℕ) : ℂ)^(-s))) +
      (((3*12+a : ℕ) : ℂ)^(-s)) * ((((3*12+a : ℕ) : ℂ)/(12 : ℂ))*(s-1)⁻¹ + 1/2 +
        (12 : ℂ)*s/(12*(((3*12+a : ℕ) : ℂ))))
  have hmain_eq : (12 : ℂ)^(-s) * ∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 12) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 12) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 12) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 12) ^ (-s - 1) / 12) =
      (Finset.Icc 1 12).sum (fun a : ℕ => χ a * Ta a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hsingle := EM2_single_eq_z4q7 12 (by norm_num) a (Finset.mem_Icc.mp ha).1 s hs1
    calc
      (12 : ℂ)^(-s) * (χ a * ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 12) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 12) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 12) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 12) ^ (-s - 1) / 12)) =
          χ a * ((12 : ℂ)^(-s) * ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 12) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 12) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 12) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 12) ^ (-s - 1) / 12)) := by ring
      _ = χ a * Ta a := by
        exact congrArg (fun z : ℂ => χ a * z) (by simpa [Ta] using hsingle)
  have hB' : ‖(Finset.Icc 1 12).sum (fun a : ℕ => χ a * Ta a)‖ >
      ‖s‖ * ‖s + 1‖ / 12 * (12 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 12) ^ (-s.re - 1)) / (s.re + 1) := by
    rw [← hmain_eq]
    simpa only using hB
  have hLEA : ‖DirichletCharacter.LFunction χ s - (Finset.Icc 1 12).sum (fun a : ℕ => χ a * Ta a)‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * (12 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 12) ^ (-s.re - 1)) / (s.re + 1) := by
    simpa [Ta] using hEM
  have htri : ‖(Finset.Icc 1 12).sum (fun a : ℕ => χ a * Ta a)‖ ≤
      ‖DirichletCharacter.LFunction χ s‖ + ‖DirichletCharacter.LFunction χ s -
        (Finset.Icc 1 12).sum (fun a : ℕ => χ a * Ta a)‖ := by
    calc ‖(Finset.Icc 1 12).sum (fun a : ℕ => χ a * Ta a)‖
        = ‖DirichletCharacter.LFunction χ s - (DirichletCharacter.LFunction χ s -
            (Finset.Icc 1 12).sum (fun a : ℕ => χ a * Ta a))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  rw [hLzero] at hLEA htri
  simp at hLEA htri
  linarith
lemma window_empty_of_twelve_z4q7 (χ : DirichletCharacter ℂ 12) (hχ : χ.IsPrimitive) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (12 : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ := by
  rw [Finset.filter_eq_empty_iff]; intro ρ hρmem hρim
  obtain ⟨hρim0, hρim1⟩ := hρim
  have hmem := (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (12 : ℝ))).mem_toFinset.mp hρmem
  rw [stripZeros] at hmem
  obtain ⟨hL, hre0, hre1, himabs⟩ := hmem
  have hzf : ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 1 → 1 < z.im →
      z.im ≤ 2 * Real.pi * Real.exp 1 / (12 : ℝ) → DirichletCharacter.LFunction χ z ≠ 0 := by
    intro z h0 h1 h2 h3; exact LFunction_ne_zero_right_twelve_z4q7 χ hχ h0 h1 h2 h3
  have hleT : ρ.im ≤ 2 * Real.pi * Real.exp 1 / (12 : ℝ) := (abs_le.mp himabs).2
  by_cases hhalf : 1/2 ≤ ρ.re
  · exact hzf ρ hhalf (le_of_lt hre1) hρim1 hleT hL
  · push_neg at hhalf
    have hrefl := LFunction_one_sub_conj_eq_zero_z4q7 χ hχ (by decide : (12 : ℕ) ≠ 1) hL hre0 hre1
    let z : ℂ := 1 - (starRingEnd ℂ) ρ
    have hzre : z.re = 1 - ρ.re := by simp [z]
    have hzim : z.im = ρ.im := by simp [z]
    exact hzf z (by rw [hzre]; linarith) (by rw [hzre]; linarith)
      (by rw [hzim]; exact hρim1) (by rw [hzim]; exact hleT) hrefl
lemma band_window_zero_free_level_twelve_aux_z4q7 (χ : DirichletCharacter ℂ q) [NeZero q]
    (hχ : χ.IsPrimitive) (hq : q = 12) :
    ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  subst hq
  intro ρ hρ
  by_contra hle
  have hgt : 1 < ρ.im := not_le.mp hle
  have hmem : ρ ∈ (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (12 : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) := by
    refine Finset.mem_filter.mpr ⟨?_, by linarith, hgt⟩
    exact (stripZeros_finite χ _).mem_toFinset.mpr hρ
  rw [window_empty_of_twelve_z4q7 χ hχ] at hmem
  simp at hmem
end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
