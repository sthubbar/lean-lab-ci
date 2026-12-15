/-
Split of helfgott_weighted_total_lower from Decomp379b.lean for FREE-nv-12 task9616.
The target theorem is in LeanLab.Ternary.Task379.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Task379
import LeanLab.Helfgott2013.Slip

namespace LeanLab.Ternary.Task379

open Finset
open MeasureTheory
open scoped ArithmeticFunction
open Real

/-- LEAF: The actual Fourier integrand is integrable on the unit circle.
This is the integrability prerequisite for the Fourier inversion identity.
From Helfgott pages 69 and 70, equation 7.49. -/
theorem helfgott_integrand_integrable (N : ℕ) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    IntegrableOn (fun α : ℝ => LeanLab.Helfgott2013.helfgottIntegrand N α) (Set.Icc 0 1) := by sorry

/-- LEAF: The Fourier integral of the integrand equals the finite weighted total.
This is the Fourier inversion identity, equation 7.49.
The integral over [0,1] of helfgottIntegrand N equals weightedTotal N (helfgottTripleWeight N). -/
theorem helfgott_fourier_identity (N : ℕ) (ho : Odd N) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    (∫ α in (0 : ℝ)..1, LeanLab.Helfgott2013.helfgottIntegrand N α) = weightedTotal N (helfgottTripleWeight N) := by sorry

/-- LEAF: The real part of the major arc integral is at least 1.058259 * xOf N² / κ.
This is the major arc lower bound, equation 7.25.
The major arcs are the periodic union of open arcs about reduced rational centres. -/
theorem helfgott_major_integral_lower (N : ℕ) (ho : Odd N) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    (∫ α in LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N), (LeanLab.Helfgott2013.helfgottIntegrand N α).re)
      ≥ 1.058259 * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := by sorry

/-- LEAF: The norm integral on the minor arcs is at most 0.97757 * xOf N² / κ.
This is the minor arc upper bound, equation 7.48 with the corrected arithmetic from Slip.
The minor arcs are the complement of the major arcs in the unit circle. -/
theorem helfgott_minor_norm_integral_upper (N : ℕ) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    ∫ α in (Set.Icc 0 1 \ LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N)),
        ‖LeanLab.Helfgott2013.helfgottIntegrand N α‖
      ≤ 0.97757 * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := by sorry

/-- LEAF: The real part of the full integral is at least the major arc real integral minus the minor arc norm integral.
This is the triangle inequality step: Re(∫_major + ∫_minor) ≥ Re(∫_major) - ‖∫_minor‖ ≥ Re(∫_major) - ∫_minor ‖·‖. -/
theorem helfgott_real_integral_lower (N : ℕ) (ho : Odd N) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    (∫ α in (0 : ℝ)..1, (LeanLab.Helfgott2013.helfgottIntegrand N α).re)
      ≥ (∫ α in LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N), (LeanLab.Helfgott2013.helfgottIntegrand N α).re)
        - ∫ α in (Set.Icc 0 1 \ LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N)), ‖LeanLab.Helfgott2013.helfgottIntegrand N α‖ := by sorry

/-- LEAF: The numerical combination 1.058259 - 0.97757 ≥ 0.08068.
This is the arithmetic step combining the major and minor arc bounds. -/
theorem helfgott_coefficient_gap : (1.058259 : ℝ) - 0.97757 ≥ 0.08068 := by sorry

/-- Assembly theorem: the full weighted total lower bound.
This is the target statement helfgott_weighted_total_lower with _F9616 suffix,
proved from the LEAF lemmas above with NO sorry. -/
theorem helfgott_weighted_total_lower_F9616 (N : ℕ) (ho : Odd N) (hN : (10 : ℝ) ^ (27 : ℕ) ≤ N) :
    0.08068 * LeanLab.Helfgott2013.xOf N ^ 2 / LeanLab.Helfgott2013.κ ≤ weightedTotal N (helfgottTripleWeight N) := by
  have h₁ : (∫ α in (0 : ℝ)..1, (LeanLab.Helfgott2013.helfgottIntegrand N α).re) ≥ (∫ α in LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N), (LeanLab.Helfgott2013.helfgottIntegrand N α).re) - ∫ α in (Set.Icc 0 1 \ LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N)), ‖LeanLab.Helfgott2013.helfgottIntegrand N α‖ := by
    apply helfgott_real_integral_lower N ho hN
  
  have h₂ : (∫ α in LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N), (LeanLab.Helfgott2013.helfgottIntegrand N α).re) ≥ 1.058259 * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := by
    apply helfgott_major_integral_lower N ho hN
  
  have h₃ : ∫ α in (Set.Icc 0 1 \ LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N)), ‖LeanLab.Helfgott2013.helfgottIntegrand N α‖ ≤ 0.97757 * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := by
    apply helfgott_minor_norm_integral_upper N hN
  
  have h₄ : (∫ α in (0 : ℝ)..1, (LeanLab.Helfgott2013.helfgottIntegrand N α).re) ≥ (1.058259 : ℝ) * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ - (0.97757 : ℝ) * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := by
    have h₄₁ : (∫ α in (0 : ℝ)..1, (LeanLab.Helfgott2013.helfgottIntegrand N α).re) ≥ (∫ α in LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N), (LeanLab.Helfgott2013.helfgottIntegrand N α).re) - ∫ α in (Set.Icc 0 1 \ LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N)), ‖LeanLab.Helfgott2013.helfgottIntegrand N α‖ := h₁
    have h₄₂ : (∫ α in LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N), (LeanLab.Helfgott2013.helfgottIntegrand N α).re) ≥ 1.058259 * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := h₂
    have h₄₃ : ∫ α in (Set.Icc 0 1 \ LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N)), ‖LeanLab.Helfgott2013.helfgottIntegrand N α‖ ≤ 0.97757 * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := h₃
    have h₄₄ : (∫ α in LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N), (LeanLab.Helfgott2013.helfgottIntegrand N α).re) - ∫ α in (Set.Icc 0 1 \ LeanLab.Helfgott2013.helfgottMajorArcs (LeanLab.Helfgott2013.xOf N)), ‖LeanLab.Helfgott2013.helfgottIntegrand N α‖ ≥ 1.058259 * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ - 0.97757 * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := by
      linarith
    linarith
  
  have h₅ : (1.058259 : ℝ) * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ - (0.97757 : ℝ) * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ = (1.058259 - 0.97757 : ℝ) * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := by
    ring
    <;> field_simp [LeanLab.Helfgott2013.κ_pos]
    <;> ring
  
  have h₆ : (1.058259 - 0.97757 : ℝ) ≥ 0.08068 := by
    norm_num at helfgott_coefficient_gap ⊢
    <;> linarith
  
  have h₇ : (1.058259 : ℝ) * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ - (0.97757 : ℝ) * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ ≥ 0.08068 * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := by
    have h₇₁ : (1.058259 : ℝ) * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ - (0.97757 : ℝ) * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ = (1.058259 - 0.97757 : ℝ) * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := by rw [h₅]
    rw [h₇₁]
    have h₇₂ : 0 ≤ (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := by positivity
    have h₇₃ : (1.058259 - 0.97757 : ℝ) ≥ 0.08068 := h₆
    have h₇₄ : (1.058259 - 0.97757 : ℝ) * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ ≥ 0.08068 * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := by
      have h₇₅ : (1.058259 - 0.97757 : ℝ) * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ = ((1.058259 - 0.97757 : ℝ)) * ((LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ) := by ring
      have h₇₆ : 0.08068 * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ = (0.08068 : ℝ) * ((LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ) := by ring
      rw [h₇₅, h₇₆]
      nlinarith
    linarith
  
  have h₈ : (∫ α in (0 : ℝ)..1, (LeanLab.Helfgott2013.helfgottIntegrand N α).re) ≥ 0.08068 * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := by
    linarith
  
  have h₉ : (∫ α in (0 : ℝ)..1, LeanLab.Helfgott2013.helfgottIntegrand N α) = weightedTotal N (helfgottTripleWeight N) := by
    apply helfgott_fourier_identity N ho hN
  
  have h₁₀ : (∫ α in (0 : ℝ)..1, (LeanLab.Helfgott2013.helfgottIntegrand N α).re) = (∫ α in (0 : ℝ)..1, LeanLab.Helfgott2013.helfgottIntegrand N α).re := by
    simp [Complex.ext_iff, intervalIntegral.integral_congr]
    <;>
    (try norm_num) <;>
    (try ring_nf) <;>
    (try simp_all [Complex.ext_iff]) <;>
    (try norm_num) <;>
    (try linarith)
    <;>
    aesop
  
  have h₁₁ : (weightedTotal N (helfgottTripleWeight N) : ℂ) = (weightedTotal N (helfgottTripleWeight N) : ℝ) := by
    norm_cast
    <;> simp [Complex.ext_iff]
    <;> norm_num
  
  have h₁₂ : (∫ α in (0 : ℝ)..1, LeanLab.Helfgott2013.helfgottIntegrand N α).re = (weightedTotal N (helfgottTripleWeight N) : ℝ) := by
    rw [h₉]
    <;> simp [h₁₁, Complex.ext_iff]
    <;> norm_cast
    <;> simp [weightedTotal]
    <;> norm_num
  
  have h₁₃ : (∫ α in (0 : ℝ)..1, (LeanLab.Helfgott2013.helfgottIntegrand N α).re) = (weightedTotal N (helfgottTripleWeight N) : ℝ) := by
    rw [h₁₀, h₁₂]
  
  have h₁₄ : (weightedTotal N (helfgottTripleWeight N) : ℝ) ≥ 0.08068 * (LeanLab.Helfgott2013.xOf N : ℝ) ^ 2 / LeanLab.Helfgott2013.κ := by
    linarith
  
  have h₁₅ : 0.08068 * LeanLab.Helfgott2013.xOf N ^ 2 / LeanLab.Helfgott2013.κ ≤ weightedTotal N (helfgottTripleWeight N) := by
    exact_mod_cast h₁₄
  
  exact h₁₅

end LeanLab.Ternary.Task379