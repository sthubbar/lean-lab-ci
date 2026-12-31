import LeanLab.Tolev2009.PublishedTheorem
import LeanLab.HeathBrown1985.Statements
import LeanLab.Tolev2009.CoefficientMoment314
import LeanLab.PNTPort.BV.Helpers
import LeanLab.PNTPort.BV.FromSW
import LeanLab.PNTPort.BVMax.Primes
import LeanLab.PNTPort.PsiChi.Unconditional
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option maxHeartbeats 2000000

open Finset Real MeasureTheory
open LeanLab.PNTPort.BVMax

open LeanLab.Tolev2009 LeanLab.Tolev2009.Faithful


namespace K7q2Proof.Helpers

/-- Scalar branch nonnegativity for the positive homogeneous polynomials. -/
theorem positivePart_nonneg_scalar_k7q2 (j : ℕ) (b0 b1 b2 d0 d1 d2 : ℝ)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) :
    0 ≤ (if j = 1 then d0 * b1 * b2 + b0 * d1 * b2 + b0 * b1 * d2
      else if j = 2 then d0 * d1 * b2 + d0 * b1 * d2 + b0 * d1 * d2
      else if j = 3 then d0 * d1 * d2 else 0) := by
  split_ifs <;> positivity


/-- Scalar norm version of the homogeneous degree bound. -/
theorem homogeneous_norm_le_scalar_k7q2 (j : ℕ) (b0 b1 b2 d0 d1 d2 : ℂ)
    (B0 B1 B2 D0 D1 D2 : ℝ)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hb0 : ‖b0‖ ≤ B0) (hb1 : ‖b1‖ ≤ B1) (hb2 : ‖b2‖ ≤ B2)
    (hd0 : ‖d0‖ ≤ D0) (hd1 : ‖d1‖ ≤ D1) (hd2 : ‖d2‖ ≤ D2) :
    ‖(if j = 1 then d0 * b1 * b2 + b0 * d1 * b2 + b0 * b1 * d2
      else if j = 2 then d0 * d1 * b2 + d0 * b1 * d2 + b0 * d1 * d2
      else if j = 3 then d0 * d1 * d2 else 0)‖ ≤
    (if j = 1 then D0 * B1 * B2 + B0 * D1 * B2 + B0 * B1 * D2
      else if j = 2 then D0 * D1 * B2 + D0 * B1 * D2 + B0 * D1 * D2
      else if j = 3 then D0 * D1 * D2 else 0) := by
  split_ifs
  · calc ‖d0 * b1 * b2 + b0 * d1 * b2 + b0 * b1 * d2‖
        ≤ ‖d0 * b1 * b2 + b0 * d1 * b2‖ + ‖b0 * b1 * d2‖ := norm_add_le _ _
      _ ≤ (‖d0 * b1 * b2‖ + ‖b0 * d1 * b2‖) + ‖b0 * b1 * d2‖ := by
          have h := norm_add_le (d0 * b1 * b2) (b0 * d1 * b2); linarith
      _ ≤ D0 * B1 * B2 + B0 * D1 * B2 + B0 * B1 * D2 := by
          simp only [norm_mul]; gcongr
  · calc ‖d0 * d1 * b2 + d0 * b1 * d2 + b0 * d1 * d2‖
        ≤ ‖d0 * d1 * b2 + d0 * b1 * d2‖ + ‖b0 * d1 * d2‖ := norm_add_le _ _
      _ ≤ (‖d0 * d1 * b2‖ + ‖d0 * b1 * d2‖) + ‖b0 * d1 * d2‖ := by
          have h := norm_add_le (d0 * d1 * b2) (d0 * b1 * d2); linarith
      _ ≤ D0 * D1 * B2 + D0 * B1 * D2 + B0 * D1 * D2 := by
          simp only [norm_mul]; gcongr
  · simp only [norm_mul]; gcongr
  · simp

end K7q2Proof.Helpers

namespace K7q2Proof.Decomp286aDefs



end K7q2Proof.Decomp286aDefs

namespace K7q2Proof.EFdom

/-- Taking absolute values removes the bounded third weight. -/
theorem EF_dominate_k7q2 (F G : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℝ)
    (lam : ℕ → ℝ) (l₃ : ℕ) (B c : ℝ) (N : ℕ)
    (hlam : ∀ k, |lam k| ≤ 1) (hc : 0 ≤ c)
    (hG : ∀ k l, 0 ≤ G k l)
    (hFG : ∀ k l, (∀ i, 1 ≤ k i) → (∀ i, Nat.Coprime (l i) (k i)) →
      |F k l| ≤ c * G k l) :
    EF F lam l₃ B N ≤ c * EF G (fun _ => 1) l₃ B N := by
  unfold EF
  simp only [mul_sum]
  apply sum_le_sum
  intro k₁ hk₁
  apply sum_le_sum
  intro k₂ hk₂
  have h0 := mul_nonneg hc (innerF_nonneg G (fun _ => 1) l₃
    ⌊(N : ℝ) ^ ((1 : ℝ) / 3) * Real.log N ^ (-B)⌋₊ k₁ k₂)
  unfold innerF
  refine Real.iSup_le (fun l₁ => Real.iSup_le (fun h₁ => Real.iSup_le
    (fun l₂ => Real.iSup_le (fun h₂ => ?_) h0) h0) h0) h0
  have hs : |∑ k₃ ∈ (Icc 1 ⌊(N : ℝ) ^ ((1 : ℝ) / 3) * Real.log N ^ (-B)⌋₊).filter
      (fun k₃ => Nat.Coprime k₃ l₃), lam k₃ * F ![k₁, k₂, k₃] ![l₁, l₂, l₃]| ≤
      c * |∑ k₃ ∈ (Icc 1 ⌊(N : ℝ) ^ ((1 : ℝ) / 3) * Real.log N ^ (-B)⌋₊).filter
      (fun k₃ => Nat.Coprime k₃ l₃), (1 : ℝ) * G ![k₁, k₂, k₃] ![l₁, l₂, l₃]| := by
    rw [abs_of_nonneg (sum_nonneg fun _ _ => mul_nonneg (by norm_num) (hG _ _)), mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k₃ hk₃
    rw [abs_mul, one_mul]
    have h1 := (mem_Icc.mp hk₁).1
    have h2 := (mem_Icc.mp hk₂).1
    have h3 := (mem_Icc.mp (mem_filter.mp hk₃).1).1
    have hc1 := (mem_filter.mp h₁).2
    have hc2 := (mem_filter.mp h₂).2
    have hc3 := (mem_filter.mp hk₃).2.symm
    exact (mul_le_of_le_one_left (abs_nonneg _) (hlam k₃)).trans
      (hFG _ _ (by intro i; fin_cases i <;> assumption)
        (by intro i; fin_cases i <;> assumption))
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ hc)
  exact le_iSup2 _ _ (fun l₁ l₂ => |∑ k₃ ∈
    (Icc 1 ⌊(N : ℝ) ^ ((1 : ℝ) / 3) * Real.log N ^ (-B)⌋₊).filter
      (fun k₃ => Nat.Coprime k₃ l₃), (1 : ℝ) * G ![k₁, k₂, k₃] ![l₁, l₂, l₃]|)
    (fun _ _ => abs_nonneg _) h₁ h₂

end K7q2Proof.EFdom


-- copied from ArcGeometry314.lean with namespace K7q2Proof.ArcGeometry314
/-
AI wrote this Lean code. Codex task314.
Binary Goldbach is open.
Source: Tolev 2009 page 3, the rational major arcs.
These elementary geometry results support the rational arc expansion leaf.
-/

open Finset Real MeasureTheory
namespace K7q2Proof.ArcGeometry314
open LeanLab.Tolev2009 LeanLab.Tolev2009.Faithful

/-- Tolev page 3, clear the positive denominator in one rational arc. -/
theorem arc_membership_scaled_k7q2 (q a : ℕ) (τ x : ℝ) (hq : 1 ≤ q)
    (hx : x ∈ Set.Icc ((a : ℝ) / q - 1 / (q * τ)) ((a : ℝ) / q + 1 / (q * τ))) :
    (a : ℝ) - 1 / τ ≤ x * q ∧ x * q ≤ (a : ℝ) + 1 / τ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hl : (a : ℝ) / q - 1 / (q * τ) = ((a : ℝ) - 1 / τ) / q := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hr : (a : ℝ) / q + 1 / (q * τ) = ((a : ℝ) + 1 / τ) / q := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [Set.mem_Icc, hl, hr] at hx
  exact ⟨(div_le_iff₀ hq0).mp hx.1, (le_div_iff₀ hq0).mp hx.2⟩

/-- Tolev page 3, intersecting narrow arcs have equal rational centres. -/
theorem overlap_cross_product_k7q2 (q r a b : ℕ) (τ x : ℝ)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hτ : (q : ℝ) + r < τ)
    (ha : x ∈ Set.Icc ((a : ℝ) / q - 1 / (q * τ)) ((a : ℝ) / q + 1 / (q * τ)))
    (hb : x ∈ Set.Icc ((b : ℝ) / r - 1 / (r * τ)) ((b : ℝ) / r + 1 / (r * τ))) :
    a * r = b * q := by
  obtain ⟨ha₁, ha₂⟩ := arc_membership_scaled_k7q2 q a τ x hq ha
  obtain ⟨hb₁, hb₂⟩ := arc_membership_scaled_k7q2 r b τ x hr hb
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hτ0 : 0 < τ := by linarith
  have hsmall : ((q : ℝ) + r) / τ < 1 := (div_lt_one hτ0).mpr hτ
  have hd₁ : -1 < (a : ℝ) * r - (b : ℝ) * q := by
    have h1 := mul_le_mul_of_nonneg_right ha₂ hr0.le
    have h2 := mul_le_mul_of_nonneg_right hb₁ hq0.le
    have hid : ((q : ℝ) + r) / τ = (q : ℝ) / τ + (r : ℝ) / τ := by ring
    rw [hid] at hsmall
    simp only [div_eq_mul_inv] at hsmall h1 h2
    nlinarith
  have hd₂ : (a : ℝ) * r - (b : ℝ) * q < 1 := by
    have h1 := mul_le_mul_of_nonneg_right ha₁ hr0.le
    have h2 := mul_le_mul_of_nonneg_right hb₂ hq0.le
    have hid : ((q : ℝ) + r) / τ = (q : ℝ) / τ + (r : ℝ) / τ := by ring
    rw [hid] at hsmall
    simp only [div_eq_mul_inv] at hsmall h1 h2
    nlinarith
  have hdi₁ : (-1 : ℤ) < (a : ℤ) * r - (b : ℤ) * q := by exact_mod_cast hd₁
  have hdi₂ : (a : ℤ) * r - (b : ℤ) * q < 1 := by exact_mod_cast hd₂
  have he : (a : ℤ) * r = (b : ℤ) * q := by omega
  exact_mod_cast he

/-- Tolev page 3, two different reduced rational arcs are disjoint. -/
theorem reduced_arcs_disjoint_k7q2 (q r a b : ℕ) (τ : ℝ)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hτ : (q : ℝ) + r < τ)
    (ha : Nat.Coprime a q) (hb : Nat.Coprime b r) (hne : (q, a) ≠ (r, b)) :
    Disjoint (Set.Icc ((a : ℝ) / q - 1 / (q * τ)) ((a : ℝ) / q + 1 / (q * τ)))
      (Set.Icc ((b : ℝ) / r - 1 / (r * τ)) ((b : ℝ) / r + 1 / (r * τ))) := by
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  have he := overlap_cross_product_k7q2 q r a b τ x hq hr hτ hxa hxb
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hf : (a : ℚ) / q = (b : ℚ) / r := (div_eq_div_iff hqQ hrQ).mpr (by exact_mod_cast he)
  have hi := Rat.div_int_inj (show (0 : ℤ) < q by exact_mod_cast (show 0 < q by omega))
    (show (0 : ℤ) < r by exact_mod_cast (show 0 < r by omega))
    (by simpa using ha) (by simpa using hb) hf
  apply hne
  have hab : a = b := by exact_mod_cast hi.1
  have hqr : q = r := by exact_mod_cast hi.2
  simp [hab, hqr]

/-- Tolev page 3, every complete arc lies in the chosen unit interval. -/
theorem arc_subset_unit_k7q2 (q a : ℕ) (τ : ℝ) (hq : 1 ≤ q) (ha : a < q)
    (hτ : (q : ℝ) + 1 ≤ τ) :
    Set.Icc ((a : ℝ) / q - 1 / (q * τ)) ((a : ℝ) / q + 1 / (q * τ)) ⊆
      Set.Icc (-1 / τ) (1 - 1 / τ) := by
  intro x hx
  obtain ⟨hl, hr⟩ := arc_membership_scaled_k7q2 q a τ x hq hx
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have haq : (a : ℝ) ≤ q - 1 := by
    have hh : (a : ℝ) + 1 ≤ q := by exact_mod_cast (show a + 1 ≤ q by omega)
    linarith
  have hτ0 : 0 < τ := by linarith
  have hinv : 0 ≤ 1 / τ := by positivity
  have hsize : ((q : ℝ) + 1) * (1 / τ) ≤ 1 := by
    simpa only [div_eq_mul_inv, one_mul] using (div_le_one hτ0).mpr hτ
  constructor
  · apply (mul_le_mul_iff_right₀ hq0).mp
    have hh := mul_nonneg (sub_nonneg.mpr hq1) hinv
    simp only [div_eq_mul_inv, one_mul, neg_one_mul] at hl hh ⊢
    nlinarith
  · apply (mul_le_mul_iff_right₀ hq0).mp
    simp only [div_eq_mul_inv] at hr hsize ⊢
    nlinarith



/-- Tolev page 3, rewrite the major arcs as one finite union. -/
theorem majorArcs_eq_union_k7q2 (Q τ : ℝ) :
    majorArcs Q τ = ⋃ p ∈ ((Icc 1 ⌊Q⌋₊).sigma (fun q => (range q).filter (fun a => Nat.Coprime a q))),
      Set.Icc ((p.2 : ℝ) / p.1 - 1 / (p.1 * τ))
        ((p.2 : ℝ) / p.1 + 1 / (p.1 * τ)) := by
  ext x
  simp [majorArcs, and_assoc, and_comm, and_left_comm]

/-- Tolev page 3, the finite family of complete major arcs is pairwise disjoint. -/
theorem arc_family_disjoint_k7q2 (Q τ : ℝ) (hQ : 1 ≤ Q) (hτ : 2 * Q < τ) :
    Set.Pairwise (↑(((Icc 1 ⌊Q⌋₊).sigma (fun q => (range q).filter (fun a => Nat.Coprime a q))))) (fun p s : Σ _ : ℕ, ℕ => Disjoint
      (Set.Icc ((p.2 : ℝ) / p.1 - 1 / (p.1 * τ)) ((p.2 : ℝ) / p.1 + 1 / (p.1 * τ)))
      (Set.Icc ((s.2 : ℝ) / s.1 - 1 / (s.1 * τ)) ((s.2 : ℝ) / s.1 + 1 / (s.1 * τ)))) := by
  intro p hp s hs hne
  obtain ⟨hpq, hpa⟩ := mem_sigma.mp hp
  obtain ⟨hsq, hsa⟩ := mem_sigma.mp hs
  have hpQ : (p.1 : ℝ) ≤ Q :=
    (Nat.cast_le.mpr (mem_Icc.mp hpq).2).trans (Nat.floor_le (by linarith))
  have hsQ : (s.1 : ℝ) ≤ Q :=
    (Nat.cast_le.mpr (mem_Icc.mp hsq).2).trans (Nat.floor_le (by linarith))
  apply reduced_arcs_disjoint_k7q2 p.1 s.1 p.2 s.2 τ (mem_Icc.mp hpq).1
    (mem_Icc.mp hsq).1 (by linarith) (mem_filter.mp hpa).2 (mem_filter.mp hsa).2
  intro he
  apply hne
  cases p
  cases s
  simp only [Prod.mk.injEq] at he
  cases he.1
  cases he.2
  rfl

/-- Tolev page 3, every major arc is contained in the selected unit interval. -/
theorem majorArcs_subset_unit_k7q2 (Q τ : ℝ) (hQ : 1 ≤ Q) (hτ : 2 * Q < τ) :
    majorArcs Q τ ⊆ Set.Icc (-1 / τ) (1 - 1 / τ) := by
  rw [majorArcs_eq_union_k7q2]
  intro x hx
  obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨hpq, hpa⟩ := mem_sigma.mp hp
  have hpQ : (p.1 : ℝ) ≤ Q :=
    (Nat.cast_le.mpr (mem_Icc.mp hpq).2).trans (Nat.floor_le (by linarith))
  exact arc_subset_unit_k7q2 p.1 p.2 τ (mem_Icc.mp hpq).1
    (mem_range.mp (mem_filter.mp hpa).1) (by linarith) hx

/-- Tolev page 3 and Halupczok page 8, integrate a continuous function over complete disjoint arcs. -/
theorem integral_majorArcs_k7q2 (Q τ : ℝ) (f : ℝ → ℂ) (hf : Continuous f)
    (hQ : 1 ≤ Q) (hτ : 2 * Q < τ) :
    (∫ α in (-1 / τ)..(1 - 1 / τ), (majorArcs Q τ).indicator f α) =
      ∑ q ∈ Icc 1 ⌊Q⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ∫ β in (-1 / ((q : ℝ) * τ))..(1 / ((q : ℝ) * τ)), f ((a : ℝ) / q + β) := by
  have hτ0 : 0 < τ := by linarith
  have hmajor := majorArcs_subset_unit_k7q2 Q τ hQ hτ
  have hset : majorArcs Q τ ∩ Set.Icc (-1 / τ) (1 - 1 / τ) = majorArcs Q τ :=
    Set.inter_eq_left.mpr hmajor
  rw [intervalIntegral.integral_of_le (by simp only [neg_div]; linarith),
    ← integral_Icc_eq_integral_Ioc, integral_indicator (measurableSet_majorArcs Q τ)]
  rw [Measure.restrict_restrict (measurableSet_majorArcs Q τ), hset, majorArcs_eq_union_k7q2]
  rw [integral_biUnion_finset (((Icc 1 ⌊Q⌋₊).sigma (fun q => (range q).filter (fun a => Nat.Coprime a q)))) (fun _ _ => measurableSet_Icc)
    (arc_family_disjoint_k7q2 Q τ hQ hτ) (fun _ _ => hf.continuousOn.integrableOn_Icc)]
  rw [sum_sigma]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro a ha
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from (mem_Icc.mp hq).1)
  have hrad : 0 ≤ 1 / ((q : ℝ) * τ) := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [intervalIntegral.integral_comp_add_left]
  congr 1 <;> ring

end K7q2Proof.ArcGeometry314

-- copied from Base314a.lean with namespace K7q2Proof.Decomp314a
/-
AI wrote this Lean code. Codex task314. Moved here by U-1626 with every statement and proof unchanged.
Binary Goldbach is open.
Source: Halupczok 2008 pages 7 to 11, the expansion into O1, O2 and O3.
The prime sum adaptation is explicit. This base holds the definitions and exact expansions only.
Progression346 and Integral314 import this base, so Decomp314a can import Decomp346a, b and c
without an import cycle. The namespace stays Decomp314a, so every declaration name is unchanged.
-/

open Finset Real MeasureTheory
namespace K7q2Proof.Decomp314a
open LeanLab.Tolev2009 LeanLab.Tolev2009.Faithful
open K7q2Proof.Decomp286aDefs









/-- Halupczok page 8, the finite algebra behind O1, O2 and O3. -/
theorem homogeneous_expansion_k7q2 (b d : Fin 3 → ℂ) :
    (∏ i, (b i + d i)) - ∏ i, b i =
      ((if 1 = 1 then d 0 * b 1 * b 2 + b 0 * d 1 * b 2 + b 0 * b 1 * d 2
  else if 1 = 2 then d 0 * d 1 * b 2 + d 0 * b 1 * d 2 + b 0 * d 1 * d 2
  else if 1 = 3 then d 0 * d 1 * d 2 else 0) + (if 2 = 1 then d 0 * b 1 * b 2 + b 0 * d 1 * b 2 + b 0 * b 1 * d 2
  else if 2 = 2 then d 0 * d 1 * b 2 + d 0 * b 1 * d 2 + b 0 * d 1 * d 2
  else if 2 = 3 then d 0 * d 1 * d 2 else 0)) + (if 3 = 1 then d 0 * b 1 * b 2 + b 0 * d 1 * b 2 + b 0 * b 1 * d 2
  else if 3 = 2 then d 0 * d 1 * b 2 + d 0 * b 1 * d 2 + b 0 * d 1 * d 2
  else if 3 = 3 then d 0 * d 1 * d 2 else 0) := by
  simp only [Fin.prod_univ_three]
  norm_num
  ring

/-- Halupczok page 7, the finite geometric_k7q2 polynomial is continuous. -/
theorem continuous_geometric_k7q2 (N : ℕ) : Continuous (((fun (β : ℝ) => ∑ m ∈ Icc 1 N, ee (β * m)))) := by
  skip
  exact continuous_finsetSum _ (fun m _ => continuous_ee.comp (continuous_id.mul continuous_const))

/-- Halupczok page 8, every fixed homogeneous_k7q2 arc integrand is continuous. -/
theorem continuous_error_integrand_k7q2 (j : ℕ) (k l : Fin 3 → ℕ) (N q a : ℕ) :
    Continuous (fun β : ℝ => (if j = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
      ee (-((N : ℝ) * ((a : ℝ) / q + β)))) := by
  have hb (i : Fin 3) : Continuous (fun β : ℝ => (localSum (k i) (l i) q a / ((k i).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) :=
    continuous_const.mul (continuous_geometric_k7q2 N)
  have hd (i : Fin 3) : Continuous (fun β : ℝ => (Sexp (k i) (l i) N ((a : ℝ) / q + β) - (localSum (k i) (l i) q a / ((k i).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) :=
    ((continuous_Sexp (k i) (l i) N).comp (continuous_const.add continuous_id)).sub (hb i)
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  have hd0 := hd 0
  have hd1 := hd 1
  have hd2 := hd 2
  have he : Continuous (fun β : ℝ => ee (-((N : ℝ) * ((a : ℝ) / q + β)))) :=
    continuous_ee.comp (by fun_prop)
  skip
  split_ifs <;> fun_prop

/-- Halupczok page 8, the exact local integral expansion before any error estimate. -/
theorem local_arc_expansion_k7q2 (τ : ℝ) (k l : Fin 3 → ℕ) (N q a : ℕ) :
    (∫ β in (-1 / ((q : ℝ) * τ))..(1 / ((q : ℝ) * τ)),
      integrand k l N ((a : ℝ) / q + β)) =
      (ee (-((a : ℝ) * N / q)) * (∏ i, localSum (k i) (l i) q a) /
        (∏ i : Fin 3, ((k i).totient : ℂ))) * (∫ β in (-1 / ((q : ℝ) * τ))..(1 / ((q : ℝ) * τ)),
    (∑ m ∈ Icc 1 N, ee (β * m)) ^ 3 * ee (-((N : ℝ) * β))) +
      ((∫ β in (-1 / ((q : ℝ) * τ))..(1 / ((q : ℝ) * τ)),
        (if 1 = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 1 = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 1 = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) * ee (-((N : ℝ) * ((a : ℝ) / q + β)))) +
       (∫ β in (-1 / ((q : ℝ) * τ))..(1 / ((q : ℝ) * τ)),
        (if 2 = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 2 = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 2 = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) * ee (-((N : ℝ) * ((a : ℝ) / q + β))))) +
      (∫ β in (-1 / ((q : ℝ) * τ))..(1 / ((q : ℝ) * τ)),
        (if 3 = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 3 = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 3 = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) * ee (-((N : ℝ) * ((a : ℝ) / q + β)))) := by
  let m : ℝ → ℂ := fun β =>
    (ee (-((a : ℝ) * N / q)) * (∏ i, localSum (k i) (l i) q a) /
      (∏ i : Fin 3, ((k i).totient : ℂ))) *
        ((∑ m ∈ Icc 1 N, ee (β * m)) ^ 3 * ee (-((N : ℝ) * β)))
  let e : ℕ → ℝ → ℂ := fun j β => (if j = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) * ee (-((N : ℝ) * ((a : ℝ) / q + β)))
  have hm : Continuous m := continuous_const.mul
    ((continuous_geometric_k7q2 N).pow 3 |>.mul (continuous_ee.comp (by fun_prop)))
  have he (j : ℕ) : Continuous (e j) := continuous_error_integrand_k7q2 j k l N q a
  have hpoly : (fun β => integrand k l N ((a : ℝ) / q + β)) =
      fun β => ((m β + e 1 β) + e 2 β) + e 3 β := by
    funext β
    have hphase : ee (-((N : ℝ) * ((a : ℝ) / q + β))) =
      ee (-((a : ℝ) * N / q)) * ee (-((N : ℝ) * β)) := by
      rw [← ee_add]
      congr 1
      ring
    simp only [integrand, m, e, Fin.prod_univ_three, hphase]
    norm_num
    ring
  rw [hpoly]
  rw [intervalIntegral.integral_add (f := fun β => m β + e 1 β + e 2 β) (g := e 3)
    (((hm.add (he 1)).add (he 2)).intervalIntegrable _ _) ((he 3).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_add (f := fun β => m β + e 1 β) (g := e 2)
    ((hm.add (he 1)).intervalIntegrable _ _) ((he 2).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_add (f := m) (g := e 1)
    (hm.intervalIntegrable _ _) ((he 1).intervalIntegrable _ _)]
  dsimp only [m]
  rw [intervalIntegral.integral_const_mul]
  simp only [e]
  ring

/-- Tolev page 3, the prescribed major arcs are eventually complete and disjoint. -/
theorem major_arc_regime_k7q2 (A : ℝ) (hA : 10 ^ 4 ≤ A) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ Qof A N ∧ 2 * Qof A N < τof A N := by
  have he := (isLittleO_log_rpow_rpow_atTop (40 * A) (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hl := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (he.and hl)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨heN, hL⟩ := hN₀ N hN
  have hL0 : 0 < Real.log N := by linarith
  have hQ : 1 ≤ Qof A N := Real.one_le_rpow hL (by linarith)
  have hQ0 : 0 < Qof A N := by linarith
  have hsq : (Qof A N) ^ 2 ≤ (1 / 4 : ℝ) * N := by
    have hr : (Qof A N) ^ 2 = Real.log N ^ (40 * A) := by
      unfold Qof
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1
      ring
    rw [hr]
    simpa only [Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hL0.le _),
      abs_of_nonneg (show (0 : ℝ) ≤ N from Nat.cast_nonneg N)] using heN
  refine ⟨hQ, ?_⟩
  have hp : τof A N * Qof A N = N := by unfold τof; exact div_mul_cancel₀ _ hQ0.ne'
  by_contra hn
  have hh := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hQ0.le
  nlinarith

/-- Halupczok page 8, split into rational arcs and expand the three factors.
No progression estimate is asserted. The threshold ensures disjoint full arcs. -/
theorem rational_arc_expansion_k7q2 :
    ∀ A : ℝ, 10 ^ 4 ≤ A → ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ k l : Fin 3 → ℕ,
        RM (Qof A N) (τof A N) k l N - ((∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊,
    ssTerm k l N q / (∏ i : Fin 3, ((k i).totient : ℂ)) * (∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
    (∑ m ∈ Icc 1 N, ee (β * m)) ^ 3 * ee (-((N : ℝ) * β)))).re) =
          (((∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
      (if 1 = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 1 = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 1 = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))).re) +
            ((∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
      (if 2 = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 2 = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 2 = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))).re)) +
              ((∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
      (if 3 = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 3 = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if 3 = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))).re) := by
  intro A hA
  obtain ⟨N₀, hN₀⟩ := major_arc_regime_k7q2 A hA
  refine ⟨N₀, fun N hN k l => ?_⟩
  obtain ⟨hQ, hτ⟩ := hN₀ N hN
  have hi := K7q2Proof.ArcGeometry314.integral_majorArcs_k7q2 (Qof A N) (τof A N)
    (integrand k l N) (continuous_integrand k l N) hQ hτ
  unfold RM
  rw [hi]
  simp_rw [local_arc_expansion_k7q2]
  simp [ssTerm, sum_div, sum_mul, sum_add_distrib]
  ring

end K7q2Proof.Decomp314a

-- copied from Progression346.lean with namespace K7q2Proof.Progression346
/-
AI wrote this Lean code. Codex task346.
Binary Goldbach is open.
Source: Halupczok 2008 pages 6 to 8, discrete partial summation.
-/

open Finset Real MeasureTheory
namespace K7q2Proof.Progression346
open LeanLab.Tolev2009 LeanLab.Tolev2009.Faithful
open K7q2Proof.Decomp286aDefs K7q2Proof.Decomp314a
open LeanLab.Tolev2009.Displays14to16







/-- Halupczok page 7, a single exponential increment has a linear norm bound. -/
theorem ee_increment_k7q2 (β : ℝ) (m : ℕ) :
    ‖ee (β * (m + 1)) - ee (β * m)‖ ≤ 2 * π * |β| := by
  have he : ee (β * (m + 1)) - ee (β * m) = ee (β * m) * (ee β - 1) := by
    rw [mul_sub, mul_one, ← ee_add]
    congr 2
    ring
  rw [he, norm_mul, norm_ee, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * β)
  have hex : ee β = Complex.exp (Complex.I * (2 * π * β : ℝ)) := by
    unfold ee
    congr 1
    push_cast
    ring
  rw [hex]
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using h

/-- Halupczok page 7, discrete Abel summation for any bounded prefix sequence. -/
theorem phase_sum_bound_k7q2 (u : ℕ → ℂ) (N : ℕ) (β D : ℝ)
    (hD : 0 ≤ D) (hu : ∀ m ≤ N, ‖∑ n ∈ range (m + 1), u n‖ ≤ D) :
    ‖∑ n ∈ range (N + 1), ee (β * n) * u n‖ ≤
      (1 + 2 * π * |β| * N) * D := by
  have hab := sum_range_by_parts (fun n : ℕ => ee (β * n)) u (N + 1)
  simp only [smul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hab
  rw [hab]
  calc
    _ ≤ ‖ee (β * N) * ∑ n ∈ range (N + 1), u n‖ +
        ‖∑ i ∈ range N, (ee (β * (i + 1)) - ee (β * i)) *
          ∑ n ∈ range (i + 1), u n‖ := norm_sub_le _ _
    _ ≤ D + ∑ _i ∈ range N, (2 * π * |β|) * D := by
      apply add_le_add
      · simpa only [norm_mul, norm_ee, one_mul] using hu N le_rfl
      · refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
        rw [norm_mul]
        exact mul_le_mul (ee_increment_k7q2 β i) (hu i (Nat.le_of_lt (mem_range.mp hi))) (norm_nonneg _) (by positivity)
    _ = (1 + 2 * π * |β| * N) * D := by simp; ring

/-- Halupczok page 6, the maximal prefix error is nonnegative. -/
theorem prefixError_nonneg_k7q2 (k l q a N : ℕ) : 0 ≤ ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % k = l % k then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum k l q a / (k.totient : ℂ)))‖)) :=
by
  skip
  exact (norm_nonneg _).trans (Finset.le_sup'
    (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % k = l % k then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum k l q a / (k.totient : ℂ)))‖)
    (show 0 ∈ range (N + 1) by simp))

/-- Halupczok page 6, every permitted prefix is bounded by the finite maximum. -/
theorem prefix_le_k7q2 (k l q a N m : ℕ) (hm : m ≤ N) :
    ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % k = l % k then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum k l q a / (k.totient : ℂ)))‖ ≤ ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % k = l % k then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum k l q a / (k.totient : ℂ)))‖)) := by
  skip
  exact Finset.le_sup' (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % k = l % k then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum k l q a / (k.totient : ℂ)))‖)
    (show m ∈ range (N + 1) from mem_range.mpr (by omega))

/-- Halupczok page 7, rewriting a positive prefix as a zero based finite sum. -/
theorem positive_sum_k7q2 (N : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ range (N + 1), if m = 0 then 0 else f m) = ∑ m ∈ Icc 1 N, f m := by
  have hs : (range (N + 1)).filter (fun m => m ≠ 0) = Icc 1 N := by
    ext m
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [← hs, sum_filter]
  apply sum_congr rfl
  intro m _
  split_ifs <;> simp_all

/-- Halupczok page 7, the exact finite polynomial to which Abel summation applies. -/
theorem residual_eq_sum_k7q2 (k l N q a : ℕ) (β : ℝ) :
    (Sexp k l N ((a : ℝ) / q + β) - (localSum k l q a / (k.totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) =
      ∑ m ∈ range (N + 1), ee (β * m) * ((if m.Prime ∧ m % k = l % k then (Real.log m : ℂ) * ee ((a : ℝ) / q * m) else 0) -
    if m = 0 then 0 else (localSum k l q a / (k.totient : ℂ))) := by
  have hm : (∑ m ∈ range (N + 1),
      ee (β * m) * (if m = 0 then 0 else (localSum k l q a / (k.totient : ℂ)))) =
      (localSum k l q a / (k.totient : ℂ)) * (∑ m ∈ Icc 1 N, ee (β * m)) := by
    simp_rw [mul_ite, mul_zero]
    rw [positive_sum_k7q2]
    simp only [mul_sum]
    apply sum_congr rfl
    intro m _
    ring
  simp only [mul_sub, sum_sub_distrib]
  rw [hm]
  skip
  congr 1
  simp only [Sexp, sum_filter]
  apply sum_congr rfl
  intro m _
  split_ifs
  · rw [← mul_assoc, mul_comm (ee _) _, mul_assoc, ← ee_add]
    congr 2
    ring
  · simp

/-- Halupczok page 7, partial summation controls the exact prime residual_k7q2. -/
theorem residual_bound_k7q2 (k l N q a : ℕ) (β : ℝ) :
    ‖(Sexp k l N ((a : ℝ) / q + β) - (localSum k l q a / (k.totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))‖ ≤
      (1 + 2 * π * |β| * N) * ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % k = l % k then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum k l q a / (k.totient : ℂ)))‖)) := by
  rw [residual_eq_sum_k7q2]
  exact phase_sum_bound_k7q2 _ N β _ (prefixError_nonneg_k7q2 k l q a N)
    (fun m hm => prefix_le_k7q2 k l q a N m hm)



/-- Halupczok page 8, the positive polynomial has nonnegative coefficients. -/
theorem positivePart_nonneg_k7q2 (j : ℕ) (b d : Fin 3 → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, 0 ≤ d i) : 0 ≤ (if j = 1 then d 0 * b 1 * b 2 + b 0 * d 1 * b 2 + b 0 * b 1 * d 2
  else if j = 2 then d 0 * d 1 * b 2 + d 0 * b 1 * d 2 + b 0 * d 1 * d 2
  else if j = 3 then d 0 * d 1 * d 2 else 0) := by
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  have hd0 := hd 0
  have hd1 := hd 1
  have hd2 := hd 2
  skip
  split_ifs <;> positivity

/-- Halupczok page 8, triangle inequality separately in each homogeneous_k7q2 degree. -/
theorem homogeneous_norm_le_k7q2 (j : ℕ) (b d : Fin 3 → ℂ) (B D : Fin 3 → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hD : ∀ i, 0 ≤ D i)
    (hb : ∀ i, ‖b i‖ ≤ B i) (hd : ∀ i, ‖d i‖ ≤ D i) :
    ‖(if j = 1 then d 0 * b 1 * b 2 + b 0 * d 1 * b 2 + b 0 * b 1 * d 2
  else if j = 2 then d 0 * d 1 * b 2 + d 0 * b 1 * d 2 + b 0 * d 1 * d 2
  else if j = 3 then d 0 * d 1 * d 2 else 0)‖ ≤ (if j = 1 then D 0 * B 1 * B 2 + B 0 * D 1 * B 2 + B 0 * B 1 * D 2
  else if j = 2 then D 0 * D 1 * B 2 + D 0 * B 1 * D 2 + B 0 * D 1 * D 2
  else if j = 3 then D 0 * D 1 * D 2 else 0) := by
  have hB0 := hB 0
  have hB1 := hB 1
  have hB2 := hB 2
  have hD0 := hD 0
  have hD1 := hD 1
  have hD2 := hD 2
  skip
  split_ifs
  · calc
      _ ≤ (‖d 0 * b 1 * b 2‖ + ‖b 0 * d 1 * b 2‖) + ‖b 0 * b 1 * d 2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by simp only [norm_mul]; gcongr <;> first | apply hb | apply hd | apply hB | apply hD | positivity
  · calc
      _ ≤ (‖d 0 * d 1 * b 2‖ + ‖d 0 * b 1 * d 2‖) + ‖b 0 * d 1 * d 2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by simp only [norm_mul]; gcongr <;> first | apply hb | apply hd | apply hB | apply hD | positivity
  · simp only [norm_mul]
    gcongr <;> first | apply hd | apply hD | positivity
  · simp

/-- Halupczok page 7, the elementary geometric_k7q2 polynomial bound. -/
theorem geometric_norm_le_k7q2 (N : ℕ) (β : ℝ) : ‖(∑ m ∈ Icc 1 N, ee (β * m))‖ ≤ N := by
  calc
    _ ≤ ∑ m ∈ Icc 1 N, ‖ee (β * m)‖ := norm_sum_le _ _
    _ = N := by simp [norm_ee, Nat.card_Icc]

/-- Halupczok page 8, uniform main term bound on an individual arc. -/
theorem approx_norm_le_k7q2 (k l N q a : ℕ) (β : ℝ) :
    ‖(localSum k l q a / (k.totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))‖ ≤ (N : ℝ) * ‖(localSum k l q a / (k.totient : ℂ))‖ := by
  simpa only [norm_mul, mul_comm] using
    mul_le_mul_of_nonneg_left (geometric_norm_le_k7q2 N β) (norm_nonneg ((localSum k l q a / (k.totient : ℂ))))

/-- Halupczok pages 7 to 8, the bound after fixing the arc radius. -/
theorem residual_radius_bound_k7q2 (k l N q a : ℕ) (β r : ℝ) (hβ : |β| ≤ r) :
    ‖(Sexp k l N ((a : ℝ) / q + β) - (localSum k l q a / (k.totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))‖ ≤
      (1 + 2 * π * r * N) * ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % k = l % k then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum k l q a / (k.totient : ℂ)))‖)) := by
  refine (residual_bound_k7q2 k l N q a β).trans ?_
  gcongr
  exact prefixError_nonneg_k7q2 _ _ _ _ _





/-- Halupczok page 8, every static arc envelope is nonnegative. -/
theorem arcEnvelope_nonneg_k7q2 (j : ℕ) (τ : ℝ) (k l : Fin 3 → ℕ) (N q a : ℕ) :
    0 ≤ ((2 * |1 / ((q : ℝ) * τ)|) * (if j = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0)) := by
  skip
  apply mul_nonneg (by positivity)
  apply K7q2Proof.Helpers.positivePart_nonneg_scalar_k7q2 j
  all_goals first | positivity | exact mul_nonneg (by positivity) (prefixError_nonneg_k7q2 _ _ _ _ _)

/-- Halupczok page 8, the full static error envelope is nonnegative. -/
theorem errorEnvelope_nonneg_k7q2 (j : ℕ) (Q τ : ℝ) (k l : Fin 3 → ℕ) (N : ℕ) :
    0 ≤ (∑ q ∈ Icc 1 ⌊Q⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ((2 * |1 / ((q : ℝ) * τ)|) * (if j = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0))) := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => arcEnvelope_nonneg_k7q2 _ _ _ _ _ _ _

/-- Halupczok page 8, the absolute value of a point in a symmetric arc. -/
theorem abs_le_radius_k7q2 (s β : ℝ) (hβ : β ∈ Set.uIoc (-s) s) : |β| ≤ |s| := by
  have hh := Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hβ)
  rcases hh with hh | hh
  · exact abs_le.mpr ⟨(neg_le_neg (le_abs_self s)).trans hh.1, hh.2.trans (le_abs_self s)⟩
  · exact abs_le.mpr ⟨(neg_abs_le s).trans hh.1, hh.2.trans (neg_le_abs s)⟩

/-- Halupczok page 8, removing one continuous arc integral by the static bound. -/
theorem local_error_bound_k7q2 (j : ℕ) (τ : ℝ) (k l : Fin 3 → ℕ) (N q a : ℕ) :
    ‖∫ β in (-1 / ((q : ℝ) * τ))..(1 / ((q : ℝ) * τ)),
      (if j = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))‖ ≤ ((2 * |1 / ((q : ℝ) * τ)|) * (if j = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0)) := by
  let C : ℝ := (if j = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
        ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
        ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
        ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
        ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
        ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
        ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
        ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
        ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
        ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
        ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
        ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
        ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0)
  let F : ℝ → ℂ := fun β => (if j = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
        ee (-((N : ℝ) * ((a : ℝ) / q + β)))
  have hb : ‖∫ β in (-1 / ((q : ℝ) * τ))..(1 / ((q : ℝ) * τ)), F β‖ ≤ C * |1 / ((q : ℝ) * τ) - -1 / ((q : ℝ) * τ)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro β hβ
    dsimp only [F, C]
    rw [norm_mul, norm_ee, mul_one]
    apply K7q2Proof.Helpers.homogeneous_norm_le_scalar_k7q2 j
    all_goals first
      | positivity
      | exact mul_nonneg (by positivity) (prefixError_nonneg_k7q2 _ _ _ _ _)
      | exact approx_norm_le_k7q2 _ _ _ _ _ _
      | (apply residual_radius_bound_k7q2; apply abs_le_radius_k7q2; simpa only [neg_div] using hβ)
  have hlen : |1 / ((q : ℝ) * τ) - -1 / ((q : ℝ) * τ)| = 2 * |1 / ((q : ℝ) * τ)| := by
    rw [show 1 / ((q : ℝ) * τ) - -1 / ((q : ℝ) * τ) = 2 * (1 / ((q : ℝ) * τ)) by ring, abs_mul]
    norm_num
  rw [hlen] at hb
  rw [mul_comm C (2 * |1 / ((q : ℝ) * τ)|)] at hb
  change ‖∫ β in (-1 / ((q : ℝ) * τ))..(1 / ((q : ℝ) * τ)), F β‖ ≤
    (2 * |1 / ((q : ℝ) * τ)|) * C
  exact hb

/-- Halupczok page 8, triangle inequality over rational arcs. -/
theorem errorTerm_bound_k7q2 (j : ℕ) (Q τ : ℝ) (k l : Fin 3 → ℕ) (N : ℕ) :
    |((∑ q ∈ Icc 1 ⌊Q⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-1 / ((q : ℝ) * τ))..(1 / ((q : ℝ) * τ)),
      (if j = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))).re)| ≤ (∑ q ∈ Icc 1 ⌊Q⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ((2 * |1 / ((q : ℝ) * τ)|) * (if j = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * τ)| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0))) := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q hq
  exact (norm_sum_le _ _).trans (sum_le_sum fun a ha => local_error_bound_k7q2 j τ k l N q a)

/-- Halupczok page 8, bounded weights and maxima transfer to the positive static average. -/
theorem error_mean_bound_k7q2 (j : ℕ) (A : ℝ) (lam : ℕ → ℝ) (l₃ N : ℕ)
    (hlam : ∀ k, |lam k| ≤ 1) :
    EF (fun k l => ((∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
      (if j = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))).re)) lam l₃ (10 ^ 4 * A) N ≤
      EF (fun k l => (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ((2 * |1 / ((q : ℝ) * (τof A N))|) * (if j = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0))))
        (fun _ => 1) l₃ (10 ^ 4 * A) N := by
  simpa only [one_mul] using K7q2Proof.EFdom.EF_dominate_k7q2
    (fun k l => ((∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-1 / ((q : ℝ) * (τof A N)))..(1 / ((q : ℝ) * (τof A N))),
      (if j = 1 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 2 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) + ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) + ((localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m)))))
  else if j = 3 then ((Sexp (k 0) (l 0) N ((a : ℝ) / q + β) - (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 1) (l 1) N ((a : ℝ) / q + β) - (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) * ((Sexp (k 2) (l 2) N ((a : ℝ) / q + β) - (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ) * (∑ m ∈ Icc 1 N, ee (β * m))))) else 0) *
          ee (-((N : ℝ) * ((a : ℝ) / q + β)))).re))
    (fun k l => (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ((2 * |1 / ((q : ℝ) * (τof A N))|) * (if j = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0))))
    lam l₃ (10 ^ 4 * A) 1 N hlam (by norm_num)
    (fun k l => errorEnvelope_nonneg_k7q2 _ _ _ _ _ _)
    (by intro k l hk hl; simpa only [one_mul] using errorTerm_bound_k7q2 j (Qof A N) (τof A N) k l N)

end K7q2Proof.Progression346

-- copied from QuantitativeBV346.lean with namespace K7q2Proof.QuantitativeBV346
/-
AI wrote this Lean code. Codex task346.
Binary Goldbach is open.
Source: Halupczok 2008 page 6, the fixed level discrepancy mean used on pages 9 to 11.
Proofs specialize the existing PNTPort BV, BVMax and PsiChi proof components.
All work stays in Tolev2009. The upstream declarations stay sealed.
-/

open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
namespace K7q2Proof.QuantitativeBV346
open LeanLab.PNTPort LeanLab.PNTPort.BV LeanLab.PNTPort.BVMax
open LeanLab.HeathBrown1985 (psi)

/-- Halupczok page 6, explicit large conductor exponents from the proved BV components. -/
theorem large_conductor_fixed_k7q2 (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ (primSigma ⌊Real.sqrt x / Real.log x ^ (A + 5)⌋₊).filter
          (fun p => Real.log x ^ (A + 5) < p.1),
        ‖psiChi x p.2‖ / p.1.totient ≤ K * x / Real.log x ^ A := by
  obtain ⟨K₂, hK₂, hII⟩ := typeII_bound
  obtain ⟨K₃, hK₃, hlog⟩ := log_rpow_le_rpow (A + 5) (1 / 20) (by norm_num)
  refine ⟨(1458 * K₃ + 1458 * K₂ + 1944 * K₂ * K₃) +
    12 / Real.log 2 ^ (A + 5), ?_⟩
  intro x hx
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL0 A
  have hs0 : 0 ≤ 12 / Real.log 2 ^ (A + 5) := by
    have := Real.rpow_pos_of_pos hl2 (A + 5); positivity
  have hm0 : 0 ≤ 1458 * K₃ + 1458 * K₂ + 1944 * K₂ * K₃ := by positivity
  have hx0 : 0 ≤ x := by linarith
  rcases lt_or_ge (Real.log x) 1 with hL | hL
  · refine (small_case hA (by linarith) hx hL).trans ?_
    rw [div_le_div_iff_of_pos_right hLA]
    nlinarith
  · refine (main_case hA hK₂ hK₃ hII hlog hx hL).trans ?_
    rw [div_le_div_iff_of_pos_right hLA]
    nlinarith

set_option maxHeartbeats 1000000 in
/-- Halupczok page 6, the fixed level psi mean.
CONDITIONAL ON the explicitly supplied Siegel Walfisz statement. -/
theorem bv_fixed_of_k7q2 (hSW : LeanLab.HeathBrown1985.SiegelWalfisz) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ,
      (∀ q, Nat.Coprime (a q) q) →
        ∑ q ∈ Icc 1 ⌊Real.sqrt x / Real.log x ^ (A + 6)⌋₊,
          |psi x q (a q) - x / q.totient| ≤ K * x / Real.log x ^ A := by
  let C₁ := A + 6
  let B := A + 6
  have hB : 0 < B := by dsimp [B]; linarith
  obtain ⟨K₁, hLC₁⟩ := large_conductor_fixed_k7q2 (A + 1) (by linarith)
  have hLC' : ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ (primSigma ⌊Real.sqrt x / Real.log x ^ B⌋₊).filter
          (fun p => Real.log x ^ C₁ < p.1),
        ‖psiChi x p.2‖ / p.1.totient ≤ K₁ * x / Real.log x ^ (A + 1) := by
    simpa only [C₁, B, add_assoc, show (1 : ℝ) + 5 = 6 by norm_num] using hLC₁
  set C := max C₁ 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  obtain ⟨c₂, hc₂, K₂, hSW'⟩ := hSW C (by linarith)
  obtain ⟨c₀, hc₀, K₀, hP⟩ := LeanLab.PNTPort.psi_explicit_strong
  obtain ⟨Kp, hKp, hKpb⟩ := log_rpow_le_sqrt (A + 2)
  obtain ⟨Ke0, hKe0, hKe0b⟩ := exp_neg_sqrt_log_le c₀ hc₀ (A + 1)
  obtain ⟨Ke2, hKe2, hKe2b⟩ := exp_neg_sqrt_log_le c₂ hc₂ (A + 1 + 2 * C)
  obtain ⟨C4, hC4, hC4b⟩ := sum_inv_totient_le
  set K₀' := max K₀ 0 with hK₀'
  set K₁' := max K₁ 0 with hK₁'
  set K₂' := max K₂ 0 with hK₂'
  have hK₀0 : 0 ≤ K₀' := le_max_right _ _
  have hK₁0 : 0 ≤ K₁' := le_max_right _ _
  have hK₂0 : 0 ≤ K₂' := le_max_right _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Ks := 8 * 2 ^ A / Real.log 2 ^ B with hKsdef
  set Kb := Kp / Real.log 2 + 2 * C4 * K₀' * Ke0 + 2 * C4 * (K₁' + K₂' * Ke2) with hKbdef
  have hKs : 0 ≤ Ks := by positivity
  have hKb : 0 ≤ Kb := by positivity
  refine ⟨Ks + Kb, fun x hx a ha => ?_⟩
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  set M := x / L ^ A with hMdef
  have hM : 0 ≤ M := by positivity
  rw [mul_div_assoc]
  set Q := ⌊Real.sqrt x / L ^ B⌋₊ with hQdef
  rcases lt_or_ge x 3 with hx3 | hx3
  ·
    have hterm : ∀ q ∈ Icc 1 Q, |LeanLab.HeathBrown1985.psi x q (a q) - x / q.totient| ≤ 4 * x := by
      intro q hq
      rw [mem_Icc] at hq
      have hp0 : 0 ≤ LeanLab.HeathBrown1985.psi x q (a q) :=
        sum_nonneg fun _ _ => vonMangoldt_nonneg
      have hp1 : LeanLab.HeathBrown1985.psi x q (a q) ≤ 3 * x := by
        unfold LeanLab.HeathBrown1985.psi
        calc _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun _ _ _ => vonMangoldt_nonneg)
          _ ≤ ∑ _n ∈ Icc 1 ⌊x⌋₊, x := by
              apply sum_le_sum
              intro n hn
              rw [mem_Icc] at hn
              have hnx : (n : ℝ) ≤ x := (Nat.cast_le.2 hn.2).trans (Nat.floor_le hx0.le)
              have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
              calc vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
                _ ≤ Real.log x := Real.log_le_log (by linarith) hnx
                _ ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
          _ = ⌊x⌋₊ * x := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
          _ ≤ x * x := by gcongr; exact Nat.floor_le hx0.le
          _ ≤ 3 * x := by nlinarith
      have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
      have hd0 : 0 ≤ x / q.totient := by positivity
      have hd1 : x / q.totient ≤ x := div_le_self hx0.le hφ
      rw [abs_sub_le_iff]
      constructor <;> linarith
    have hsum : ∑ q ∈ Icc 1 Q, |LeanLab.HeathBrown1985.psi x q (a q) - x / q.totient| ≤
        Q * (4 * x) := by
      refine (sum_le_sum hterm).trans (le_of_eq ?_)
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    have hsx : Real.sqrt x ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have hLB : Real.log 2 ^ B ≤ L ^ B :=
      Real.rpow_le_rpow hl2.le (Real.log_le_log (by norm_num) hx) hB.le
    have hl2B : 0 < Real.log 2 ^ B := Real.rpow_pos_of_pos hl2 B
    have hQ : (Q : ℝ) ≤ 2 / Real.log 2 ^ B := by
      refine (Nat.floor_le (by positivity)).trans ?_
      exact div_le_div₀ (by norm_num) hsx hl2B hLB
    have hL2 : L ≤ 2 := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have hLA2 : L ^ A ≤ 2 ^ A := Real.rpow_le_rpow hL0.le hL2 hA.le
    have hxM : x ≤ 2 ^ A * M := by
      rw [hMdef, mul_div_assoc', le_div_iff₀ hLA]
      rw [mul_comm (2 ^ A) x]; exact mul_le_mul_of_nonneg_left hLA2 hx0.le
    calc _ ≤ Q * (4 * x) := hsum
      _ ≤ 2 / Real.log 2 ^ B * (4 * x) := by gcongr
      _ ≤ 2 / Real.log 2 ^ B * (4 * (2 ^ A * M)) := by gcongr
      _ = Ks * M := by rw [hKsdef]; ring
      _ ≤ (Ks + Kb) * M := by nlinarith
  ·
    have hL1 : 1 ≤ L := by
      have h3 : (1 : ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have := Real.exp_one_lt_d9
        linarith
      exact h3.le.trans (Real.log_le_log (by norm_num) hx3)
    have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
    have hsqx : Real.sqrt x ≤ x := by
      rw [Real.sqrt_le_left hx0.le]
      nlinarith
    have hQs : (Q : ℝ) ≤ Real.sqrt x :=
      (Nat.floor_le (by positivity)).trans (div_le_self (Real.sqrt_nonneg _) hLB)
    have hQx : (Q : ℝ) ≤ x := hQs.trans hsqx
    have hlogQ : 1 + Real.log Q ≤ 2 * L := by
      rcases Nat.eq_zero_or_pos Q with h0 | h0
      · rw [h0]; simp; linarith
      · have := Real.log_le_log (by exact_mod_cast h0) hQx
        linarith
    have hH : ∑ m ∈ Icc 1 Q, (1 : ℝ) / m.totient ≤ 2 * C4 * L := by
      refine (hC4b Q).trans ?_
      nlinarith
    set S : ℕ → ℝ := fun q => if hq : q = 0 then 0 else
      haveI : NeZero q := ⟨hq⟩
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖psiChi x χ.primitiveCharacter‖ with hSdef
    have hstep : ∀ q ∈ Icc 1 Q, |LeanLab.HeathBrown1985.psi x q (a q) - x / q.totient| ≤
        psiBad x q + |Chebyshev.psi x - x| * (1 / q.totient) + 1 / q.totient * S q := by
      intro q hq
      rw [mem_Icc] at hq
      have hq0 : q ≠ 0 := by omega
      have : NeZero q := ⟨hq0⟩
      have := term_le (q := q) x (ha q)
      simp only [hSdef, hq0, dite_false]
      rw [mul_one_div, one_div_mul_eq_div]
      exact this
    have hT1 : ∑ q ∈ Icc 1 Q, psiBad x q ≤ Kp / Real.log 2 * M := by
      have h1 : ∀ q ∈ Icc 1 Q, psiBad x q ≤ L / Real.log 2 * L := by
        intro q hq
        rw [mem_Icc] at hq
        refine (psiBad_le (by linarith) hq.1).trans ?_
        have hqx : (q : ℝ) ≤ x := (Nat.cast_le.2 hq.2).trans hQx
        have : Real.log q ≤ L := Real.log_le_log (by exact_mod_cast hq.1) hqx
        gcongr
      refine (sum_le_sum h1).trans ?_
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      have hK := hKpb x hx
      rw [Real.rpow_add hL0, Real.rpow_two] at hK
      have hsq := Real.mul_self_sqrt hx0.le
      have e : (Q : ℝ) * (L / Real.log 2 * L) ≤ Real.sqrt x * L ^ 2 / Real.log 2 := by
        rw [div_mul_eq_mul_div, mul_div_assoc', ← sq]
        apply div_le_div_of_nonneg_right _ hl2.le
        exact mul_le_mul_of_nonneg_right hQs (sq_nonneg L)
      refine e.trans ?_
      rw [hMdef, div_mul_div_comm, mul_comm (Real.log 2) (L ^ A)]
      rw [div_le_div_iff₀ hl2 (by positivity)]
      have : Real.sqrt x * (L ^ A * L ^ 2) ≤ Real.sqrt x * (Kp * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hK (Real.sqrt_nonneg _)
      have h3 : Real.sqrt x * (Kp * Real.sqrt x) = Kp * x := by rw [mul_left_comm, hsq]
      have h4 : Real.sqrt x * (L ^ A * L ^ 2) ≤ Kp * x := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h4 hl2.le]
    have hLA1 : L ^ (A + 1) = L ^ A * L := by rw [Real.rpow_add hL0, Real.rpow_one]
    have hT2 : ∑ q ∈ Icc 1 Q, |Chebyshev.psi x - x| * (1 / q.totient) ≤
        2 * C4 * K₀' * Ke0 * M := by
      rw [← mul_sum]
      have he0 := hKe0b x hx
      rw [← hLdef, hLA1] at he0
      have hPx : |Chebyshev.psi x - x| ≤ K₀' * x * (Ke0 / (L ^ A * L)) := by
        refine (hP x hx).trans ?_
        rw [← hLdef]
        have hex : 0 ≤ Real.exp (-c₀ * Real.sqrt L) := (Real.exp_pos _).le
        calc K₀ * x * Real.exp (-c₀ * Real.sqrt L) ≤ K₀' * x * Real.exp (-c₀ * Real.sqrt L) := by
              gcongr; exact le_max_left _ _
          _ ≤ K₀' * x * (Ke0 / (L ^ A * L)) := by gcongr
      calc |Chebyshev.psi x - x| * ∑ q ∈ Icc 1 Q, (1 : ℝ) / q.totient
          ≤ K₀' * x * (Ke0 / (L ^ A * L)) * (2 * C4 * L) :=
            mul_le_mul hPx hH (sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 2 * C4 * K₀' * Ke0 * M := by rw [hMdef]; field_simp
    set F : (Σ d : ℕ, DirichletCharacter ℂ d) → ℝ := fun p => ‖psiChi x p.2‖ with hFdef
    have hF : ∀ p, 0 ≤ F p := fun p => norm_nonneg _
    set P := primSigma Q with hPdef
    have hstepa : ∀ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) * S q ≤
        1 / (q.totient : ℝ) * ∑ p ∈ P.filter (fun p => 2 ≤ p.1 ∧ p.1 ∣ q), F p := by
      intro q hq
      rw [mem_Icc] at hq
      have hq0 : q ≠ 0 := by omega
      have : NeZero q := ⟨hq0⟩
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [hSdef, hq0, dite_false]
      exact sum_erase_le_primSigma hq.2 F hF
    have hstepc : ∀ p ∈ P.filter (fun p => 2 ≤ p.1),
        F p * ∑ q ∈ (Icc 1 Q).filter (fun q => p.1 ∣ q), (1 : ℝ) / q.totient ≤
          2 * C4 * L * (F p / p.1.totient) := by
      intro p hp
      rw [mem_filter] at hp
      have h := sum_dvd_inv_totient_le (d := p.1) (by omega) Q
      calc F p * ∑ q ∈ (Icc 1 Q).filter (fun q => p.1 ∣ q), (1 : ℝ) / q.totient
          ≤ F p * ((1 / p.1.totient) * (2 * C4 * L)) := by
            apply mul_le_mul_of_nonneg_left _ (hF p)
            exact h.trans (mul_le_mul_of_nonneg_left hH (by positivity))
        _ = 2 * C4 * L * (F p / p.1.totient) := by ring
    have hlarge : ∑ p ∈ (P.filter (fun p => 2 ≤ p.1)).filter
        (fun p => ¬ (p.1 : ℝ) ≤ L ^ C), F p / p.1.totient ≤ K₁' * M / L := by
      have hsub : (P.filter (fun p => 2 ≤ p.1)).filter (fun p => ¬ (p.1 : ℝ) ≤ L ^ C) ⊆
          P.filter (fun p => L ^ C₁ < p.1) := by
        intro p hp
        simp only [mem_filter, not_le] at hp ⊢
        refine ⟨hp.1.1, lt_of_le_of_lt ?_ hp.2⟩
        exact Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
      refine (sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => div_nonneg (hF p) (Nat.cast_nonneg _))).trans ?_
      refine (hLC' x hx).trans ?_
      rw [← hLdef, hLA1, hMdef]
      have : K₁ * x ≤ K₁' * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le
      calc K₁ * x / (L ^ A * L) ≤ K₁' * x / (L ^ A * L) :=
            div_le_div_of_nonneg_right this (by positivity)
        _ = K₁' * (x / L ^ A) / L := by field_simp
    have hLC0 : 0 < L ^ C := Real.rpow_pos_of_pos hL0 C
    set E2 := K₂' * x * Real.exp (-c₂ * Real.sqrt L) with hE2
    have hsmall1 : ∀ p ∈ (P.filter (fun p => 2 ≤ p.1)).filter (fun p => (p.1 : ℝ) ≤ L ^ C),
        F p / p.1.totient ≤ E2 := by
      rintro ⟨d, χ⟩ hp
      simp only [hPdef, primSigma, mem_filter, mem_sigma, mem_Icc, mem_univ, true_and] at hp
      obtain ⟨⟨⟨⟨hd1, _⟩, hprim⟩, hd2⟩, hdL⟩ := hp
      have : NeZero d := ⟨by omega⟩
      have hχ : χ ≠ 1 := ne_one_of_isPrimitive hd2 hprim
      have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
      have hb := norm_psiChi_le x χ hχ (E := E2) (fun b hb => by
        refine (hSW' x hx d b hd1 hb hdL).trans ?_
        rw [hE2, ← hLdef]
        have hex : 0 ≤ Real.exp (-c₂ * Real.sqrt L) := (Real.exp_pos _).le
        gcongr
        exact le_max_left _ _)
      show ‖psiChi x χ‖ / d.totient ≤ E2
      rw [div_le_iff₀ hφ, mul_comm]
      exact hb
    have hcard : ((((P.filter (fun p => 2 ≤ p.1)).filter
        (fun p => (p.1 : ℝ) ≤ L ^ C)).card : ℕ) : ℝ) ≤ (L ^ C) ^ 2 := by
      refine le_trans ?_ (card_primSigma_le Q hLC0.le)
      exact_mod_cast card_le_card (fun p hp => by
        simp only [mem_filter] at hp ⊢
        exact ⟨hp.1.1, hp.2⟩)
    have hE20 : 0 ≤ E2 := by rw [hE2]; have := (Real.exp_pos (-c₂ * Real.sqrt L)).le; positivity
    have hsmall : ∑ p ∈ (P.filter (fun p => 2 ≤ p.1)).filter
        (fun p => (p.1 : ℝ) ≤ L ^ C), F p / p.1.totient ≤ K₂' * Ke2 * M / L := by
      refine (sum_le_card_nsmul _ _ _ hsmall1).trans ?_
      rw [nsmul_eq_mul]
      have he2 := hKe2b x hx
      rw [← hLdef] at he2
      have hpow : L ^ (A + 1 + 2 * C) = L ^ A * L * (L ^ C) ^ 2 := by
        rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one, mul_comm 2 C,
          Real.rpow_mul hL0.le, Real.rpow_two]
      rw [hpow] at he2
      calc _ ≤ (L ^ C) ^ 2 * E2 := mul_le_mul_of_nonneg_right hcard hE20
        _ ≤ (L ^ C) ^ 2 * (K₂' * x * (Ke2 / (L ^ A * L * (L ^ C) ^ 2))) := by
            rw [hE2]; gcongr
        _ = K₂' * Ke2 * M / L := by rw [hMdef]; field_simp
    have hT3 : ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) * S q ≤
        2 * C4 * (K₁' + K₂' * Ke2) * M := by
      refine (sum_le_sum hstepa).trans ?_
      rw [sum_swap_filter (Icc 1 Q) P (fun p => 2 ≤ p.1) (fun p q => p.1 ∣ q)
        (fun q => 1 / (q.totient : ℝ)) F]
      refine (sum_le_sum hstepc).trans ?_
      rw [← mul_sum, ← sum_filter_add_sum_filter_not _ (fun p => (p.1 : ℝ) ≤ L ^ C)]
      calc 2 * C4 * L * (_ + _) ≤ 2 * C4 * L * (K₂' * Ke2 * M / L + K₁' * M / L) :=
            mul_le_mul_of_nonneg_left (add_le_add hsmall hlarge) (by positivity)
        _ = 2 * C4 * (K₁' + K₂' * Ke2) * M := by field_simp; ring
    calc ∑ q ∈ Icc 1 Q, |LeanLab.HeathBrown1985.psi x q (a q) - x / q.totient|
        ≤ ∑ q ∈ Icc 1 Q, (psiBad x q + |Chebyshev.psi x - x| * (1 / q.totient) +
            1 / q.totient * S q) := sum_le_sum hstep
      _ = ∑ q ∈ Icc 1 Q, psiBad x q + ∑ q ∈ Icc 1 Q, |Chebyshev.psi x - x| * (1 / q.totient) +
            ∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ) * S q := by
          rw [sum_add_distrib, sum_add_distrib]
      _ ≤ Kp / Real.log 2 * M + 2 * C4 * K₀' * Ke0 * M + 2 * C4 * (K₁' + K₂' * Ke2) * M := by
          linarith
      _ = Kb * M := by rw [hKbdef]; ring
      _ ≤ (Ks + Kb) * M := by nlinarith

set_option maxHeartbeats 1000000 in
/-- Halupczok page 6, explicit grid level before absorbing the bounded x range.
CONDITIONAL ON the explicitly supplied Siegel Walfisz statement. -/
theorem bvMax_fixed_eventually_of_k7q2 (hSW : LeanLab.HeathBrown1985.SiegelWalfisz)
    (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → 2 ≤ Real.log x →
      Real.log x ^ (A + 4) ≤ Real.sqrt x → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∀ y : ℕ → ℝ, (∀ q, 0 ≤ y q ∧ y q ≤ x) →
        ∑ q ∈ Icc 1 ⌊Real.sqrt x / Real.log x ^ (3 * A + 14)⌋₊,
          |psi (y q) q (a q) - y q / q.totient| ≤ K * x / Real.log x ^ A := by
  rw [show 3 * A + 14 = (2 * A + 4 + 6) + A + 4 by ring]
  let B1 := 2 * A + 4 + 6
  have hB1 : 0 < B1 := by dsimp [B1]; linarith
  obtain ⟨K1, hK1⟩ := bv_fixed_of_k7q2 hSW (2 * A + 4) (by linarith)
  obtain ⟨C, hC, hCsum⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  have hK1nn : 0 ≤ K1 := by
    have h := hK1 2 le_rfl (fun _ => 1) (fun q => Nat.coprime_one_left q)
    have hs : 0 ≤ ∑ q ∈ Icc 1 ⌊Real.sqrt 2 / Real.log 2 ^ B1⌋₊,
        |psi 2 q 1 - 2 / q.totient| := sum_nonneg (fun _ _ => abs_nonneg _)
    have hl : 0 < Real.log 2 ^ (2 * A + 4) := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
    by_contra hneg
    push Not at hneg
    have : K1 * 2 / Real.log 2 ^ (2 * A + 4) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hl
    linarith
  refine ⟨K1 * 2 ^ (2 * A + 4) + 4 * C + 2, ?_⟩
  intro x hx hL hLx a ha y hy
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hLA0 : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hLA3 : 1 ≤ L ^ (A + 3) := Real.one_le_rpow hL1 (by linarith)
  have hLA4 : L ^ (A + 4) = L ^ (A + 3) * L := by
    rw [show A + 4 = (A + 3) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
  set M : ℕ := ⌈L ^ (A + 3)⌉₊ with hMdef
  have hM1 : L ^ (A + 3) ≤ M := Nat.le_ceil _
  have hMpos : (0 : ℝ) < M := by linarith
  have hM1' : (1 : ℝ) ≤ M := by linarith
  have hM2 : (M : ℝ) ≤ L ^ (A + 4) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L ^ (A + 3) by linarith)
    rw [hLA4]; nlinarith
  set g : ℕ → ℝ := fun j => j * x / M with hg
  set J : ℕ → ℕ := fun q => ⌊y q * M / x⌋₊ with hJ
  have hJle : ∀ q, g (J q) ≤ y q := by
    intro q
    have h := Nat.floor_le (show 0 ≤ y q * M / x by
      have := (hy q).1; positivity)
    simp only [hg, hJ]
    rw [div_le_iff₀ hMpos]
    rw [le_div_iff₀ hx0] at h
    linarith
  have hJgap : ∀ q, y q - g (J q) ≤ x / M := by
    intro q
    have h := Nat.lt_floor_add_one (y q * M / x)
    simp only [hg, hJ]
    rw [div_lt_iff₀ hx0] at h
    have : y q * M ≤ (⌊y q * M / x⌋₊ : ℝ) * x + x := by linarith
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hMpos]
    linarith
  have hJM : ∀ q, J q ≤ M := by
    intro q
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ hx0]
    have := (hy q).2
    nlinarith
  set Q : ℕ := ⌊Real.sqrt x / L ^ (B1 + A + 4)⌋₊ with hQdef
  have hLB : 1 ≤ L ^ (B1 + A + 4) := Real.one_le_rpow hL1 (by linarith)
  have hQx : (Q : ℝ) ≤ Real.sqrt x := by
    have h := Nat.floor_le (show 0 ≤ Real.sqrt x / L ^ (B1 + A + 4) by positivity)
    exact h.trans (div_le_self hsx0.le hLB)
  have hsxL : L ^ (A + 1) ≤ Real.sqrt x :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)).trans hLx
  have hstep : ∀ q ∈ Icc 1 Q, |psi (y q) q (a q) - y q / q.totient| ≤
      (∑ j ∈ Icc 1 M, |err (g j) q (a q)|) + (x / M * (L + 1)) * (1 / q.totient) + 2 * L := by
    intro q hq
    rw [mem_Icc] at hq
    have hq0 : 0 < q := by omega
    have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hg0 : 0 ≤ g (J q) := by simp only [hg]; positivity
    have hd := err_sub_le q (a q) hq0 hg0 (hJle q) (hy q).2 (by linarith)
    have hgap := hJgap q
    have hgap0 : 0 ≤ y q - g (J q) := by linarith [hJle q]
    have hxM : 0 ≤ x / M := by positivity
    have h1 : (y q - g (J q)) / q ≤ x / M * (1 / q.totient) := by
      rw [mul_one_div]
      calc (y q - g (J q)) / q ≤ (y q - g (J q)) / q.totient :=
            div_le_div_of_nonneg_left hgap0 (by linarith) hφq
        _ ≤ x / M / q.totient := div_le_div_of_nonneg_right hgap (by linarith)
    have h2 : (y q - g (J q)) / q.totient ≤ x / M * (1 / q.totient) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hgap (by linarith)
    have hgrid : |err (g (J q)) q (a q)| ≤ ∑ j ∈ Icc 1 M, |err (g j) q (a q)| := by
      rcases Nat.eq_zero_or_pos (J q) with h0 | hpos
      · have : g (J q) = 0 := by simp only [hg, h0]; simp
        rw [this, err_zero, abs_zero]
        exact sum_nonneg (fun _ _ => abs_nonneg _)
      · exact single_le_sum (f := fun j => |err (g j) q (a q)|)
          (fun _ _ => abs_nonneg _) (mem_Icc.mpr ⟨hpos, hJM q⟩)
    have htri : |err (y q) q (a q)| ≤ |err (g (J q)) q (a q)| +
        |err (y q) q (a q) - err (g (J q)) q (a q)| := by
      have := abs_add_le (err (g (J q)) q (a q)) (err (y q) q (a q) - err (g (J q)) q (a q))
      simpa using this
    have hX : 0 ≤ x / M * (1 / q.totient) := by positivity
    show |err (y q) q (a q)| ≤ _
    nlinarith
  have hgrid_bound : ∀ j ∈ Icc 1 M, ∑ q ∈ Icc 1 Q, |err (g j) q (a q)| ≤
      K1 * 2 ^ (2 * A + 4) * x / L ^ (2 * A + 4) := by
    intro j hj
    rw [mem_Icc] at hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
    have hjM : (j : ℝ) ≤ M := by exact_mod_cast hj.2
    have hgx : g j ≤ x := by
      simp only [hg]; rw [div_le_iff₀ hMpos]; nlinarith
    have hgxM : x / M ≤ g j := by
      simp only [hg]; rw [mul_div_assoc]; nlinarith [show 0 ≤ x / M by positivity]
    have hxMs : Real.sqrt x ≤ x / M := by
      rw [le_div_iff₀ hMpos]
      calc Real.sqrt x * M ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_left (hM2.trans hLx) hsx0.le
        _ = x := Real.mul_self_sqrt hx0.le
    have hgs : Real.sqrt x ≤ g j := hxMs.trans hgxM
    have hs2 : 2 ≤ Real.sqrt x := by
      have : L ≤ L ^ (A + 4) := by
        conv_lhs => rw [← Real.rpow_one L]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      linarith
    have hg2 : 2 ≤ g j := by linarith
    have hg0 : 0 < g j := by linarith
    have hlogg : L / 2 ≤ Real.log (g j) := by
      have := Real.log_le_log hsx0 hgs
      rwa [Real.log_sqrt hx0.le] at this
    have hloggx : Real.log (g j) ≤ L := Real.log_le_log hg0 hgx
    have hsub : Icc 1 Q ⊆ Icc 1 ⌊Real.sqrt (g j) / Real.log (g j) ^ B1⌋₊ := by
      apply Icc_subset_Icc_right
      apply Nat.floor_le_floor
      have hlg0 : 0 < Real.log (g j) := by linarith
      have hp1 : Real.log (g j) ^ B1 ≤ L ^ B1 := Real.rpow_le_rpow hlg0.le hloggx hB1.le
      have hp0 : 0 < Real.log (g j) ^ B1 := Real.rpow_pos_of_pos hlg0 B1
      have hsM : Real.sqrt (M : ℝ) ≤ M := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hsg : Real.sqrt x / L ^ (A + 4) ≤ Real.sqrt (g j) := by
        have h1 : Real.sqrt (x / M) ≤ Real.sqrt (g j) := Real.sqrt_le_sqrt hgxM
        rw [Real.sqrt_div' x (Nat.cast_nonneg M)] at h1
        refine le_trans ?_ h1
        apply div_le_div_of_nonneg_left hsx0.le (Real.sqrt_pos.mpr hMpos)
        exact hsM.trans hM2
      have hsplit : L ^ (B1 + A + 4) = L ^ (A + 4) * L ^ B1 := by
        rw [show B1 + A + 4 = (A + 4) + B1 by ring, Real.rpow_add hL0]
      rw [hsplit, ← div_div]
      calc Real.sqrt x / L ^ (A + 4) / L ^ B1
          ≤ Real.sqrt (g j) / L ^ B1 := div_le_div_of_nonneg_right hsg (by positivity)
        _ ≤ Real.sqrt (g j) / Real.log (g j) ^ B1 :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hp0 hp1
    have hmain := hK1 (g j) hg2 a ha
    have hle : ∑ q ∈ Icc 1 Q, |err (g j) q (a q)| ≤
        ∑ q ∈ Icc 1 ⌊Real.sqrt (g j) / Real.log (g j) ^ B1⌋₊,
          |psi (g j) q (a q) - g j / q.totient| :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    refine hle.trans (hmain.trans ?_)
    have hl2 : (L / 2) ^ (2 * A + 4) ≤ Real.log (g j) ^ (2 * A + 4) :=
      Real.rpow_le_rpow (by linarith) hlogg (by linarith)
    have hl2' : (L / 2) ^ (2 * A + 4) = L ^ (2 * A + 4) / 2 ^ (2 * A + 4) :=
      Real.div_rpow hL0.le (by norm_num) _
    have hpos2 : 0 < (L / 2) ^ (2 * A + 4) := Real.rpow_pos_of_pos (by linarith) _
    have h2p : 0 < (2 : ℝ) ^ (2 * A + 4) := Real.rpow_pos_of_pos (by norm_num) _
    have hLp : 0 < L ^ (2 * A + 4) := Real.rpow_pos_of_pos hL0 _
    calc K1 * g j / Real.log (g j) ^ (2 * A + 4) ≤ K1 * x / (L / 2) ^ (2 * A + 4) := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hgx hK1nn) hpos2 hl2
      _ = K1 * 2 ^ (2 * A + 4) * x / L ^ (2 * A + 4) := by
          rw [hl2']; field_simp
  have hsum1 : ∑ q ∈ Icc 1 Q, |psi (y q) q (a q) - y q / q.totient| ≤
      (∑ j ∈ Icc 1 M, ∑ q ∈ Icc 1 Q, |err (g j) q (a q)|) +
      (x / M * (L + 1)) * (∑ q ∈ Icc 1 Q, (1 : ℝ) / q.totient) + 2 * L * Q := by
    refine (sum_le_sum hstep).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_comm, ← mul_sum, sum_const, Nat.card_Icc,
      nsmul_eq_mul]
    simp only [add_tsub_cancel_right]
    ring
  have hA1 : ∑ j ∈ Icc 1 M, ∑ q ∈ Icc 1 Q, |err (g j) q (a q)| ≤ K1 * 2 ^ (2 * A + 4) * x / L ^ A := by
    refine (sum_le_sum hgrid_bound).trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, add_tsub_cancel_right]
    have hsplit : L ^ (2 * A + 4) = L ^ (A + 4) * L ^ A := by
      rw [show 2 * A + 4 = (A + 4) + A by ring, Real.rpow_add hL0]
    have hLA4p : 0 < L ^ (A + 4) := Real.rpow_pos_of_pos hL0 _
    have hX : 0 ≤ K1 * 2 ^ (2 * A + 4) * x / L ^ (2 * A + 4) := by positivity
    calc (M : ℝ) * (K1 * 2 ^ (2 * A + 4) * x / L ^ (2 * A + 4))
        ≤ L ^ (A + 4) * (K1 * 2 ^ (2 * A + 4) * x / L ^ (2 * A + 4)) :=
          mul_le_mul_of_nonneg_right hM2 hX
      _ = K1 * 2 ^ (2 * A + 4) * x / L ^ A := by
          rw [hsplit]; field_simp
  have hA2 : (x / M * (L + 1)) * (∑ q ∈ Icc 1 Q, (1 : ℝ) / q.totient) ≤ 4 * C * x / L ^ A := by
    have hc := hCsum Q
    have hlogQ : Real.log Q ≤ L := by
      rcases Nat.eq_zero_or_pos Q with h0 | hpos
      · rw [h0]; simp; linarith
      · have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hpos
        have := Real.log_le_log hQ0 (hQx.trans (sqrt_le_self' ?_))
        · exact this
        · nlinarith [Real.sqrt_nonneg x, Real.sq_sqrt hx0.le]
    have hxM0 : 0 ≤ x / M * (L + 1) := by positivity
    have hstep1 : (x / M * (L + 1)) * (∑ q ∈ Icc 1 Q, (1 : ℝ) / q.totient) ≤
        (x / M * (L + 1)) * (C * (1 + L)) :=
      mul_le_mul_of_nonneg_left (hc.trans (by nlinarith)) hxM0
    refine hstep1.trans ?_
    have hLA3' : L ^ (A + 3) = L ^ A * L ^ 3 := by
      rw [Real.rpow_add hL0]; norm_cast
    have hxM : x / M ≤ x / (L ^ A * L ^ 3) := by
      rw [← hLA3']; exact div_le_div_of_nonneg_left hx0.le (by linarith) hM1
    calc x / M * (L + 1) * (C * (1 + L)) ≤ x / (L ^ A * L ^ 3) * (L + 1) * (C * (1 + L)) := by
          have : 0 ≤ (L + 1) * (C * (1 + L)) := by positivity
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right hxM this
      _ ≤ x / (L ^ A * L ^ 3) * (4 * C * L ^ 2) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have e : (L + 1) * (C * (1 + L)) = C * (L + 1) ^ 2 := by ring
          have h4 : (L + 1) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
          rw [e]
          calc C * (L + 1) ^ 2 ≤ C * (4 * L ^ 2) := mul_le_mul_of_nonneg_left h4 hC.le
            _ = 4 * C * L ^ 2 := by ring
      _ = 4 * C * x / L ^ A * (1 / L) := by field_simp
      _ ≤ 4 * C * x / L ^ A := by
          have : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL1
          have : 0 ≤ 4 * C * x / L ^ A := by positivity
          nlinarith
  have hA3 : 2 * L * Q ≤ 2 * x / L ^ A := by
    have hLA1 : L ^ (A + 1) = L ^ A * L := by rw [Real.rpow_add hL0, Real.rpow_one]
    rw [le_div_iff₀ hLA0]
    have h1 : L * Q * L ^ A ≤ L ^ (A + 1) * Real.sqrt x := by
      rw [hLA1]
      have := mul_le_mul_of_nonneg_left hQx (show 0 ≤ L * L ^ A by positivity)
      nlinarith
    have h2 : L ^ (A + 1) * Real.sqrt x ≤ x := by
      calc L ^ (A + 1) * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_right hsxL hsx0.le
        _ = x := Real.mul_self_sqrt hx0.le
    nlinarith
  calc ∑ q ∈ Icc 1 Q, |psi (y q) q (a q) - y q / q.totient|
      ≤ _ := hsum1
    _ ≤ K1 * 2 ^ (2 * A + 4) * x / L ^ A + 4 * C * x / L ^ A + 2 * x / L ^ A := by
        linarith
    _ = (K1 * 2 ^ (2 * A + 4) + 4 * C + 2) * x / L ^ A := by ring

set_option maxHeartbeats 1000000 in
/-- Halupczok page 6, the classical psi maximum with level exponent three A plus fourteen.
CONDITIONAL ON the explicitly supplied Siegel Walfisz statement. -/
theorem bvMax_fixed_of_k7q2 (hSW : LeanLab.HeathBrown1985.SiegelWalfisz) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ,
      (∀ q, Nat.Coprime (a q) q) → ∀ y : ℕ → ℝ,
      (∀ q, 0 ≤ y q ∧ y q ≤ x) →
        ∑ q ∈ Icc 1 ⌊Real.sqrt x / Real.log x ^ (3 * A + 14)⌋₊,
          |psi (y q) q (a q) - y q / q.totient| ≤ K * x / Real.log x ^ A := by
  let B := 3 * A + 14
  have hB : 0 < B := by dsimp [B]; linarith
  obtain ⟨K, hK⟩ := bvMax_fixed_eventually_of_k7q2 hSW A hA
  have h1 : ∀ᶠ x in atTop, 2 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 2
  have h2 : ∀ᶠ x in atTop, Real.log x ^ (A + 4) ≤ Real.sqrt x := by
    have ho := (isLittleO_log_rpow_rpow_atTop (A + 4) (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      zero_lt_one
    filter_upwards [ho, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hx
    rw [Real.sqrt_eq_rpow]
    exact (le_abs_self _).trans (hx.trans (le_of_eq (abs_of_nonneg (by positivity))))
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (h1.and h2)
  set X1 := max X0 2 with hX1
  have hX12 : 2 ≤ X1 := le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set T := ((X1 + 2) * Real.log X1 + X1) * Real.log X1 ^ A / Real.log 2 ^ B with hT
  refine ⟨max K T, ?_⟩
  intro x hx a ha y hy
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hLA0 : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL0 A
  have hxL : 0 ≤ x / Real.log x ^ A := by positivity
  by_cases hxX : X0 ≤ x
  · refine (hK x hx (hX0 x hxX).1 (hX0 x hxX).2 a ha y hy).trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hxL
  · push Not at hxX
    have hxX1 : x ≤ X1 := (hxX.le).trans (le_max_left _ _)
    set L := Real.log x with hLdef
    have hLX : L ≤ Real.log X1 := Real.log_le_log hx0 hxX1
    have hlog2L : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hx
    have hterm : ∀ q ∈ Icc 1 ⌊Real.sqrt x / L ^ B⌋₊,
        |psi (y q) q (a q) - y q / q.totient| ≤ (x + 2) * L + x := by
      intro q hq
      rw [mem_Icc] at hq
      have hq0 : 0 < q := by omega
      have hd := err_sub_le q (a q) hq0 le_rfl (hy q).1 (hy q).2 (by linarith)
      rw [err_zero, sub_zero, sub_zero] at hd
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
      have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
      have hy0 := (hy q).1
      have hyx := (hy q).2
      have e1 : y q / q ≤ x := (div_le_self hy0 hq1).trans hyx
      have e2 : y q / q.totient ≤ x := (div_le_self hy0 hφ1).trans hyx
      show |err (y q) q (a q)| ≤ _
      nlinarith
    have hsum := sum_le_card_nsmul _ _ _ hterm
    rw [nsmul_eq_mul, Nat.card_Icc, add_tsub_cancel_right] at hsum
    have hLB : Real.log 2 ^ B ≤ L ^ B := Real.rpow_le_rpow hlog2.le hlog2L hB.le
    have hl2B : 0 < Real.log 2 ^ B := Real.rpow_pos_of_pos hlog2 B
    have hQ : (⌊Real.sqrt x / L ^ B⌋₊ : ℝ) ≤ x / Real.log 2 ^ B := by
      refine (Nat.floor_le (by positivity)).trans ?_
      calc Real.sqrt x / L ^ B ≤ x / L ^ B :=
            div_le_div_of_nonneg_right (sqrt_le_self' (by nlinarith)) (by positivity)
        _ ≤ x / Real.log 2 ^ B := div_le_div_of_nonneg_left hx0.le hl2B hLB
    have hW : 0 ≤ (x + 2) * L + x := by positivity
    have hLAX : L ^ A ≤ Real.log X1 ^ A := Real.rpow_le_rpow hL0.le hLX hA.le
    have hWX : (x + 2) * L + x ≤ (X1 + 2) * Real.log X1 + X1 := by
      have : (x + 2) * L ≤ (X1 + 2) * Real.log X1 :=
        mul_le_mul (by linarith) hLX hL0.le (by linarith)
      linarith
    calc _ ≤ _ := hsum
      _ ≤ x / Real.log 2 ^ B * ((x + 2) * L + x) := mul_le_mul_of_nonneg_right hQ hW
      _ ≤ T * x / L ^ A := by
          rw [hT, le_div_iff₀ hLA0]
          have hlX : 0 ≤ Real.log X1 := Real.log_nonneg (by linarith)
          have : x / Real.log 2 ^ B * ((x + 2) * L + x) * L ^ A ≤
              x / Real.log 2 ^ B * (((X1 + 2) * Real.log X1 + X1) * Real.log X1 ^ A) := by
            rw [mul_assoc]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hWX hLAX hLA0.le (by positivity)
          calc _ ≤ _ := this
            _ = _ := by field_simp
      _ ≤ max K T * x / L ^ A := by
          rw [mul_div_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hxL

set_option maxHeartbeats 1000000 in
/-- Halupczok page 6, the theta maximum with the explicit level exponent four A plus fifteen.
CONDITIONAL ON the explicitly supplied Siegel Walfisz statement. -/
theorem theta_fixed_of_k7q2 (hSW : LeanLab.HeathBrown1985.SiegelWalfisz) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ,
      (∀ q, Nat.Coprime (a q) q) → ∀ y : ℕ → ℝ,
      (∀ q, 0 ≤ y q ∧ y q ≤ x) →
        ∑ q ∈ Icc 1 ⌊Real.sqrt x / Real.log x ^ (4 * A + 15)⌋₊,
          |thetaAP (y q) q (a q) - y q / q.totient| ≤ K * x / Real.log x ^ A := by
  rw [show 4 * A + 15 = (3 * A + 14) + A + 1 by ring]
  let B0 := 3 * A + 14
  have hB0 : 0 < B0 := by dsimp [B0]; linarith
  obtain ⟨K0, hK0⟩ := bvMax_fixed_of_k7q2 hSW A hA
  set B := B0 + A + 1 with hBdef
  have hB : 0 < B := by linarith
  obtain ⟨T, hT⟩ := small_x_bound A B (Real.exp 1) hA hB
    (by have := Real.add_one_le_exp (1 : ℝ); linarith)
  refine ⟨max (K0 + 2) T, ?_⟩
  intro x hx a ha y hy
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hLA0 : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL0 A
  have hxL : 0 ≤ x / Real.log x ^ A := by positivity
  by_cases hxe : Real.exp 1 ≤ x
  · set L := Real.log x with hLdef
    have hL1 : 1 ≤ L := by
      rw [hLdef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
    have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hBB : L ^ B0 ≤ L ^ B := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hsub : Icc 1 ⌊Real.sqrt x / L ^ B⌋₊ ⊆ Icc 1 ⌊Real.sqrt x / L ^ B0⌋₊ := by
      apply Icc_subset_Icc_right; apply Nat.floor_le_floor
      exact div_le_div_of_nonneg_left hsx0.le (Real.rpow_pos_of_pos hL0 _) hBB
    have hterm : ∀ q ∈ Icc 1 ⌊Real.sqrt x / L ^ B⌋₊,
        |thetaAP (y q) q (a q) - y q / q.totient| ≤
          |psi (y q) q (a q) - y q / q.totient| + 2 * Real.sqrt x * L := by
      intro q _
      have h := psi_sub_thetaAP q (a q) (hy q).1 (hy q).2 (by linarith)
      have := abs_sub_abs_le_abs_sub (thetaAP (y q) q (a q) - y q / q.totient)
        (psi (y q) q (a q) - y q / q.totient)
      have e : thetaAP (y q) q (a q) - y q / q.totient - (psi (y q) q (a q) - y q / q.totient) =
        -(psi (y q) q (a q) - thetaAP (y q) q (a q)) := by ring
      rw [e, abs_neg, abs_of_nonneg h.1] at this
      linarith [h.2]
    have hs1 := sum_le_sum hterm
    rw [sum_add_distrib, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul] at hs1
    have hs2 : ∑ q ∈ Icc 1 ⌊Real.sqrt x / L ^ B⌋₊, |psi (y q) q (a q) - y q / q.totient| ≤
        K0 * x / L ^ A :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
        (hK0 x hx a ha y hy)
    have hQ : (⌊Real.sqrt x / L ^ B⌋₊ : ℝ) ≤ Real.sqrt x / L ^ B :=
      Nat.floor_le (by positivity)
    have hs3 : (⌊Real.sqrt x / L ^ B⌋₊ : ℝ) * (2 * Real.sqrt x * L) ≤ 2 * x / L ^ A := by
      have hLB : L ^ B = L ^ (B0 + A) * L := by
        rw [hBdef, Real.rpow_add hL0, Real.rpow_one]
      have hLA : L ^ A ≤ L ^ (B0 + A) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hLAp : 0 < L ^ (B0 + A) := Real.rpow_pos_of_pos hL0 _
      calc (⌊Real.sqrt x / L ^ B⌋₊ : ℝ) * (2 * Real.sqrt x * L)
          ≤ Real.sqrt x / L ^ B * (2 * Real.sqrt x * L) :=
            mul_le_mul_of_nonneg_right hQ (by positivity)
        _ = 2 * x / L ^ (B0 + A) := by
            rw [hLB]; field_simp; rw [Real.sq_sqrt hx0.le]
        _ ≤ 2 * x / L ^ A := div_le_div_of_nonneg_left (by positivity) hLA0 hLA
    calc _ ≤ _ := hs1
      _ ≤ K0 * x / L ^ A + 2 * x / L ^ A := add_le_add hs2 hs3
      _ = (K0 + 2) * x / L ^ A := by ring
      _ ≤ max (K0 + 2) T * x / L ^ A := by
          rw [mul_div_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hxL
  · push Not at hxe
    refine (hT x hx hxe.le (fun q => |thetaAP (y q) q (a q) - y q / q.totient|)
      (fun _ _ => abs_nonneg _) ?_).trans ?_
    · intro q hq
      · have hb := thetaAP_bounds q (a q) hq (hy q).1 (hy q).2 (by linarith)
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
        have e1 : y q / q ≤ x := (div_le_self (hy q).1 hq1).trans (hy q).2
        have e2 : y q / q.totient ≤ x := (div_le_self (hy q).1 hφ1).trans (hy q).2
        have e3 : 0 ≤ y q / q.totient := div_nonneg (hy q).1 (by linarith)
        rw [abs_le]; constructor <;> nlinarith
    · rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hxL

/-- Halupczok page 6, fixed exponent theta discrepancy mean with the lab Siegel Walfisz proof. -/
theorem theta_fixed_k7q2 (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ,
      (∀ q, Nat.Coprime (a q) q) → ∀ y : ℕ → ℝ,
      (∀ q, 0 ≤ y q ∧ y q ≤ x) →
        ∑ q ∈ Icc 1 ⌊Real.sqrt x / Real.log x ^ (4 * A + 15)⌋₊,
          |thetaAP (y q) q (a q) - y q / q.totient| ≤ K * x / Real.log x ^ A := by
  exact theta_fixed_of_k7q2 LeanLab.PNTPort.PsiChi.siegelWalfisz A hA

end K7q2Proof.QuantitativeBV346

-- copied from Discrepancy346.lean with namespace K7q2Proof.Discrepancy346
/-
AI wrote this Lean code. Codex task346.
Binary Goldbach is open.
Source: Halupczok 2008 page 6, maximal progression discrepancy.
The theta convention retains primes rather than prime powers.
-/

open Finset Real
namespace K7q2Proof.Discrepancy346
open LeanLab.PNTPort.BVMax
open LeanLab.Tolev2009 LeanLab.Tolev2009.Faithful
open K7q2Proof.Progression346



/-- Halupczok page 6, the maximum is nonnegative, including modulus zero. -/
theorem thetaError_nonneg_k7q2 (N q : ℕ) : 0 ≤ (((range (N + 1)).product (range (q + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 q then |thetaN z.1 q z.2 - (z.1 : ℝ) / q.totient| else 0)) := by
  have h := Finset.le_sup'
    (fun z : ℕ × ℕ => if Nat.Coprime z.2 q then |thetaN z.1 q z.2 - (z.1 : ℝ) / q.totient| else 0)
    (show (0, 0) ∈ (range (N + 1)).product (range (q + 1)) by simp)
  simpa only [thetaN, Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1),
    filter_empty, sum_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero, ite_self] using h

/-- Halupczok page 6, an integer prefix and a reduced representative lie below the maximum. -/
theorem thetaError_term_le_k7q2 (N q m a : ℕ) (hm : m ≤ N) (haq : a ≤ q)
    (ha : Nat.Coprime a q) :
    |thetaN m q a - (m : ℝ) / q.totient| ≤ (((range (N + 1)).product (range (q + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 q then |thetaN z.1 q z.2 - (z.1 : ℝ) / q.totient| else 0)) := by
  have h := Finset.le_sup'
    (fun z : ℕ × ℕ => if Nat.Coprime z.2 q then |thetaN z.1 q z.2 - (z.1 : ℝ) / q.totient| else 0)
    (show (m, a) ∈ (range (N + 1)).product (range (q + 1)) by
      exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩)
  simpa only [if_pos ha] using h

/-- Halupczok page 6, choose a reduced residue and prefix attaining the maximum.
A zero maximum is attained at prefix zero and residue one. -/
theorem thetaError_attained_k7q2 (N q : ℕ) :
    ∃ m a : ℕ, m ≤ N ∧ Nat.Coprime a q ∧
      (((range (N + 1)).product (range (q + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 q then |thetaN z.1 q z.2 - (z.1 : ℝ) / q.totient| else 0)) = |thetaN m q a - (m : ℝ) / q.totient| := by
  obtain ⟨⟨m, a⟩, hm, he⟩ := Finset.exists_mem_eq_sup'
    (s := (range (N + 1)).product (range (q + 1))) (by simp)
    (fun z : ℕ × ℕ => if Nat.Coprime z.2 q then |thetaN z.1 q z.2 - (z.1 : ℝ) / q.totient| else 0)
  by_cases ha : Nat.Coprime a q
  · exact ⟨m, a, by have := mem_range.mp (mem_product.mp hm).1; omega,
      ha, by simpa only [if_pos ha] using he⟩
  · refine ⟨0, 1, Nat.zero_le _, Nat.coprime_one_left _, ?_⟩
    simpa only [if_neg ha, thetaN, Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1),
      filter_empty, sum_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero] using he

/-- Halupczok page 6, the finite maximum discrepancy mean with explicit level four D plus fifteen. -/
theorem thetaError_mean_k7q2 (D : ℝ) (hD : 0 < D) :
    ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∑ q ∈ Icc 1 ⌊Real.sqrt N / Real.log N ^ (4 * D + 15)⌋₊,
        (((range (N + 1)).product (range (q + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 q then |thetaN z.1 q z.2 - (z.1 : ℝ) / q.totient| else 0)) ≤ K * N / Real.log N ^ D := by
  classical
  obtain ⟨K, hK⟩ := K7q2Proof.QuantitativeBV346.theta_fixed_k7q2 D hD
  refine ⟨K, fun N hN => ?_⟩
  choose m a hm ha he using thetaError_attained_k7q2 N
  simp_rw [he]
  have h := hK N (by exact_mod_cast hN) a ha (fun q => (m q : ℝ))
    (fun q => ⟨Nat.cast_nonneg _, by exact_mod_cast hm q⟩)
  simpa only [thetaAP, Nat.floor_natCast] using h

/-- Halupczok page 7, the exact atom_k7q2 prefix is the rational polynomial minus its linear main term. -/
theorem prefix_identity_k7q2 (k l q a m : ℕ) :
    (∑ n ∈ range (m + 1), ((if n.Prime ∧ n % k = l % k then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum k l q a / (k.totient : ℂ)))) =
      Sexp k l m ((a : ℝ) / q) - (localSum k l q a / (k.totient : ℂ)) * (m : ℂ) := by
  have h := residual_eq_sum_k7q2 k l m q a 0
  simpa only [add_zero, zero_mul, ee_zero, one_mul, mul_one,
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_id] using h.symm

end K7q2Proof.Discrepancy346

-- copied from RationalPrefix346.lean with namespace K7q2Proof.RationalPrefix346
/-
AI wrote this Lean code. Codex task346.
Binary Goldbach is open.
Source: Halupczok 2008 pages 6 to 7, rational progression replacement.
The q equal to one bridge uses the prime theta convention exactly.
-/

open Finset Real
namespace K7q2Proof.RationalPrefix346
open LeanLab.PNTPort.BVMax
open LeanLab.Tolev2009 LeanLab.Tolev2009.Faithful
open K7q2Proof.Progression346 K7q2Proof.Discrepancy346

/-- Halupczok page 7, cancel the positive progression totient in the local coefficient. -/
theorem mainCoeff_eq_lifted_k7q2 (k l q a : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (localSum k l q a / (k.totient : ℂ)) =
      (∑ r ∈ liftRes k l q, ee ((a : ℝ) * r / q)) / ((Nat.lcm k q).totient : ℂ) := by
  have hk0 : ((k.totient : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < k)).ne'
  have hm0 : (((Nat.lcm k q).totient : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.lcm_pos (by omega) (by omega))).ne'
  unfold localSum
  field_simp

/-- Halupczok page 7, at most q lifted residues occur in the local coefficient. -/
theorem lifted_card_le_k7q2 (k l q : ℕ) (hq : 1 ≤ q) : (liftRes k l q).card ≤ q := by
  have h := Finset.card_le_card_of_injOn (s := liftRes k l q) (t := range q)
    (fun r => r % q) (fun r _ => mem_range.mpr (Nat.mod_lt r (by omega)))
    (LeanLab.Tolev2009.SeriesIdentification.liftRes_projection_inj k l q)
  simpa only [card_range] using h

/-- Halupczok page 7, an elementary local coefficient bound before cancellation in the residue sum. -/
theorem mainCoeff_norm_le_k7q2 (k l q a : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    ‖(localSum k l q a / (k.totient : ℂ))‖ ≤ (q : ℝ) / (Nat.lcm k q).totient := by
  rw [mainCoeff_eq_lifted_k7q2 k l q a hk hq, norm_div]
  have hs : ‖∑ r ∈ liftRes k l q, ee ((a : ℝ) * r / q)‖ ≤ q := by
    refine (norm_sum_le _ _).trans ?_
    simp only [LeanLab.Tolev2009.Displays14to16.norm_ee, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast lifted_card_le_k7q2 k l q hq
  simpa only [Complex.norm_natCast] using div_le_div_of_nonneg_right hs
    (show (0 : ℝ) ≤ (Nat.lcm k q).totient by positivity)

/-- Halupczok page 7, the unit denominator coefficient is the reciprocal progression totient. -/
theorem mainCoeff_one_k7q2 (k l : ℕ) (hk : 1 ≤ k) (hl : Nat.Coprime l k) :
    (localSum k l 1 0 / (k.totient : ℂ)) = 1 / (k.totient : ℂ) := by
  have hk0 : ((k.totient : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < k)).ne'
  simp [localSum, liftRes_one hk hl, hk0, ee_zero]

/-- Halupczok page 6, zero phase in the exact prime polynomial is theta, not psi. -/
theorem Sexp_zero_eq_theta_k7q2 (k l m : ℕ) :
    Sexp k l m 0 = (thetaN m k l : ℂ) := by
  unfold thetaN
  rw [sum_filter, Complex.ofReal_sum]
  have hcast (n : ℕ) :
      ((if n % k = l % k ∧ n.Prime then Real.log n else 0 : ℝ) : ℂ) =
        if n % k = l % k ∧ n.Prime then (Real.log n : ℂ) else 0 := by
    split_ifs <;> rfl
  simp_rw [hcast]
  rw [← positive_sum_k7q2 m (fun n =>
    if n % k = l % k ∧ n.Prime then (Real.log n : ℂ) else 0)]
  simp only [Sexp, sum_filter, zero_mul, ee_zero, mul_one]
  apply sum_congr rfl
  intro n hn
  by_cases hn0 : n = 0
  · simp [hn0]
  · simp only [if_neg hn0]
    by_cases hp : n.Prime <;> by_cases hc : n % k = l % k <;> simp [hp, hc]

/-- Halupczok page 7, the unit rational denominator prefix is controlled by thetaError_k7q2. -/
theorem prefixError_one_le_k7q2 (k l N : ℕ) (hk : 1 ≤ k) (hl : Nat.Coprime l k) (hlk : l ≤ k) :
    ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % k = l % k then (Real.log n : ℂ) * ee ((0 : ℝ) / 1 * n) else 0) -
    if n = 0 then 0 else (localSum k l 1 0 / (k.totient : ℂ)))‖)) ≤ (((range (N + 1)).product (range (k + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 k then |thetaN z.1 k z.2 - (z.1 : ℝ) / k.totient| else 0)) := by
  skip
  apply Finset.sup'_le
  intro m hm
  have hpre := prefix_identity_k7q2 k l 1 0 m
  simp only [Nat.cast_one, Nat.cast_zero, zero_div] at hpre
  simp only [Nat.cast_one, Nat.cast_zero, zero_div]
  rw [hpre, mainCoeff_one_k7q2 k l hk hl]
  rw [Sexp_zero_eq_theta_k7q2]
  have he : (thetaN m k l : ℂ) - 1 / (k.totient : ℂ) * m =
      ((thetaN m k l - (m : ℝ) / k.totient : ℝ) : ℂ) := by push_cast; ring
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact thetaError_term_le_k7q2 N k m l (by have := mem_range.mp hm; omega) hlk hl

/-- Halupczok page 6, an unconditional unit denominator progression prefix mean.
No identity for nonunit rational phases is assumed. -/
theorem prefixError_one_mean_k7q2 (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ l : ℕ → ℕ,
      (∀ k, 1 ≤ k → l k ≤ k ∧ Nat.Coprime (l k) k) →
        ∑ k ∈ Icc 1 ⌊Real.sqrt N / Real.log N ^ (4 * D + 15)⌋₊,
          ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % k = (l k) % k then (Real.log n : ℂ) * ee ((0 : ℝ) / 1 * n) else 0) -
    if n = 0 then 0 else (localSum k (l k) 1 0 / (k.totient : ℂ)))‖)) ≤ C * N / Real.log N ^ D := by
  obtain ⟨C, hC⟩ := thetaError_mean_k7q2 D hD
  refine ⟨C, fun N hN l hl => ?_⟩
  refine (sum_le_sum fun k hk => ?_).trans (hC N hN)
  have hk1 := (mem_Icc.mp hk).1
  exact prefixError_one_le_k7q2 k (l k) N hk1 (hl k hk1).2 (hl k hk1).1

end K7q2Proof.RationalPrefix346

-- copied from RationalCRT346.lean with namespace K7q2Proof.RationalCRT346
/-
AI wrote this Lean code. Codex task346.
Binary Goldbach is open.
Source: Halupczok 2008 pages 6 to 7, rational prime residue decomposition.
-/

open Finset Real
namespace K7q2Proof.RationalCRT346
open LeanLab.PNTPort.BVMax
open LeanLab.Tolev2009 LeanLab.Tolev2009.Faithful
open K7q2Proof.Progression346 K7q2Proof.Discrepancy346
open K7q2Proof.RationalPrefix346

/-- Halupczok page 6, reducing an admissible prime residue to the joint modulus. -/
theorem mod_mem_liftRes_k7q2 (k l q p : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    p % Nat.lcm k q ∈ liftRes k l q ↔
      p % k = l % k ∧ Nat.Coprime p (Nat.lcm k q) := by
  have hM : 0 < Nat.lcm k q := Nat.lcm_pos hk hq
  have hc := LeanLab.Tolev2009.SeriesIdentification.coprime_modEq (Nat.lcm k q)
    (p % Nat.lcm k q) p (Nat.mod_mod p (Nat.lcm k q))
  simp only [liftRes, mem_filter, mem_range, Nat.mod_lt p hM,
    Nat.mod_mod_of_dvd p (Nat.dvd_lcm_left k q), hc, true_and]

/-- Halupczok page 6, a rational phase is unchanged on a joint residue class. -/
theorem phase_eq_lifted_k7q2 (k q a p r : ℕ) (hq : 1 ≤ q) (he : p % Nat.lcm k q = r) :
    ee ((a : ℝ) / q * p) = ee ((a : ℝ) * r / q) := by
  have hpq : p % q = r % q := by
    rw [← he, Nat.mod_mod_of_dvd p (Nat.dvd_lcm_right k q)]
  calc
    _ = ee ((a : ℝ) * p / q) := by congr 1; ring
    _ = ee ((a : ℝ) * (p % q : ℕ) / q) := LeanLab.Tolev2009.SeriesIdentification.ee_rat_mod a p q hq
    _ = ee ((a : ℝ) * (r % q : ℕ) / q) := by rw [hpq]
    _ = _ := (LeanLab.Tolev2009.SeriesIdentification.ee_rat_mod a r q hq).symm

/-- Halupczok page 6, the prime polynomial written on its positive integer interval. -/
theorem Sexp_eq_Icc_k7q2 (k l N : ℕ) (α : ℝ) :
    Sexp k l N α = ∑ p ∈ Icc 1 N,
      if p.Prime ∧ p % k = l % k then (Real.log p : ℂ) * ee (α * p) else 0 := by
  rw [← positive_sum_k7q2]
  simp only [Sexp, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases h : p = 0
  · simp [h]
  · simp [h]

/-- Halupczok page 6, regroup the reduced prime part by the joint progression residue. -/
theorem lifted_theta_identity_k7q2 (k l N q a : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ p % k = l % k ∧
        Nat.Coprime p (Nat.lcm k q)), (Real.log p : ℂ) * ee ((a : ℝ) / q * p)) =
      ∑ r ∈ liftRes k l q, ee ((a : ℝ) * r / q) * (thetaN N (Nat.lcm k q) r : ℂ) := by
  let s := (Icc 1 N).filter (fun p => p.Prime ∧ p % k = l % k ∧ Nat.Coprime p (Nat.lcm k q))
  have hmap : ∀ p ∈ s, p % Nat.lcm k q ∈ liftRes k l q := by
    intro p hp
    exact (mod_mem_liftRes_k7q2 k l q p hk hq).mpr (mem_filter.mp hp).2.2
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro r hr
  have hrM : r < Nat.lcm k q := mem_range.mp (mem_filter.mp hr).1
  have hset : s.filter (fun p => p % Nat.lcm k q = r) =
      (Icc 1 N).filter (fun p => p % Nat.lcm k q = r % Nat.lcm k q ∧ p.Prime) := by
    ext p
    simp only [s, mem_filter, Nat.mod_eq_of_lt hrM]
    constructor
    · rintro ⟨⟨hp, hpprime, hpk, hcop⟩, hmod⟩
      exact ⟨hp, hmod, hpprime⟩
    · rintro ⟨hp, hmod, hpprime⟩
      have hplift : p % Nat.lcm k q ∈ liftRes k l q := by rw [hmod]; exact hr
      have hpc := (mod_mem_liftRes_k7q2 k l q p hk hq).mp hplift
      exact ⟨⟨hp, hpprime, hpc⟩, hmod⟩
  rw [hset]
  unfold thetaN
  rw [Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro p hp
  have hmod := (mem_filter.mp hp).2.1
  rw [Nat.mod_eq_of_lt hrM] at hmod
  rw [phase_eq_lifted_k7q2 k q a p r hq hmod]
  ring



/-- Halupczok page 6, the exact rational prime polynomial split before any error bound. -/
theorem rational_prime_decomposition_k7q2 (k l N q a : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    Sexp k l N ((a : ℝ) / q) =
      (∑ r ∈ liftRes k l q, ee ((a : ℝ) * r / q) * (thetaN N (Nat.lcm k q) r : ℂ)) +
        (∑ p ∈ Icc 1 N, if p.Prime ∧ p % k = l % k ∧ ¬ Nat.Coprime p (Nat.lcm k q)
    then (Real.log p : ℂ) * ee ((a : ℝ) / q * p) else 0) := by
  rw [← lifted_theta_identity_k7q2 k l N q a hk hq, Sexp_eq_Icc_k7q2]
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases hprime : p.Prime <;> by_cases hmod : p % k = l % k <;>
    by_cases hcop : Nat.Coprime p (Nat.lcm k q) <;> simp [hprime, hmod, hcop]

/-- Halupczok page 7, exact rational prefix error as lifted theta errors and bad primes. -/
theorem rational_prefix_identity_k7q2 (k l N q a : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (∑ n ∈ range (N + 1), ((if n.Prime ∧ n % k = l % k then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum k l q a / (k.totient : ℂ)))) =
      (∑ r ∈ liftRes k l q, ee ((a : ℝ) * r / q) *
        ((thetaN N (Nat.lcm k q) r : ℂ) - (N : ℂ) / ((Nat.lcm k q).totient : ℂ))) +
          (∑ p ∈ Icc 1 N, if p.Prime ∧ p % k = l % k ∧ ¬ Nat.Coprime p (Nat.lcm k q)
    then (Real.log p : ℂ) * ee ((a : ℝ) / q * p) else 0) := by
  rw [prefix_identity_k7q2, rational_prime_decomposition_k7q2 k l N q a hk hq,
    mainCoeff_eq_lifted_k7q2 k l q a hk hq]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, div_eq_mul_inv]
  ring

/-- Halupczok page 7, nonreduced primes in a reduced k progression are nonreduced modulo q. -/
theorem bad_prime_not_coprime_q_k7q2 (k l q p : ℕ) (hl : Nat.Coprime l k)
    (hpk : p % k = l % k) (hbad : ¬ Nat.Coprime p (Nat.lcm k q)) :
    ¬ Nat.Coprime p q := by
  intro hpq
  have hpc : Nat.Coprime p k := (LeanLab.Tolev2009.SeriesIdentification.coprime_modEq k p l hpk).mpr hl
  exact hbad ((hpc.mul_right hpq).coprime_dvd_right (Nat.lcm_dvd_mul k q))

/-- Halupczok page 7, the omitted prime polynomial is bounded by the bad von Mangoldt mass. -/
theorem badPrimeSum_norm_le_k7q2 (k l N q a : ℕ) (hl : Nat.Coprime l k) :
    ‖(∑ p ∈ Icc 1 N, if p.Prime ∧ p % k = l % k ∧ ¬ Nat.Coprime p (Nat.lcm k q)
    then (Real.log p : ℂ) * ee ((a : ℝ) / q * p) else 0)‖ ≤ LeanLab.PNTPort.BV.psiBad N q := by
  unfold LeanLab.PNTPort.BV.psiBad
  rw [Nat.floor_natCast, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  by_cases hc : p.Prime ∧ p % k = l % k ∧ ¬ Nat.Coprime p (Nat.lcm k q)
  · have hbad := bad_prime_not_coprime_q_k7q2 k l q p hl hc.2.1 hc.2.2
    simp only [if_pos hc, if_pos hbad, norm_mul, LeanLab.Tolev2009.Displays14to16.norm_ee, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg p),
      ArithmeticFunction.vonMangoldt_apply_prime hc.1]
    exact le_rfl
  · rw [if_neg hc, norm_zero]
    split_ifs <;> first | exact le_rfl | exact ArithmeticFunction.vonMangoldt_nonneg

/-- Halupczok page 7, bad prime mass is bounded uniformly over every integer prefix. -/
theorem badPrimeSum_prefix_bound_k7q2 (k l m N q a : ℕ) (hl : Nat.Coprime l k)
    (hm : m ≤ N) (hN : 1 ≤ N) (hq : 1 ≤ q) :
    ‖(∑ p ∈ Icc 1 m, if p.Prime ∧ p % k = l % k ∧ ¬ Nat.Coprime p (Nat.lcm k q)
    then (Real.log p : ℂ) * ee ((a : ℝ) / q * p) else 0)‖ ≤ Real.log q / Real.log 2 * Real.log N := by
  refine (badPrimeSum_norm_le_k7q2 k l m q a hl).trans (le_trans ?_
    (LeanLab.PNTPort.BV.psiBad_le (by exact_mod_cast hN) hq))
  unfold LeanLab.PNTPort.BV.psiBad
  simp only [Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hp).1).1,
      (mem_Icc.mp (mem_filter.mp hp).1).2.trans hm⟩, (mem_filter.mp hp).2⟩
  · intro p hp hp'; exact ArithmeticFunction.vonMangoldt_nonneg

/-- Halupczok page 7, the rational atom_k7q2 prefix is bounded by lcm theta discrepancy and bad primes. -/
theorem prefix_norm_le_theta_k7q2 (k l m N q a : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (hm : m ≤ N) :
    ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % k = l % k then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum k l q a / (k.totient : ℂ)))‖ ≤
      (q : ℝ) * (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) + ‖(∑ p ∈ Icc 1 m, if p.Prime ∧ p % k = l % k ∧ ¬ Nat.Coprime p (Nat.lcm k q)
    then (Real.log p : ℂ) * ee ((a : ℝ) / q * p) else 0)‖ := by
  rw [rational_prefix_identity_k7q2 k l m q a hk hq]
  apply (norm_add_le _ _).trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ ∑ r ∈ liftRes k l q, ‖ee ((a : ℝ) * r / q) *
        ((thetaN m (Nat.lcm k q) r : ℂ) - (m : ℂ) / ((Nat.lcm k q).totient : ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _r ∈ liftRes k l q, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) := by
      apply sum_le_sum
      intro r hr
      have hrM := mem_range.mp (mem_filter.mp hr).1
      have hrc := (mem_filter.mp hr).2.2
      have he : (thetaN m (Nat.lcm k q) r : ℂ) - (m : ℂ) / ((Nat.lcm k q).totient : ℂ) =
          ((thetaN m (Nat.lcm k q) r - (m : ℝ) / (Nat.lcm k q).totient : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [norm_mul, LeanLab.Tolev2009.Displays14to16.norm_ee, one_mul, he, Complex.norm_real, Real.norm_eq_abs]
      exact thetaError_term_le_k7q2 N (Nat.lcm k q) m r hm hrM.le hrc
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (thetaError_nonneg_k7q2 N _)
      exact_mod_cast lifted_card_le_k7q2 k l q hq

/-- Halupczok pages 6 to 7, a complete finite rational prime prefix to theta bridge.
The extra factor q is retained rather than claiming the printed cancellation estimate. -/
theorem prefixError_le_theta_k7q2 (k l N q a : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hl : Nat.Coprime l k) (hN : 1 ≤ N) :
    ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % k = l % k then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum k l q a / (k.totient : ℂ)))‖)) ≤ (q : ℝ) * (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
      Real.log q / Real.log 2 * Real.log N := by
  skip
  apply Finset.sup'_le
  intro m hm
  have hmN : m ≤ N := by have := mem_range.mp hm; omega
  exact (prefix_norm_le_theta_k7q2 k l m N q a hk hq hmN).trans
    (add_le_add le_rfl (badPrimeSum_prefix_bound_k7q2 k l m N q a hl hmN hN hq))

end K7q2Proof.RationalCRT346

-- copied from ScalarEnvelope346.lean with namespace K7q2Proof.ScalarEnvelope346
/-
AI wrote this Lean code. Codex task346.
Binary Goldbach is open.
Source: Halupczok 2008 pages 7 to 11, positive discrepancy products before averaging.
The extra rational factor q is retained explicitly.
-/

open Finset Real
namespace K7q2Proof.ScalarEnvelope346
open LeanLab.Tolev2009 LeanLab.Tolev2009.Faithful
open K7q2Proof.Progression346 K7q2Proof.Discrepancy346
open K7q2Proof.RationalPrefix346 K7q2Proof.RationalCRT346





/-- Halupczok page 8, monotonicity of each positive homogeneous_k7q2 polynomial. -/
theorem positivePart_mono_k7q2 (j : ℕ) (b d B D : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hd0 : ∀ i, 0 ≤ d i)
    (hB0 : ∀ i, 0 ≤ B i) (hD0 : ∀ i, 0 ≤ D i)
    (hb : ∀ i, b i ≤ B i) (hd : ∀ i, d i ≤ D i) :
    (if j = 1 then d 0 * b 1 * b 2 + b 0 * d 1 * b 2 + b 0 * b 1 * d 2
  else if j = 2 then d 0 * d 1 * b 2 + d 0 * b 1 * d 2 + b 0 * d 1 * d 2
  else if j = 3 then d 0 * d 1 * d 2 else 0) ≤ (if j = 1 then D 0 * B 1 * B 2 + B 0 * D 1 * B 2 + B 0 * B 1 * D 2
  else if j = 2 then D 0 * D 1 * B 2 + D 0 * B 1 * D 2 + B 0 * D 1 * D 2
  else if j = 3 then D 0 * D 1 * D 2 else 0) := by
  have hb00 := hb0 0
  have hb01 := hb0 1
  have hb02 := hb0 2
  have hd00 := hd0 0
  have hd01 := hd0 1
  have hd02 := hd0 2
  have hB00 := hB0 0
  have hB01 := hB0 1
  have hB02 := hB0 2
  have hD00 := hD0 0
  have hD01 := hD0 1
  have hD02 := hD0 2
  skip
  split_ifs <;> gcongr <;> first | apply hb | apply hd | positivity

/-- Halupczok page 8, the main scalar profile is nonnegative. -/
theorem mainProfile_nonneg_k7q2 (N q k : ℕ) : 0 ≤ ((N : ℝ) * q / k.totient) := by
  skip
  positivity

/-- Halupczok page 8, the error scalar profile is nonnegative for nonnegative Q. -/
theorem errorProfile_nonneg_k7q2 (Q : ℝ) (N q k : ℕ) (hQ : 0 ≤ Q) :
    0 ≤ ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) := by
  skip
  exact mul_nonneg (mul_nonneg (by positivity) hQ)
    (add_nonneg (thetaError_nonneg_k7q2 _ _) (div_nonneg
      (mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg (by norm_num)))
        (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)))

/-- Halupczok pages 7 to 8, replace the lcm totient by the progression totient. -/
theorem main_profile_bound_k7q2 (k l N q a : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (N : ℝ) * ‖(localSum k l q a / (k.totient : ℂ))‖ ≤ ((N : ℝ) * q / k.totient) := by
  have hkφ : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  have hM : 0 < Nat.lcm k q := Nat.lcm_pos hk hq
  have hφ : (k.totient : ℝ) ≤ (Nat.lcm k q).totient := by
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hM)
      (Nat.totient_dvd_of_dvd (Nat.dvd_lcm_left k q))
  have hc := (mainCoeff_norm_le_k7q2 k l q a hk hq).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg q) hkφ hφ)
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N)

/-- Halupczok page 8, the scalar error profile controls a complete rational arc. -/
theorem error_profile_bound_k7q2 (Q : ℝ) (k l N q a : ℕ) (hQ : 1 ≤ Q)
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q)
    (hl : Nat.Coprime l k) (hN : 1 ≤ N) :
    (1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) * ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % k = l % k then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum k l q a / (k.totient : ℂ)))‖)) ≤
      ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)) := by
  have hQ0 : 0 < Q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : |1 / ((q : ℝ) * ((N : ℝ) / Q))| = Q / ((q : ℝ) * N) := by
    rw [abs_of_pos (by positivity)]
    field_simp
  have hfac : 1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N ≤
      (1 + 2 * π) * (Q / q) := by
    rw [hs]
    have he : 2 * π * (Q / ((q : ℝ) * N)) * N = 2 * π * (Q / q) := by field_simp
    rw [he]
    have hx := (one_le_div hq0).mpr hqQ
    nlinarith
  refine (mul_le_mul hfac (prefixError_le_theta_k7q2 k l N q a hk hq hl hN)
    (prefixError_nonneg_k7q2 _ _ _ _ _) (by positivity)).trans_eq ?_
  skip
  field_simp
  simp only [mul_comm, mul_assoc, mul_left_comm]





/-- Halupczok page 8, every scalar arc bound is nonnegative. -/
theorem scalarArc_nonneg_k7q2 (j : ℕ) (Q : ℝ) (N q : ℕ) (k : Fin 3 → ℕ) (hQ : 0 ≤ Q) :
    0 ≤ ((2 * Q / N) * (if j = 1 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 2 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 3 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)) := by
  exact mul_nonneg (by positivity)
    (positivePart_nonneg_k7q2 _ _ _ (fun i => mainProfile_nonneg_k7q2 _ _ _)
      (fun i => errorProfile_nonneg_k7q2 _ _ _ _ hQ))

/-- Halupczok page 8, every scalar denominator sum is nonnegative. -/
theorem scalarEnvelope_nonneg_k7q2 (j : ℕ) (Q : ℝ) (N : ℕ) (k : Fin 3 → ℕ) (hQ : 0 ≤ Q) :
    0 ≤ (∑ q ∈ Icc 1 ⌊Q⌋₊, ((2 * Q / N) * (if j = 1 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 2 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 3 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0))) := sum_nonneg fun q hq => scalarArc_nonneg_k7q2 j Q N q k hQ

/-- Halupczok page 8, each rational numerator costs at most one qth of the scalar arc. -/
theorem arcEnvelope_le_scalar_k7q2 (j : ℕ) (Q : ℝ) (N q a : ℕ) (k l : Fin 3 → ℕ)
    (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q)
    (hk : ∀ i, 1 ≤ k i) (hl : ∀ i, Nat.Coprime (l i) (k i)) :
    ((2 * |1 / ((q : ℝ) * ((N : ℝ) / Q))|) * (if j = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0)) ≤ ((2 * Q / N) * (if j = 1 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 2 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 3 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)) / q := by
  have hQ0 : 0 < Q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  apply (le_div_iff₀ hq0).mpr
  have hp := positivePart_mono_k7q2 j
    (fun i => (N : ℝ) * ‖(localSum (k i) (l i) q a / ((k i).totient : ℂ))‖)
    (fun i => (1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k i) = (l i) % (k i) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k i) (l i) q a / ((k i).totient : ℂ)))‖)))
    (fun i => ((N : ℝ) * q / (k i).totient)) (fun i => ((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k i) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k i) q) then |thetaN z.1 (Nat.lcm (k i) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k i) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
    (fun i => by positivity)
    (fun i => mul_nonneg (by positivity) (prefixError_nonneg_k7q2 _ _ _ _ _))
    (fun i => mainProfile_nonneg_k7q2 _ _ _)
    (fun i => errorProfile_nonneg_k7q2 _ _ _ _ hQ0.le)
    (fun i => main_profile_bound_k7q2 (k i) (l i) N q a (hk i) hq)
    (fun i => error_profile_bound_k7q2 Q (k i) (l i) N q a hQ (hk i) hq hqQ (hl i) hN)
  have hs : (2 * |1 / ((q : ℝ) * ((N : ℝ) / Q))|) * q = 2 * Q / N := by
    rw [abs_of_pos (by positivity)]
    field_simp
  calc
    _ = (2 * Q / N) * (if j = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
          ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
          ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
          ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
          ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
          ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
          ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
          ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
          ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
          ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
          ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
          ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
          ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0) := by
      skip
      rw [mul_right_comm, hs]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- Halupczok page 8, reduce the entire positive arc envelope to scalar arithmetic. -/
theorem errorEnvelope_le_scalar_k7q2 (j : ℕ) (Q : ℝ) (N : ℕ) (k l : Fin 3 → ℕ)
    (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hk : ∀ i, 1 ≤ k i)
    (hl : ∀ i, Nat.Coprime (l i) (k i)) :
    (∑ q ∈ Icc 1 ⌊Q⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ((2 * |1 / ((q : ℝ) * ((N : ℝ) / Q))|) * (if j = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * ((N : ℝ) / Q))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0))) ≤ (∑ q ∈ Icc 1 ⌊Q⌋₊, ((2 * Q / N) * (if j = 1 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 2 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 3 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0))) := by
  apply sum_le_sum
  intro q hq
  have hq1 := (mem_Icc.mp hq).1
  have hqQ : (q : ℝ) ≤ Q := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (by linarith))
  have hc : (((range q).filter (fun a => Nat.Coprime a q)).card : ℝ) ≤ q := by
    exact_mod_cast (card_filter_le (range q) (fun a => Nat.Coprime a q)).trans_eq (card_range q)
  calc
    _ ≤ ∑ _a ∈ (range q).filter (fun a => Nat.Coprime a q), ((2 * Q / N) * (if j = 1 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 2 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 3 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)) / q :=
      sum_le_sum fun a ha => arcEnvelope_le_scalar_k7q2 j Q N q a k l hQ hN hq1 hqQ hk hl
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
      calc
        _ ≤ (q : ℝ) * (((2 * Q / N) * (if j = 1 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 2 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 3 then (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * Q * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)) / q) :=
          mul_le_mul_of_nonneg_right hc (div_nonneg (scalarArc_nonneg_k7q2 j Q N q k (by linarith)) hq0.le)
        _ = _ := by field_simp

/-- Halupczok page 8, remove the residue maximum of a nonnegative residue independent bound. -/
theorem EF_independent_le_k7q2 (G : (Fin 3 → ℕ) → ℝ) (hG : ∀ k, 0 ≤ G k)
    (l₃ : ℕ) (B : ℝ) (N : ℕ) :
    EF (fun k _l => G k) (fun _ => 1) l₃ B N ≤
      ∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff B N), ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff B N),
        ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 B N), G ![k₁, k₂, k₃] := by
  unfold EF
  apply sum_le_sum
  intro k₁ hk₁
  apply sum_le_sum
  intro k₂ hk₂
  have h0 : 0 ≤ ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 B N), G ![k₁, k₂, k₃] :=
    sum_nonneg fun _ _ => hG _
  unfold innerF
  refine Real.iSup_le (fun l₁ => Real.iSup_le (fun h₁ => Real.iSup_le
    (fun l₂ => Real.iSup_le (fun h₂ => ?_) h0) h0) h0) h0
  simp only [one_mul]
  rw [abs_of_nonneg (sum_nonneg fun _ _ => hG _)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hG _)



/-- Halupczok pages 8 to 11, the rational prefix mean follows from a scalar rectangular mean. -/
theorem prefix_mean_le_scalar_k7q2 (j : ℕ) (A : ℝ) (N l₃ : ℕ)
    (hQ : 1 ≤ Qof A N) (hN : 1 ≤ N) :
    EF (fun k l => (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ((2 * |1 / ((q : ℝ) * (τof A N))|) * (if j = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0))))
      (fun _ => 1) l₃ (10 ^ 4 * A) N ≤ (∑ k₁ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
    ∑ k₂ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N),
      ∑ k₃ ∈ Icc 1 (LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N),
        (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if j = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (![k₁, k₂, k₃] 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (![k₁, k₂, k₃] 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 0) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 1) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (![k₁, k₂, k₃] 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (![k₁, k₂, k₃] 2) q) then |thetaN z.1 (Nat.lcm (![k₁, k₂, k₃] 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (![k₁, k₂, k₃] 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)))) := by
  have hQ0 : 0 ≤ Qof A N := by linarith
  refine le_trans ?_ (EF_independent_le_k7q2 (((fun (k : Fin 3 → ℕ) => ∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if j = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0)))))
    (fun k => scalarEnvelope_nonneg_k7q2 j (Qof A N) N k hQ0) l₃ (10 ^ 4 * A) N)
  simpa only [one_mul] using K7q2Proof.EFdom.EF_dominate_k7q2
    (fun k l => (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ((2 * |1 / ((q : ℝ) * (τof A N))|) * (if j = 1 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 2 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 2) (l 2) q a / ((k 2).totient : ℂ))‖) + ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((N : ℝ) * ‖(localSum (k 1) (l 1) q a / ((k 1).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) + ((N : ℝ) * ‖(localSum (k 0) (l 0) q a / ((k 0).totient : ℂ))‖) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖)))
  else if j = 3 then ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 0) = (l 0) % (k 0) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 0) (l 0) q a / ((k 0).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 1) = (l 1) % (k 1) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 1) (l 1) q a / ((k 1).totient : ℂ)))‖))) * ((1 + 2 * π * |1 / ((q : ℝ) * (τof A N))| * N) *
      ((range (N + 1)).sup' (by simp) (fun m => ‖∑ n ∈ range (m + 1), ((if n.Prime ∧ n % (k 2) = (l 2) % (k 2) then (Real.log n : ℂ) * ee ((a : ℝ) / q * n) else 0) -
    if n = 0 then 0 else (localSum (k 2) (l 2) q a / ((k 2).totient : ℂ)))‖))) else 0))))
    (fun k _l => (∑ q ∈ Icc 1 ⌊(Qof A N)⌋₊, ((2 * (Qof A N) / N) * (if j = 1 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((N : ℝ) * q / (k 0).totient)) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 2 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 2).totient)) + (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((N : ℝ) * q / (k 1).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) + (((N : ℝ) * q / (k 0).totient)) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q)))
  else if j = 3 then (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 0) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 0) q) then |thetaN z.1 (Nat.lcm (k 0) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 0) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 1) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 1) q) then |thetaN z.1 (Nat.lcm (k 1) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 1) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) * (((1 + 2 * π) * (Qof A N) * ((((range (N + 1)).product (range ((Nat.lcm (k 2) q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm (k 2) q) then |thetaN z.1 (Nat.lcm (k 2) q) z.2 - (z.1 : ℝ) / (Nat.lcm (k 2) q).totient| else 0)) +
    (Real.log q / Real.log 2 * Real.log N) / q))) else 0))))
    (fun _ => 1) l₃ (10 ^ 4 * A) 1 N (by intro k; norm_num) (by norm_num)
    (fun k l => scalarEnvelope_nonneg_k7q2 j (Qof A N) N k hQ0)
    (by
      intro k l hk hl
      rw [abs_of_nonneg (errorEnvelope_nonneg_k7q2 _ _ _ _ _ _)]
      simpa only [one_mul, τof] using errorEnvelope_le_scalar_k7q2 j (Qof A N) N k l hQ hN hk hl)

end K7q2Proof.ScalarEnvelope346

-- copied from LcmMultiplicity346.lean with namespace K7q2Proof.LcmMultiplicity346
/-
AI wrote this Lean code. Codex task346.
Binary Goldbach is open.
Source: Halupczok 2008 pages 9 to 11, the lcm multiplicity weights.
The fixed denominator gcd map is injective on every lcm fiber.
-/

open Finset Real
namespace K7q2Proof.LcmMultiplicity346
open LeanLab.HeathBrown1985



/-- Halupczok page 9, a fixed q lcm fiber injects into the divisors of q via gcd. -/
theorem fiberCount_le_divisors_k7q2 (K q h : ℕ) (hq : 1 ≤ q) :
    (((Icc 1 K).filter (fun k => Nat.lcm k q = h)).card) ≤ q.divisors.card := by
  skip
  apply Finset.card_le_card_of_injOn (fun k => Nat.gcd k q)
  · intro k hk
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k q, by omega⟩
  · intro k hk k' hk' he
    change Nat.gcd k q = Nat.gcd k' q at he
    have hk0 := (mem_filter.mp hk).2
    have hk1 := (mem_filter.mp hk').2
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < q)
    calc
      k * q = Nat.gcd k q * Nat.lcm k q := (Nat.gcd_mul_lcm k q).symm
      _ = Nat.gcd k' q * Nat.lcm k' q := by rw [hk0, hk1, he]
      _ = k' * q := Nat.gcd_mul_lcm k' q



/-- Halupczok pages 9 to 11, all positive degree multiplicity weights have a harmonic bound.
This sufficient bound keeps the common denominator rather than discarding its powers. -/
theorem fiberMoment_le_k7q2 (r R : ℕ) (K h : Fin r → ℕ) (hr : 1 ≤ r) :
    (∑ q ∈ Icc 1 R, (∏ i : Fin r, ((((Icc 1 (K i)).filter (fun k => Nat.lcm k q = (h i))).card) : ℝ)) / (q : ℝ) ^ r) ≤ Hn R ^ (2 ^ r) := by
  skip
  refine (sum_le_sum fun q hq => ?_).trans (LeanLab.Tolev2009.CoefficientMoment314.reciprocal_moment r R)
  have hq1 := (mem_Icc.mp hq).1
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqpos : (0 : ℝ) < q := by linarith
  have hcount : (∏ i : Fin r, ((((Icc 1 (K i)).filter (fun k => Nat.lcm k q = (h i))).card) : ℝ)) ≤ (q.divisors.card : ℝ) ^ r := by
    calc
      _ ≤ ∏ _i : Fin r, (q.divisors.card : ℝ) := by
        apply prod_le_prod₀
        · intro i _; positivity
        · intro i _; exact_mod_cast fiberCount_le_divisors_k7q2 (K i) q (h i) hq1
      _ = _ := by simp
  have hden : (q : ℝ) ≤ (q : ℝ) ^ r := by
    simpa only [pow_one] using pow_le_pow_right₀ hqR hr
  exact (div_le_div_of_nonneg_right hcount (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) hqpos hden)

/-- Halupczok page 9, the one error multiplicity weight is at most the harmonic square. -/
theorem linear_fiber_weight_k7q2 (K R h : ℕ) :
    (∑ q ∈ Icc 1 R, ((((Icc 1 K).filter (fun k => Nat.lcm k q = h)).card) : ℝ) / q) ≤ Hn R ^ 2 := by
  simpa only [Fin.prod_univ_one, pow_one, Nat.reducePow] using
    fiberMoment_le_k7q2 1 R (fun _ => K) (fun _ => h) (by norm_num)

/-- Halupczok page 10, a sufficient fourth harmonic power for the two error multiplicity. -/
theorem quadratic_fiber_weight_k7q2 (K H R h t : ℕ) :
    (∑ q ∈ Icc 1 R, ((((Icc 1 K).filter (fun k => Nat.lcm k q = h)).card) : ℝ) * (((Icc 1 H).filter (fun k => Nat.lcm k q = t)).card) / (q : ℝ) ^ 2) ≤
      Hn R ^ 4 := by
  have h := fiberMoment_le_k7q2 2 R ![K, H] ![h, t] (by norm_num)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reducePow] at h ⊢
  exact h

/-- Halupczok pages 10 to 11, a sufficient eighth harmonic power for three errors. -/
theorem cubic_fiber_weight_k7q2 (K H J R h t u : ℕ) :
    (∑ q ∈ Icc 1 R, ((((Icc 1 K).filter (fun k => Nat.lcm k q = h)).card) : ℝ) * (((Icc 1 H).filter (fun k => Nat.lcm k q = t)).card) * (((Icc 1 J).filter (fun k => Nat.lcm k q = u)).card) /
      (q : ℝ) ^ 3) ≤ Hn R ^ 8 := by
  have h := fiberMoment_le_k7q2 3 R ![K, H, J] ![h, t, u] (by norm_num)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.reducePow, mul_assoc] at h ⊢
  exact h

/-- Halupczok page 9, regroup any scalar progression weight by its exact lcm value. -/
theorem sum_lcm_eq_k7q2 (K q M : ℕ) (hq : 1 ≤ q) (f : ℕ → ℝ)
    (hM : ∀ k ∈ Icc 1 K, Nat.lcm k q ≤ M) :
    (∑ k ∈ Icc 1 K, f (Nat.lcm k q)) =
      ∑ h ∈ Icc 1 M, ((((Icc 1 K).filter (fun k => Nat.lcm k q = h)).card) : ℝ) * f h := by
  have hmap : ∀ k ∈ Icc 1 K, Nat.lcm k q ∈ Icc 1 M := by
    intro k hk
    exact mem_Icc.mpr ⟨Nat.lcm_pos (mem_Icc.mp hk).1 hq, hM k hk⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro h hh
  have he : (∑ k ∈ (Icc 1 K).filter (fun k => Nat.lcm k q = h), f (Nat.lcm k q)) =
      ∑ _k ∈ (Icc 1 K).filter (fun k => Nat.lcm k q = h), f h := by
    apply sum_congr rfl
    intro k hk
    rw [(mem_filter.mp hk).2]
  rw [he, sum_const, nsmul_eq_mul]

/-- Halupczok page 9, a positive lcm sum is controlled by the divisor multiplicity of q. -/
theorem sum_lcm_le_k7q2 (K q M : ℕ) (hq : 1 ≤ q) (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h)
    (hM : ∀ k ∈ Icc 1 K, Nat.lcm k q ≤ M) :
    (∑ k ∈ Icc 1 K, f (Nat.lcm k q)) ≤
      (q.divisors.card : ℝ) * ∑ h ∈ Icc 1 M, f h := by
  rw [sum_lcm_eq_k7q2 K q M hq f hM, mul_sum]
  apply sum_le_sum
  intro h hh
  apply mul_le_mul_of_nonneg_right _ (hf h)
  exact_mod_cast fiberCount_le_divisors_k7q2 K q h hq

/-- Halupczok page 9, transfer a positive reciprocal lcm average to an ordinary discrepancy sum. -/
theorem weighted_lcm_sum_le_k7q2 (K R M : ℕ) (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h)
    (hM : ∀ q ∈ Icc 1 R, ∀ k ∈ Icc 1 K, Nat.lcm k q ≤ M) :
    (∑ q ∈ Icc 1 R, ∑ k ∈ Icc 1 K, f (Nat.lcm k q) / q) ≤
      Hn R ^ 2 * ∑ h ∈ Icc 1 M, f h := by
  calc
    _ = ∑ q ∈ Icc 1 R, ∑ h ∈ Icc 1 M, ((((Icc 1 K).filter (fun k => Nat.lcm k q = h)).card) : ℝ) * f h / q := by
      apply sum_congr rfl
      intro q hq
      rw [← sum_div, sum_lcm_eq_k7q2 K q M (mem_Icc.mp hq).1 f (hM q hq), sum_div]
    _ = ∑ h ∈ Icc 1 M, (∑ q ∈ Icc 1 R, ((((Icc 1 K).filter (fun k => Nat.lcm k q = h)).card) : ℝ) / q) * f h := by
      rw [sum_comm]
      apply sum_congr rfl
      intro h hh
      rw [sum_mul]
      apply sum_congr rfl
      intro q hq
      ring
    _ ≤ ∑ h ∈ Icc 1 M, Hn R ^ 2 * f h := by
      apply sum_le_sum
      intro h hh
      exact mul_le_mul_of_nonneg_right (linear_fiber_weight_k7q2 K R h) (hf h)
    _ = _ := by rw [mul_sum]

/-- Halupczok pages 9 to 11, the rth divisor ratio moment has a sufficient harmonic bound. -/
theorem divisor_ratio_moment_le_k7q2 (r R : ℕ) (hr : 1 ≤ r) :
    (∑ q ∈ Icc 1 R, (q.divisors.card : ℝ) ^ r / (q : ℝ) ^ r) ≤ Hn R ^ (2 ^ r) := by
  refine (sum_le_sum fun q hq => ?_).trans (LeanLab.Tolev2009.CoefficientMoment314.reciprocal_moment r R)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
  have hq0 : (0 : ℝ) < q := by linarith
  have hden : (q : ℝ) ≤ (q : ℝ) ^ r := by
    simpa only [pow_one] using pow_le_pow_right₀ hq1 hr
  exact div_le_div_of_nonneg_left (by positivity) hq0 hden

/-- Halupczok pages 9 to 11, all positive discrepancy product averages reduce to one ordinary mean.
The r progression ranges can differ, and the common denominator is retained. -/
theorem lcm_product_sum_le_k7q2 (r R M : ℕ) (K : Fin r → ℕ) (hr : 1 ≤ r)
    (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h)
    (hM : ∀ q ∈ Icc 1 R, ∀ i : Fin r, ∀ k ∈ Icc 1 (K i), Nat.lcm k q ≤ M) :
    (∑ q ∈ Icc 1 R, (∏ i : Fin r, ∑ k ∈ Icc 1 (K i), f (Nat.lcm k q)) /
      (q : ℝ) ^ r) ≤ Hn R ^ (2 ^ r) * (∑ h ∈ Icc 1 M, f h) ^ r := by
  have hF : 0 ≤ ∑ h ∈ Icc 1 M, f h := sum_nonneg fun h hh => hf h
  calc
    _ ≤ ∑ q ∈ Icc 1 R, ((q.divisors.card : ℝ) ^ r *
        (∑ h ∈ Icc 1 M, f h) ^ r) / (q : ℝ) ^ r := by
      apply sum_le_sum
      intro q hq
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ∏ _i : Fin r, (q.divisors.card : ℝ) * ∑ h ∈ Icc 1 M, f h := by
          apply prod_le_prod₀
          · intro i _; exact sum_nonneg fun k hk => hf _
          · intro i _; exact sum_lcm_le_k7q2 (K i) q M (mem_Icc.mp hq).1 f hf (hM q hq i)
        _ = _ := by simp [mul_pow]
    _ = (∑ q ∈ Icc 1 R, (q.divisors.card : ℝ) ^ r / (q : ℝ) ^ r) *
        (∑ h ∈ Icc 1 M, f h) ^ r := by
      rw [sum_mul]
      apply sum_congr rfl
      intro q hq
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (divisor_ratio_moment_le_k7q2 r R hr) (pow_nonneg hF r)

end K7q2Proof.LcmMultiplicity346

-- copied from Level346.lean with namespace K7q2Proof.Level346
/-
AI wrote this Lean code. Codex task346.
Binary Goldbach is open.
Source: Tolev 2009 page 3 cutoffs and Halupczok 2008 pages 6 and 9 to 11.
This comparison uses the exposed theta level at discrepancy exponent one hundred A.
-/

open Finset Real
namespace K7q2Proof.Level346
open LeanLab.Tolev2009 LeanLab.Tolev2009.Faithful

/-- Halupczok pages 6 and 9, the 2009 lcm product range fits the explicit theta level. -/
theorem lcm_below_theta_level_k7q2 (A : ℝ) (N k q : ℕ)
    (hA : 10 ^ 4 ≤ A) (hL : 1 ≤ Real.log N)
    (hk : (k : ℝ) ≤ Real.sqrt N * Real.log N ^ (-(10 ^ 4 * A)))
    (hq : (q : ℝ) ≤ Qof A N) :
    Nat.lcm k q ≤ ⌊Real.sqrt N / Real.log N ^ (4 * (100 * A) + 15)⌋₊ := by
  have hL0 : 0 < Real.log N := by linarith
  apply Nat.le_floor
  calc
    (Nat.lcm k q : ℝ) ≤ (k : ℝ) * q := by
      by_cases hk0 : k = 0
      · simp [hk0]
      by_cases hq0 : q = 0
      · simp [hq0]
      exact_mod_cast Nat.le_of_dvd (by positivity : 0 < k * q) (Nat.lcm_dvd_mul k q)
    _ ≤ (Real.sqrt N * Real.log N ^ (-(10 ^ 4 * A))) * Qof A N :=
      mul_le_mul hk hq (Nat.cast_nonneg _) (by positivity)
    _ = Real.sqrt N * Real.log N ^ (-(10 ^ 4 * A) + 20 * A) := by
      unfold Qof
      rw [mul_assoc, ← Real.rpow_add hL0]
    _ ≤ Real.sqrt N * Real.log N ^ (-(4 * (100 * A) + 15)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    _ = Real.sqrt N / Real.log N ^ (4 * (100 * A) + 15) := by
      rw [Real.rpow_neg hL0.le, div_eq_mul_inv]

/-- Tolev page 3, the third cutoff is at most the first cutoff under the printed large N regime. -/
theorem third_cutoff_le_first_k7q2 (B : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    LeanLab.Tolev2009.Dyadic.cutoff3 B N ≤ LeanLab.Tolev2009.Dyadic.cutoff B N := by
  unfold LeanLab.Tolev2009.Dyadic.cutoff3 LeanLab.Tolev2009.Dyadic.cutoff
  apply Nat.floor_le_floor
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hN)) _)
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)

/-- Tolev page 3, every natural major arc denominator and first cutoff modulus lies in that theta range. -/
theorem first_cutoff_lcm_k7q2 (A : ℝ) (N k q : ℕ) (hA : 10 ^ 4 ≤ A)
    (hL : 1 ≤ Real.log N) (hk : k ≤ LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N)
    (hq : q ≤ ⌊Qof A N⌋₊) :
    Nat.lcm k q ≤ ⌊Real.sqrt N / Real.log N ^ (4 * (100 * A) + 15)⌋₊ := by
  apply lcm_below_theta_level_k7q2 A N k q hA hL
  · exact (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
  · exact (Nat.cast_le.mpr hq).trans (Nat.floor_le (Real.rpow_nonneg (by linarith : 0 ≤ Real.log N) _))

/-- Tolev page 3, the same theta range contains the fixed third modulus lcm. -/
theorem third_cutoff_lcm_k7q2 (A : ℝ) (N k q : ℕ) (hA : 10 ^ 4 ≤ A)
    (hN : 1 ≤ N) (hL : 1 ≤ Real.log N) (hk : k ≤ LeanLab.Tolev2009.Dyadic.cutoff3 (10 ^ 4 * A) N)
    (hq : q ≤ ⌊Qof A N⌋₊) :
    Nat.lcm k q ≤ ⌊Real.sqrt N / Real.log N ^ (4 * (100 * A) + 15)⌋₊ := by
  exact first_cutoff_lcm_k7q2 A N k q hA hL (hk.trans (third_cutoff_le_first_k7q2 _ N hN)) hq

end K7q2Proof.Level346

-- copied from LcmAverage346.lean with namespace K7q2Proof.LcmAverage346
/-
AI wrote this Lean code. Codex task346.
Binary Goldbach is open.
Source: Halupczok 2008 pages 6 and 9 to 11, discrepancy product averages.
The fixed 2009 modulus ranges are below the proved theta level.
-/

open Finset Real
namespace K7q2Proof.LcmAverage346
open LeanLab.HeathBrown1985
open LeanLab.Tolev2009 LeanLab.Tolev2009.Faithful
open K7q2Proof.LcmMultiplicity346 K7q2Proof.Discrepancy346
open K7q2Proof.Level346

/-- Halupczok page 9, the one discrepancy reciprocal lcm mean at the fixed 2009 cutoff. -/
theorem linear_lcm_average_k7q2 (A : ℝ) (hA : 10 ^ 4 ≤ A) :
    ∃ C : ℝ, ∀ N : ℕ, 3 ≤ N → 1 ≤ Real.log N → ∀ K : ℕ,
      K ≤ LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N →
        (∑ q ∈ Icc 1 ⌊Qof A N⌋₊, ∑ k ∈ Icc 1 K, (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0)) / q) ≤
          C * Hn ⌊Qof A N⌋₊ ^ 2 * N / Real.log N ^ (100 * A) := by
  obtain ⟨C, hC⟩ := thetaError_mean_k7q2 (100 * A) (by linarith)
  refine ⟨C, fun N hN hL K hK => ?_⟩
  have hr := weighted_lcm_sum_le_k7q2 K ⌊Qof A N⌋₊
    ⌊Real.sqrt N / Real.log N ^ (4 * (100 * A) + 15)⌋₊
    (((fun (q : ℕ) => ((range (N + 1)).product (range (q + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 q then |thetaN z.1 q z.2 - (z.1 : ℝ) / q.totient| else 0)))) (thetaError_nonneg_k7q2 N) (by
      intro q hq k hk
      exact first_cutoff_lcm_k7q2 A N k q hA hL ((mem_Icc.mp hk).2.trans hK) (mem_Icc.mp hq).2)
  refine hr.trans ?_
  calc
    _ ≤ Hn ⌊Qof A N⌋₊ ^ 2 * (C * N / Real.log N ^ (100 * A)) :=
      mul_le_mul_of_nonneg_left (hC N (by omega)) (sq_nonneg _)
    _ = _ := by ring

/-- Halupczok pages 9 to 11, all positive degree lcm discrepancy products at the 2009 cutoff.
This contains no rational prime phase or arc integral. -/
theorem product_lcm_average_k7q2 (A : ℝ) (hA : 10 ^ 4 ≤ A) :
    ∃ C : ℝ, ∀ N : ℕ, 3 ≤ N → 1 ≤ Real.log N → ∀ r : ℕ, 1 ≤ r →
      ∀ K : Fin r → ℕ, (∀ i, K i ≤ LeanLab.Tolev2009.Dyadic.cutoff (10 ^ 4 * A) N) →
        (∑ q ∈ Icc 1 ⌊Qof A N⌋₊,
          (∏ i : Fin r, ∑ k ∈ Icc 1 (K i), (((range (N + 1)).product (range ((Nat.lcm k q) + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 (Nat.lcm k q) then |thetaN z.1 (Nat.lcm k q) z.2 - (z.1 : ℝ) / (Nat.lcm k q).totient| else 0))) / (q : ℝ) ^ r) ≤
          Hn ⌊Qof A N⌋₊ ^ (2 ^ r) * (C * N / Real.log N ^ (100 * A)) ^ r := by
  obtain ⟨C, hC⟩ := thetaError_mean_k7q2 (100 * A) (by linarith)
  refine ⟨C, fun N hN hL r hr K hK => ?_⟩
  have hs := lcm_product_sum_le_k7q2 r ⌊Qof A N⌋₊
    ⌊Real.sqrt N / Real.log N ^ (4 * (100 * A) + 15)⌋₊ K hr
    (((fun (q : ℕ) => ((range (N + 1)).product (range (q + 1))).sup' (by simp)
    (fun z => if Nat.Coprime z.2 q then |thetaN z.1 q z.2 - (z.1 : ℝ) / q.totient| else 0)))) (thetaError_nonneg_k7q2 N) (by
      intro q hq i k hk
      exact first_cutoff_lcm_k7q2 A N k q hA hL ((mem_Icc.mp hk).2.trans (hK i)) (mem_Icc.mp hq).2)
  refine hs.trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Hn_nonneg _) _)
  exact pow_le_pow_left₀ (sum_nonneg fun h hh => thetaError_nonneg_k7q2 N h) (hC N (by omega)) r

end K7q2Proof.LcmAverage346