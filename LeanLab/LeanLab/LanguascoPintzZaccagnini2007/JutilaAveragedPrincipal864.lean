import LeanLab.LanguascoPintzZaccagnini2007.JutilaHarmonicUpper864
import LeanLab.LanguascoPintzZaccagnini2007.JutilaResidueAverage864

namespace LeanLab.LPZ2007

open Complex Finset MeasureTheory
open scoped ComplexConjugate

noncomputable section

/-- The total averaged principal residue norm in Jutila pages 53 and 54.
The labels identify primitive characters. The arithmetic factor cancels
the two character weights. Spacing supplies the second logarithm.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_averaged_principal_total864 :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι τ : Type} [DecidableEq ι] [DecidableEq τ]
      (Z : Finset ι) (label : ι → τ) (q : τ → ℕ) (s : ι → ℂ)
      (D R κ H a b u v : ℝ), 4 ≤ D → R ≤ D → 0 < κ → 0 ≤ H → 0 ≤ a → b ≤ u →
      κ * Real.log D ≤ b - a → κ * Real.log D ≤ v - u → v - a ≤ H * Real.log D →
      (∀ j ∈ Z, 1 ≤ q (label j) ∧ (q (label j) : ℝ) ≤ D) →
      (∀ j ∈ Z, 0 ≤ (s j).re ∧ (s j).re ≤ 1 / 4) →
      (∀ j ∈ Z, ∀ k ∈ Z, j ≠ k → label j = label k →
        1 / Real.log D ≤ |(s j).im - (s k).im|) →
      let A (m : ℕ) := (range (⌊R⌋₊ + 1)).filter (fun r => r.Coprime m ∧ Squarefree r)
      let W (m : ℕ) := ((m : ℝ) / Nat.totient m) ^ 2 * ((Nat.totient m : ℝ) / m) *
        (∑ r ∈ A m, ∑ r' ∈ A m,
          (∑ d ∈ (r * r').divisors, jutH1129 (fun p => 1 - (p : ℝ)) r r' d / d) /
            ((r : ℝ) * r'))
      let J (z : ℂ) := if z = 0 then (↑((u + v - a - b) / 2) : ℂ)
        else Gamma (-z) *
          ((∫ x : ℝ in u..v, Complex.exp ((-z) * x)) / (↑(v - u) : ℂ) -
            (∫ x : ℝ in a..b, Complex.exp ((-z) * x)) / (↑(b - a) : ℂ))
      (∑ j ∈ Z, ∑ k ∈ Z.filter (fun k => label k = label j),
        W (q (label j)) * ‖J (s j + conj (s k))‖) ≤
        C * (H + κ⁻¹) * (Z.card : ℝ) * Real.log D ^ 2 := by
  obtain ⟨K, hK, hrow⟩ := jutila_residue_row_log864
  refine ⟨2 * Real.exp 2 * K, by positivity, ?_⟩
  intro ι τ _ _ Z label q s D R κ H a b u v hD hR hκ hH ha hbu hba hvu hspan hq hs hspace A W J
  have hD₁ : 1 < D := by linarith
  have hlog := Real.log_pos hD₁
  have hA (m r : ℕ) (hr : r ∈ A m) : r ≤ ⌊R⌋₊ ∧ Squarefree r ∧ r.Coprime m := by
    obtain ⟨hr, hq, hf⟩ := mem_filter.mp hr
    exact ⟨Nat.lt_succ_iff.mp (mem_range.mp hr), hf, hq⟩
  have hRow (j : ι) (hj : j ∈ Z) :
      (∑ k ∈ Z.filter (fun k => label k = label j), W (q (label j)) * ‖J (s j + conj (s k))‖) ≤
        (2 * Real.exp 2 * K) * (H + κ⁻¹) * Real.log D ^ 2 := by
    let Zj := Z.filter (fun k => label k = label j)
    let sj (k : ι) := s j + conj (s k)
    have hjj : j ∈ Zj := mem_filter.mpr ⟨hj, rfl⟩
    have hre (k : ι) (hk : k ∈ Zj) : 0 ≤ (sj k).re ∧ (sj k).re ≤ 1 / 2 := by
      rw [show (sj k).re = (s j).re + (s k).re by simp [sj]]
      have hs' := hs k (mem_filter.mp hk).1
      constructor <;> linarith [(hs j hj).1, (hs j hj).2, hs'.1, hs'.2]
    have him (k : ι) : (sj k).im = (s j).im - (s k).im := by simp [sj, sub_eq_add_neg]
    have hsep (k : ι) (hk : k ∈ Zj) (hne : k ≠ j) :
        1 / Real.log D ≤ |(sj k).im| := by
      rw [him]
      exact hspace j hj k (mem_filter.mp hk).1 hne.symm (mem_filter.mp hk).2.symm
    have hpair (k : ι) (hk : k ∈ Zj) (l : ι) (hl : l ∈ Zj) (hne : k ≠ l) :
        1 / Real.log D ≤ |(sj k).im - (sj l).im| := by
      rw [him k, him l, show (s j).im - (s k).im - ((s j).im - (s l).im) = (s l).im - (s k).im by ring]
      exact hspace l (mem_filter.mp hl).1 k (mem_filter.mp hk).1 hne.symm
        ((mem_filter.mp hl).2.trans (mem_filter.mp hk).2.symm)
    have hsum : (∑ k ∈ Zj, ‖J (sj k)‖) ≤ K * (H + κ⁻¹) * Real.log D :=
      hrow Zj j sj D κ H a b u v hD₁ hκ hH ha hbu hba hvu hspan hjj hre hsep hpair
    have hw : W (q (label j)) ≤ 2 * Real.exp 2 * Real.log D :=
      jutila_principal_residue_weight864 D R hD hR _ (hq j hj).1 (hq j hj).2 _ (hA _)
    change (∑ k ∈ Zj, W (q (label j)) * ‖J (sj k)‖) ≤ _
    calc
      _ ≤ ∑ k ∈ Zj, (2 * Real.exp 2 * Real.log D) * ‖J (sj k)‖ :=
        sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ ≤ (2 * Real.exp 2 * Real.log D) * (K * (H + κ⁻¹) * Real.log D) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ _j ∈ Z, (2 * Real.exp 2 * K) * (H + κ⁻¹) * Real.log D ^ 2 :=
      sum_le_sum hRow
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_averaged_principal_total864
