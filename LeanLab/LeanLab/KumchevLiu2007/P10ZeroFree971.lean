import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Kumchev and Liu, arXiv 0801.0130, pages 5 and 15, hypothesis A2.2.
Liu and Zhan, Archiv der Mathematik 69, 1997, pages 388 and 389, Lemma 5.1.
The Dirichlet L-function inputs are stated as explicit hypotheses.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Port971

open Filter

local notation "hybridDenom" =>
  (fun (q : ℕ) (T : ℝ) =>
    Real.log T ^ (2 / 3 : ℝ) * Real.log (Real.log T) ^ (1 / 3 : ℝ) + Real.log (q : ℝ))

/-- The P10 logarithmic gap, CONDITIONAL on the hybrid region and the
Siegel bound of AnalyticNumberTheory-Lean at commit ee0c5f6. -/
theorem zero_free_log_power_of_library
    (hRegion : ∃ a : ℝ, 0 < a ∧ ∀ {q : ℕ} [NeZero q]
      (χ : DirichletCharacter ℂ q) (s : ℂ),
      (χ ≠ 1 ∨ s ≠ 1) → 1 - a / hybridDenom q (|s.im| + 10) ≤ s.re →
      χ.LFunction s = 0 →
        (∀ n : ZMod q, (χ n).im = 0) ∧ χ ≠ 1 ∧ s.im = 0 ∧ s.re < 1 ∧
          analyticOrderNatAt χ.LFunction s = 1 ∧
          ∀ β : ℝ, 1 - a / hybridDenom q 10 ≤ β →
            χ.LFunction (β : ℂ) = 0 → β = s.re)
    (hSiegel : ∀ δ : ℝ, 0 < δ → ∃ b : ℝ, 0 < b ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q →
      ∀ {χ : DirichletCharacter ℂ q}, (∀ n : ZMod q, (χ n).im = 0) → χ ≠ 1 →
      ∀ β : ℝ, χ.LFunction (β : ℂ) = 0 → β ≤ 1 - b * (q : ℝ) ^ (-δ))
    (B : ℝ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop, ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log y ^ (B + 1) → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ y →
        ρ.re ≤ 1 - c / Real.log y ^ (3 / 4 : ℝ) := by
  obtain ⟨a, ha, hregion⟩ := hRegion
  have hB1 : 0 < B + 1 := by linarith
  let δ : ℝ := (3 / 4) / (B + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨b, hb, hsiegel⟩ := hSiegel δ hδ
  let K : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) + δ⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  let c : ℝ := min (a / K) b
  refine ⟨c, lt_min (div_pos ha hK) hb, ?_⟩
  filter_upwards [eventually_ge_atTop (10 : ℝ)] with y hy
  intro q _ hq χ _ ρ hzero _ hβ ht
  let U := Real.log y ^ (3 / 4 : ℝ)
  have hy0 : 0 < y := by linarith
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hU : 0 < U := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hqδ : (q : ℝ) ^ δ ≤ U := by
    have h := Real.rpow_le_rpow hq0.le hq hδ.le
    rw [← Real.rpow_mul hlogy, show (B + 1) * δ = (3 / 4 : ℝ) by
      dsimp [δ]
      field_simp [hB1.ne']] at h
    exact h
  have hlogq : Real.log (q : ℝ) ≤ δ⁻¹ * U := by
    calc
      _ ≤ (q : ℝ) ^ δ / δ := Real.log_le_rpow_div hq0.le hδ
      _ ≤ U / δ := div_le_div_of_nonneg_right hqδ hδ.le
      _ = δ⁻¹ * U := by rw [div_eq_mul_inv, mul_comm]
  let L := Real.log (|ρ.im| + 10)
  have hT : (10 : ℝ) ≤ |ρ.im| + 10 := by linarith [abs_nonneg ρ.im]
  have hL1 : 1 < L := by
    have he : Real.exp 1 < 10 := by linarith [Real.exp_one_lt_d9]
    exact ((Real.lt_log_iff_exp_lt (by linarith)).mpr (he.trans_le hT))
  have hL : 0 < L := zero_lt_one.trans hL1
  have hL_le : L ≤ 2 * Real.log y := by
    calc
      L ≤ Real.log (y ^ (2 : ℕ)) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log y := by rw [Real.log_pow]; norm_num
  have hlogL : Real.log L ^ (1 / 3 : ℝ) ≤ (4 : ℝ) ^ (1 / 3 : ℝ) * L ^ (1 / 12 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.log_nonneg hL1.le)
      (Real.log_le_rpow_div hL.le (by norm_num : 0 < (1 / 4 : ℝ)))
      (by norm_num : 0 ≤ (1 / 3 : ℝ))
    rw [show L ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * L ^ (1 / 4 : ℝ) by ring,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le] at h
    norm_num at h
    exact h
  have hheight : L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ) ≤
      ((4 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)) * U := by
    calc
      _ ≤ L ^ (2 / 3 : ℝ) * ((4 : ℝ) ^ (1 / 3 : ℝ) * L ^ (1 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogL (Real.rpow_nonneg hL.le _)
      _ = (4 : ℝ) ^ (1 / 3 : ℝ) * L ^ (3 / 4 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hL]
        norm_num
      _ ≤ (4 : ℝ) ^ (1 / 3 : ℝ) * (2 * Real.log y) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hL_le (by norm_num)) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num) hlogy, mul_assoc]
  let D := hybridDenom q (|ρ.im| + 10)
  have hD : 0 < D :=
    add_pos_of_pos_of_nonneg
      (mul_pos (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos (Real.log_pos hL1) _))
      (Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast NeZero.pos q))
  have hD_le : D ≤ K * U := by
    change L ^ (2 / 3 : ℝ) * Real.log L ^ (1 / 3 : ℝ) + Real.log (q : ℝ) ≤ K * U
    rw [show K * U =
        ((4 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ)) * U + δ⁻¹ * U
        by dsimp [K]; rw [add_mul]]
    exact add_le_add hheight hlogq
  by_contra! hgap
  have hcRegion : c / U ≤ a / D := by
    calc
      _ ≤ (a / K) / U := div_le_div_of_nonneg_right (min_le_left _ _) hU.le
      _ = a / (K * U) := div_div _ _ _
      _ ≤ _ := div_le_div_of_nonneg_left ha.le hD hD_le
  have hρ1 : ρ ≠ 1 := by
    intro h
    simp [h] at hβ
  obtain ⟨hreal, hnonprincipal, him, _, _, _⟩ :=
    hregion χ ρ (Or.inr hρ1) (by linarith only [hgap, hcRegion]) hzero
  by_cases hq1 : q = 1
  · exact hnonprincipal (DirichletCharacter.level_one' χ hq1)
  have hq2 : 2 ≤ q := by have := NeZero.pos q; omega
  have hcast : (ρ.re : ℂ) = ρ := by
    exact Complex.ext (by simp) (by simp [him])
  have hbGap := hsiegel hq2 hreal hnonprincipal ρ.re (hcast ▸ hzero)
  have hcSiegel : c / U ≤ b * (q : ℝ) ^ (-δ) := by
    calc
      _ ≤ b / U := div_le_div_of_nonneg_right (min_le_right _ _) hU.le
      _ ≤ b / (q : ℝ) ^ δ :=
        div_le_div_of_nonneg_left hb.le (Real.rpow_pos_of_pos hq0 _) hqδ
      _ = _ := by rw [Real.rpow_neg hq0.le, div_eq_mul_inv]
  linarith only [hgap, hbGap, hcSiegel]

/-- LEAF: CITED. AnalyticNumberTheory-Lean authors, commit ee0c5f6,
Apache License 2.0. The declaration is at line 35 of HybridZeroFreeRegion.lean.
For an explicit region at high heights see Tanmay Khale, An Explicit Vinogradov-Korobov Zero-Free
Region for Dirichlet L-Functions, Quarterly Journal of Mathematics 75,
2024, pages 299 to 332, Theorem 1.1, DOI 10.1093/qmath/haae010.
The library statement includes the low heights and the possible exception.
https://github.com/lixiang90/AnalyticNumberTheory-Lean/blob/ee0c5f6/AnalyticNumberTheory/DirichletLFunctions/HybridZeroFreeRegion.lean#L35 -/
theorem leaf_hybrid_zero_free_region :
    ∃ a : ℝ, 0 < a ∧ ∀ {q : ℕ} [NeZero q]
      (χ : DirichletCharacter ℂ q) (s : ℂ),
      (χ ≠ 1 ∨ s ≠ 1) → 1 - a / hybridDenom q (|s.im| + 10) ≤ s.re →
      χ.LFunction s = 0 →
        (∀ n : ZMod q, (χ n).im = 0) ∧ χ ≠ 1 ∧ s.im = 0 ∧ s.re < 1 ∧
          analyticOrderNatAt χ.LFunction s = 1 ∧
          ∀ β : ℝ, 1 - a / hybridDenom q 10 ≤ β →
            χ.LFunction (β : ℂ) = 0 → β = s.re := by
  sorry

/-- LEAF: CITED. AnalyticNumberTheory-Lean authors, commit ee0c5f6,
Apache License 2.0. The declaration is at line 5383 of ZeroFreeRegion.lean.
Harold Davenport, Multiplicative Number Theory, second edition, chapter 21,
page 126, displays 1 and 4, gives the bound at one and its zero-free form.
https://github.com/lixiang90/AnalyticNumberTheory-Lean/blob/ee0c5f6/AnalyticNumberTheory/DirichletLFunctions/ZeroFreeRegion.lean#L5383 -/
theorem leaf_siegel_zero_bound :
    ∀ δ : ℝ, 0 < δ → ∃ b : ℝ, 0 < b ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q →
      ∀ {χ : DirichletCharacter ℂ q}, (∀ n : ZMod q, (χ n).im = 0) → χ ≠ 1 →
      ∀ β : ℝ, χ.LFunction (β : ℂ) = 0 → β ≤ 1 - b * (q : ℝ) ^ (-δ) := by
  sorry

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Port971
