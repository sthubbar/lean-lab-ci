import LeanLab.KumchevLiu2007.P10Density916
import LeanLab.KumchevLiu2007.SPLIT_P10_vonMangoldt_energy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

/-- LEAF: MEDIUM. Ramachandra page 170 Remark 1 and Perelli page 485
display 21. Keep only the selected character and its nonnegative ordinates.
CONDITIONAL on the fixed modulus density estimate at delta equal to three. -/
theorem leaf_positive_density_projection956
    (hDensity : ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → (q : ℝ) ≤ T ^ (4 - (3 : ℝ)) →
      1 / 2 ≤ σ → σ ≤ 1 → ∀ W : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ W χ → χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∑ χ : DirichletCharacter ℂ q, ∑ ρ ∈ W χ, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
          C * ((q : ℝ) * T) ^ (12 * (1 - σ) / 5) * Real.log ((q : ℝ) * T) ^ (22 : ℕ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ∈ Set.Ioc (7 / 12 : ℝ) 1 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨C, hC, hBound⟩ := hDensity
  refine ⟨C, hC.le, ?_⟩
  intro q _ χ _ T hT hq Z hZ σ hσ
  let S := (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => 0 ≤ ρ.im)
  let W : DirichletCharacter ℂ q → Finset ℂ := fun ψ => if ψ = χ then S else ∅
  have hW : ∀ ψ ρ, ρ ∈ W ψ →
      ψ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T := by
    intro ψ ρ hρ
    by_cases hψ : ψ = χ
    · subst ψ
      have hρS : ρ ∈ S := by simpa [W] using hρ
      obtain ⟨hρZ, hρσ⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hρS).1
      obtain ⟨hzero, _, hre, him⟩ := (hZ ρ).mp hρZ
      exact ⟨hzero, hρσ, hre, him⟩
    · simp [W, hψ] at hρ
  have hq' : (q : ℝ) ≤ T ^ (4 - (3 : ℝ)) := by
    simpa only [show (4 : ℝ) - 3 = 1 by norm_num, Real.rpow_one] using hq
  have hb := hBound q T σ hT hq' (by linarith [hσ.1]) (by linarith [hσ.2]) W hW
  have hSingle : (∑ ψ : DirichletCharacter ℂ q, ∑ ρ ∈ W ψ,
      (analyticOrderNatAt ψ.LFunction ρ : ℝ)) = ∑ ρ ∈ S, (mult χ ρ : ℝ) := by
    rw [Finset.sum_eq_single χ]
    · simp [W, mult]
    · intro ψ _ hψ
      simp [W, hψ]
    · simp
  rw [hSingle, ← Real.rpow_ofNat (Real.log ((q : ℝ) * T)) 22,
    show 12 * (1 - σ) / 5 = (12 / 5) * (1 - σ) by ring] at hb
  exact hb.trans (le_of_eq (by ring))

/-- LEAF: EASY. Montgomery chapter 12 page 98 display 12.10 and Ramachandra
page 170 Remark 1. Above five sixths the Montgomery exponent is at most
the twelve-fifths gap power. The log power increase has a uniform cost. -/
theorem leaf_positive_high_budget956 {x σ C M : ℝ}
    (hx : 2 ≤ x) (hσ : σ ∈ Set.Icc (5 / 6 : ℝ) 1) (hC : 0 ≤ C)
    (hBound : M ≤ C * (Real.log x ^ (14 : ℝ) * x ^ (2 * (1 - σ) / σ))) :
    M ≤ (C * Real.log 2 ^ (14 - 22 : ℝ)) *
      (Real.log x ^ (22 : ℝ) * x ^ ((12 / 5) * (1 - σ))) := by
  have hx1 : 1 ≤ x := by linarith
  have hL : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hLogUpper : 0 ≤ Real.log 2 ^ (14 - 22 : ℝ) * Real.log x ^ (22 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _)
      (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hExp : 2 * (1 - σ) / σ ≤ (12 / 5) * (1 - σ) := by
    rw [div_le_iff₀ hσ0]
    nlinarith [mul_nonneg (sub_nonneg.mpr hσ.2)
      (show 0 ≤ (12 / 5) * σ - 2 by linarith [hσ.1])]
  have hPow := Real.rpow_le_rpow_of_exponent_le hx1 hExp
  have hLog := log_power_le_with_constant hL (by norm_num : (14 : ℝ) ≤ 22)
  refine hBound.trans ?_
  calc
    C * (Real.log x ^ (14 : ℝ) * x ^ (2 * (1 - σ) / σ)) ≤
        C * ((Real.log 2 ^ (14 - 22 : ℝ) * Real.log x ^ (22 : ℝ)) *
          x ^ ((12 / 5) * (1 - σ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hLog hPow (Real.rpow_nonneg (by linarith) _) hLogUpper) hC
    _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
