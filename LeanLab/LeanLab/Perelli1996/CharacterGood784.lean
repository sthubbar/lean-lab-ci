import LeanLab.Perelli1996.Char1122
import LeanLab.HelfgottMajor.ZeroCount1623
import LeanLab.BhowmikGrimmelt2026.RouteReflect508

/-!
Perelli 1996 page 484 equation 18 and page 485 equation 25.
The good characters and their finite strip zero families under reflection.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.CharacterGood784

open LeanLab.Perelli1996.Char1122
open scoped ComplexConjugate

/-- Page 484 equation 18. The good rectangle is invariant under conjugation
of the complex variable and inversion of the character. -/
theorem goodCharacter_inv_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B ε N : ℝ) :
    goodCharacter B ε N χ⁻¹ ↔ goodCharacter B ε N χ := by
  have hinv (ψ : DirichletCharacter ℂ q) (hψ : goodCharacter B ε N ψ) :
      goodCharacter B ε N ψ⁻¹ := by
    intro s hs hlo hhi him hz
    have hs' : conj s ≠ 1 := by
      intro he
      apply hs
      simpa using congrArg conj he
    have h := LeanLab.HelfgottMajor.ZeroCount1623.LFunction_inv_conj ψ hs'
    simp only [starRingEnd_self_apply] at h
    rw [hz] at h
    have hz' : ψ.LFunction (conj s) = 0 := by
      apply (starRingEnd ℂ).injective
      simpa using h.symm
    exact hψ (conj s) hs' (by simpa using hlo) (by simpa using hhi) (by simpa using him) hz'
  exact ⟨fun h => by simpa using hinv χ⁻¹ h, hinv χ⟩

example := goodCharacter_inv_iff (1 : DirichletCharacter ℂ 1) 1 1 3


/-- Page 485 equation 25, using Perelli and Pintz 1993 page 48 equation 22.
At a common truncation height the full finite families of zeros of the good
characters satisfy the reflection condition of the fixed window estimate. -/
theorem good_zero_family_reflect {q : ℕ} [NeZero q] (B ε N T : ℝ)
    (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ : ∀ χ ρ, ρ ∈ Z χ ↔ goodCharacter B ε N χ ∧ χ.LFunction ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| < T) :
    ∀ χ ρ, ρ ∈ Z χ → 1 - ρ ∈ Z χ⁻¹ := by
  intro χ ρ hρ
  obtain ⟨hg, hz, hβ, hβ', hγ⟩ := (hZ χ ρ).1 hρ
  apply (hZ χ⁻¹ (1 - ρ)).2
  refine ⟨(goodCharacter_inv_iff χ B ε N).2 hg,
    LeanLab.BhowmikGrimmelt2026.character_zero_reflection508 χ hz hβ hβ', ?_, ?_, ?_⟩
  · simp only [Complex.sub_re, Complex.one_re]
    linarith
  · simp only [Complex.sub_re, Complex.one_re]
    linarith
  · simpa using hγ

example := good_zero_family_reflect (q := 1) 1 1 3 0 (fun _ => ∅) (by simp)


/-- Pages 484 and 485 equations 18 and 25. The good zero gap at the full
scale gives a uniform zero gap on the dyadic interiors with comparable logs. -/
theorem good_zero_gap_on_dyadic_range {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {B ε N X : ℝ} (hB : 0 < B) (hε : 0 < ε) (hN : Real.exp 2 ≤ N)
    (hXl : N ^ (1 / 2 : ℝ) ≤ X) (hXu : X ≤ N ^ 2)
    (hg : goodCharacter B ε N χ) {ρ : ℂ} (hρ : χ.LFunction ρ = 0)
    (hRe : ρ.re < 1) (hIm : |ρ.im| ≤ N) :
    ρ.re < 1 - (5 / 2) * (B / ε) * (Real.log (Real.log X) / Real.log X) := by
  have hN0 := (Real.exp_pos 2).trans_le hN
  have hX0 := (Real.rpow_pos_of_pos hN0 (1 / 2 : ℝ)).trans_le hXl
  have hln : 2 ≤ Real.log N := by simpa using Real.log_le_log (Real.exp_pos 2) hN
  have hln0 : 0 < Real.log N := by linarith
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hN0 (1 / 2 : ℝ)) hXl
  have hu := Real.log_le_log hX0 hXu
  rw [Real.log_rpow hN0] at hl
  rw [Real.log_pow] at hu
  norm_num at hu
  have hLX : 1 ≤ Real.log X := by linarith
  have hlogL := Real.log_le_log (zero_lt_one.trans_le hLX) hu
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hln0.ne'] at hlogL
  have hll := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hln
  have hll0 : 0 ≤ Real.log (Real.log N) := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hratio : Real.log (Real.log X) / Real.log X ≤ 4 * (Real.log (Real.log N) / Real.log N) := by
    calc Real.log (Real.log X) / Real.log X ≤ (2 * Real.log (Real.log N)) / Real.log X :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (2 * Real.log (Real.log N)) / ((1 / 2) * Real.log N) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hl
      _ = _ := by ring
  have hgap : ρ.re < 1 - 10 * (B / ε) * Real.log (Real.log N) / Real.log N := by
    by_contra! h
    have hne : ρ ≠ 1 := by
      intro he
      simp [he] at hRe
    exact hg ρ hne h hRe.le hIm hρ
  have hscale := mul_le_mul_of_nonneg_left hratio (show 0 ≤ (5 / 2) * (B / ε) by positivity)
  rw [show (5 / 2) * (B / ε) * (4 * (Real.log (Real.log N) / Real.log N)) =
    10 * (B / ε) * Real.log (Real.log N) / Real.log N by ring] at hscale
  exact hgap.trans_le (sub_le_sub_left hscale 1)

example (hg : goodCharacter 1 1 (Real.exp 2) (1 : DirichletCharacter ℂ 1))
    (ρ : ℂ) (hz : (1 : DirichletCharacter ℂ 1).LFunction ρ = 0)
    (hRe : ρ.re < 1) (hIm : |ρ.im| ≤ Real.exp 2) :
    ρ.re < 1 - (5 / 2) * ((1 : ℝ) / 1) * (Real.log (Real.log (Real.exp 2)) / Real.log (Real.exp 2)) := by
  have h1 : 1 ≤ Real.exp 2 := by
    simp
  exact good_zero_gap_on_dyadic_range (by norm_num) (by norm_num) le_rfl (X := Real.exp 2)
    (by simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1))
    (le_self_pow₀ h1 (by decide)) hg hz hRe hIm

end LeanLab.Perelli1996.CharacterGood784
