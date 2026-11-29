import LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelectedDecisions

/-!
Brüdern and Perelli 1998, pages 358 and 363.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.PrimeProduct731

open Real Filter Topology
open Decomp559b (SelectedRealZero)
open DQLeafAbsentSelected (NoExceptionalReal)

/-- P0082 page 358 display 9. Restricting the real zero region keeps the
selected data if its zero is still in the smaller region. Otherwise the
smaller region contains no real zero of a primitive character. -/
theorem restrict_selected_zero731 {a b P : ℝ} {r : ℕ}
    (hP : 1 < P) (hab : b ≤ a) (hr : r ≠ 1) (hs : SelectedRealZero a P r) :
    NoExceptionalReal b P ∨
      ∃ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
        χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧ 0 < β ∧
          1 - b / Real.log P ≤ β ∧ β < 1 ∧ χ.LFunction β = 0 ∧ SelectedRealZero b P r := by
  rcases hs with ⟨rfl, _⟩ | ⟨hrz, χ, β, hpr, hsq, hne, hb0, hba, hb1, hz, huniq⟩
  · exact (hr rfl).elim
  have hregion : 1 - a / Real.log P ≤ 1 - b / Real.log P :=
    sub_le_sub_left (div_le_div_of_nonneg_right hab (Real.log_pos hP).le) _
  by_cases hb : 1 - b / Real.log P ≤ β
  · exact Or.inr ⟨hrz, χ, β, hpr, hsq, hne, hb0, hb, hb1, hz, Or.inr
      ⟨hrz, χ, β, hpr, hsq, hne, hb0, hb, hb1, hz, fun q hq ψ h1 hqP hprim σ hσ hσ1 hzero =>
        huniq q hq ψ h1 hqP hprim σ (hregion.trans hσ) hσ1 hzero⟩⟩
  · left
    intro q hq ψ h1 hqP hprim σ hσ hσ1 hzero
    have hσβ := (huniq q hq ψ h1 hqP hprim σ (hregion.trans hσ) hσ1 hzero).2.2
    exact hb (hσ.trans_eq hσβ)

/-- P0082 page 363 display 20. After fixing a positive delta the ordinary
truncation term of P0015 pages 363 and 365 has power saving X to minus
five delta relative to X. It fits any positive fraction of X eventually. -/
theorem ordinary_truncation_small731 {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hδ : 0 < δ) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 0 < X →
      C * (X ^ (1 + δ) / X ^ (6 * δ)) ≤ ε * X := by
  have hlim : Tendsto (fun X : ℝ => X ^ (-(5 * δ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hlim.eventually_lt_const (div_pos hε hC))
  refine ⟨X₀, fun X hX₀X hX => ?_⟩
  have heq : X ^ (1 + δ) / X ^ (6 * δ) = X * X ^ (-(5 * δ)) := by
    rw [← Real.rpow_sub hX, show 1 + δ - 6 * δ = 1 + -(5 * δ) by ring,
      Real.rpow_add hX, Real.rpow_one]
  have hsmall := (lt_div_iff₀ hC).mp (hX₀ X hX₀X)
  rw [heq]
  calc
    _ = (X ^ (-(5 * δ)) * C) * X := by ring
    _ ≤ ε * X := mul_le_mul_of_nonneg_right hsmall.le hX.le

end LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
