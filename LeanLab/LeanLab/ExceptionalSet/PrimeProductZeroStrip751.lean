import LeanLab.ExceptionalSet.UpJ200.Decomp559b
import LeanLab.Linnik.ExplicitFormula.Page

/-!
Gallagher 1970, page 336, display 26. Use the fixed zero-free strip and
simplicity of the selected zero in Brüdern and Perelli 1998, page 363, case ii b.
Sources https://doi.org/10.1007/BF01403187 and https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.PrimeProduct751

open Real Finset
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.Linnik.ExplicitFormula
open LeanLab.PNTPort.DirichletZF

/-- The selected primitive zero is simple in a sufficiently narrow strip. At
height `T ≥ P`, every other zero of a primitive character of conductor at most
`P` stays outside a fixed strip of width `b / log T`. Gallagher 1970, p. 336,
display 26, with the conductors restricted to those in the selection. -/
theorem selected_simple_and_strip :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      ∀ {P T : ℝ}, 2 ≤ P → P ≤ T →
      ∀ {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (β : ℝ),
        (r : ℝ) ≤ P → χ.IsPrimitive → r ≠ 1 → 1 - b / Real.log P ≤ β → β < 1 →
        χ.LFunction (β : ℂ) = 0 → SelectedRealZero b P r →
        mult χ (β : ℂ) = 1 ∧
          ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q),
            (q : ℝ) ≤ P → ψ.IsPrimitive →
            ∀ ρ : ℂ, ψ.LFunction ρ = 0 → |ρ.im| ≤ T → ρ.re < 1 →
              ¬ (q = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)) → ρ.re ≤ 1 - b / Real.log T := by
  obtain ⟨s, hs, hsimple⟩ := page_one_zero
  obtain ⟨z, hz, hzeta⟩ := page_zeta_box
  obtain ⟨K, hK, hlog⟩ := page_log_Bt_le
  obtain ⟨c, c', hc, _, hzf⟩ := zero_free_region_real
  refine ⟨min s (min z (c / K)), lt_min hs (lt_min hz (div_pos hc hK)), ?_⟩
  intro b hb hb₀ P T hP hPT r _ χ β hrP hχ hr1 hβ hβ1 hzero hsel
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hT := hP.trans hPT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hβne : (β : ℂ) ≠ 1 := by exact_mod_cast hβ1.ne
  have hs' : b / Real.log P ≤ s / Real.log P :=
    div_le_div_of_nonneg_right (hb₀.trans (min_le_left _ _)) hlogP.le
  have hone : mult χ (β : ℂ) ≤ 1 := by
    simpa using hsimple P hP r χ hχ hrP {(β : ℂ)} (by
      intro ρ hρ
      obtain rfl := mem_singleton.mp hρ
      exact ⟨hzero, by simp only [Complex.ofReal_re]; linarith,
        by simp only [Complex.ofReal_im, abs_zero]; linarith, hβne⟩)
  have hpos : 1 ≤ mult χ (β : ℂ) := by
    have hχ1 : χ ≠ 1 := by
      intro h
      rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hχ
      exact hr1 hχ.symm
    have hf : fShift χ 0 ((β : ℂ) - 3 / 2) = 0 := by
      simpa only [fShift, Complex.ofReal_zero, mul_zero, add_zero, sub_add_cancel] using hzero
    have hord := page_order_shift χ 0 (β : ℂ)
    simp only [Complex.ofReal_zero, mul_zero, add_zero] at hord
    rw [mult, ← hord]
    exact one_le_order hχ1 0 hf
  refine ⟨le_antisymm hone hpos, ?_⟩
  intro q _ ψ hqP hψ ρ hzρ hheight hρ1 hother
  by_cases hψone : ψ = 1
  · have hq1 : q = 1 := by
      rw [DirichletCharacter.isPrimitive_def, hψone, DirichletCharacter.conductor_one] at hψ
      exact hψ.symm
    subst q
    have hbz := hb₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hw := div_le_div_of_nonneg_right hbz hlogT.le
    rw [DirichletCharacter.LFunction_modOne_eq] at hzρ
    by_contra! hnear
    exact hzeta hT ρ (by linarith) hheight hzρ
  · rcases (hzf q ψ hψone).1 ρ hzρ with hregion | ⟨_, _, _, him⟩
    · have hBt : 0 < Real.log (Bt q ρ.im) := by
        linarith [one_le_log_Bt (N := q) ρ.im]
      have hcomp := div_le_div_of_nonneg_left hc.le hBt (hlog hT (hqP.trans hPT) hheight)
      have hbc := hb₀.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hw := div_le_div_of_nonneg_right hbc hlogT.le
      rw [div_div] at hw
      linarith
    · by_contra! hnear
      have hwidth : b / Real.log T ≤ b / Real.log P :=
        div_le_div_of_nonneg_left hb.le hlogP (Real.log_le_log (by linarith) hPT)
      have hreal : (ρ.re : ℂ) = ρ := by
        apply Complex.ext <;> simp [him]
      have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      have hrpos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
      rcases hsel with ⟨rfl, _⟩ | ⟨hrz, ξ, σ, _, _, _, _, _, _, _, huniq⟩
      · exact hr1 rfl
      have hχ' := huniq r inferInstance χ hrpos hrP hχ β hβ hβ1 hzero
      have hψ' := huniq q inferInstance ψ hq1 hqP hψ ρ.re (by linarith) hρ1 (hreal ▸ hzρ)
      exact hother ⟨hψ'.1, hψ'.2.1.trans hχ'.2.1.symm,
        hreal.symm.trans (congrArg Complex.ofReal (hψ'.2.2.trans hχ'.2.2.symm))⟩

end LeanLab.ExceptionalSet.PrimeProduct751
