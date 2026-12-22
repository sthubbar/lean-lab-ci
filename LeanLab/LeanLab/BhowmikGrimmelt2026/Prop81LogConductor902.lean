/-
The exceptional zero range of P0029 page 30 for logarithmically growing conductors.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Prop81BoundedConductor902
import LeanLab.PNTPort.DirichletZF.Siegel

namespace LeanLab.BhowmikGrimmelt2026

/-- Fix a positive exponent for a power of the logarithm of the scale.
Above an ineffective cutoff, a real primitive character of conductor at
most that power has no zero in the fixed width of the Proposition 8.1 split.
The proof uses the zero form of Siegel's theorem. -/
theorem no_exceptional_zero_log_power902 (B : ℝ) (hB : 0 < B) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (δ : ℝ),
        χ.IsPrimitive → (∀ a, (χ a).im = 0) → (r : ℝ) ≤ Real.log X ^ B →
        0 < δ → δ < (1 / 2) / Real.log X →
        χ.LFunction ((1 - δ : ℝ) : ℂ) ≠ 0 := by
  let η : ℝ := (1 / 2) / B
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨c, hc, hgap⟩ := LeanLab.PNTPort.DirichletZF.siegel_zero η hη
  obtain ⟨U, hU, hsmall⟩ := no_exceptional_zero_bounded_conductor902 7
  let V : ℝ := Real.exp ((c⁻¹ + 1) ^ 2)
  refine ⟨max U V, hU.trans (le_max_left _ _), ?_⟩
  intro X hX r _ χ δ hprim hreal hr hδ hclose hz
  have hUX : U ≤ X := (le_max_left _ _).trans hX
  by_cases hrsmall : r ≤ 7
  · exact hsmall X hUX r χ δ hrsmall hδ hclose hz
  have hr8 : 8 ≤ r := by omega
  have hχ : χ ≠ 1 := by
    rintro rfl
    change (1 : DirichletCharacter ℂ r).conductor = r at hprim
    rw [DirichletCharacter.conductor_one] at hprim
    omega
  have hχsq : χ ^ 2 = 1 := by
    rw [pow_two]
    apply MulChar.ext
    intro u
    rw [MulChar.mul_apply, MulChar.one_apply_coe]
    let z := χ (u : ZMod r)
    change z * z = 1
    have hconj : (starRingEnd ℂ) z = z := by
      apply Complex.ext <;> simp [z, hreal]
    calc
      z * z = z * (starRingEnd ℂ) z := congrArg (z * ·) hconj.symm
      _ = (Complex.normSq z : ℂ) := Complex.mul_conj z
      _ = 1 := by
        rw [Complex.normSq_eq_norm_sq, show ‖z‖ = 1 from DirichletCharacter.unit_norm_eq_one χ u]
        norm_num
  have hδgap : c * (r : ℝ) ^ (-η) ≤ δ := by
    linarith only [hgap r hr8 χ hχ hχsq (1 - δ) (by linarith) hz]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hδr : c ≤ δ * (r : ℝ) ^ η := by
    rw [Real.rpow_neg hrpos.le, ← div_eq_mul_inv] at hδgap
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hrpos η)).mp hδgap
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith [hU.trans hUX])
  have hpow : (r : ℝ) ^ η ≤ Real.sqrt (Real.log X) := by
    have hBη : B * η = 1 / 2 := by dsimp [η]; field_simp
    rw [Real.sqrt_eq_rpow, ← hBη, Real.rpow_mul hlogpos.le]
    exact Real.rpow_le_rpow hrpos.le hr hη.le
  have hlog : (c⁻¹ + 1) ^ 2 ≤ Real.log X := by
    rw [← Real.log_exp ((c⁻¹ + 1) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hX)
  have hcroot : 1 ≤ c * Real.sqrt (Real.log X) := calc
    1 = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
    _ ≤ c * Real.sqrt (Real.log X) := mul_le_mul_of_nonneg_left
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.le_sqrt_of_sq_le hlog)) hc.le
  have hproduct := mul_le_mul_of_nonneg_right
    (hδr.trans (mul_le_mul_of_nonneg_left hpow hδ.le)) (Real.sqrt_nonneg (Real.log X))
  rw [mul_assoc, Real.mul_self_sqrt hlogpos.le] at hproduct
  linarith [(lt_div_iff₀ hlogpos).mp hclose]

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.no_exceptional_zero_log_power902
