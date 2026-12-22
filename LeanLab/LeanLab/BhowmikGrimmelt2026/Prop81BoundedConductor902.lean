/-
The bounded conductor range of the exceptional zero hypothesis on P0029 page 30.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Prop81BoundedRange897
import Mathlib.Order.Interval.Finset.Nat

namespace LeanLab.BhowmikGrimmelt2026

/-- For any finite conductor bound the exceptional zero hypothesis of the two
count leaves is empty once the scale is sufficiently large. The width remains
one half divided by the logarithm of the scale. -/
theorem no_exceptional_zero_bounded_conductor902 (Q : ℕ) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (δ : ℝ),
        r ≤ Q → 0 < δ → δ < (1 / 2) / Real.log X →
        χ.LFunction ((1 - δ : ℝ) : ℂ) ≠ 0 := by
  obtain ⟨h, hh, hnonzero⟩ := no_exceptional_zero_bounded_range897 2 Q (by positivity)
  let Y : ℝ := Real.exp (Real.log 2 / (2 * h))
  refine ⟨max 2 Y, le_max_left _ _, ?_⟩
  intro X hX r _ χ δ hr hδ hclose
  have hX₂ : (2 : ℝ) ≤ X := (le_max_left _ _).trans hX
  have hY : Y ≤ X := (le_max_right _ _).trans hX
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 / (2 * h) ≤ Real.log X := by
    rw [← Real.log_exp (Real.log 2 / (2 * h))]
    exact Real.log_le_log (Real.exp_pos _) hY
  have hwidth : (1 / 2) / Real.log X ≤ h / Real.log 2 := by
    rw [div_le_div_iff₀ hlogX hlog₂]
    have hmul := (div_le_iff₀ (show 0 < 2 * h by positivity)).mp hlog
    nlinarith only [hmul]
  have hrpow : (r : ℝ) ≤ (2 : ℝ) ^ (Q : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hr.trans Q.lt_two_pow_self.le
  exact hnonzero 2 le_rfl le_rfl r χ δ hrpow hδ (hclose.trans_le hwidth)

/-- For a fixed conductor bound, the zero condition confines the scale to a
bounded interval. Every filtered count in the Proposition 8.1 window then
has a uniform bound at any nonnegative exponent. -/
theorem exceptional_count_bounded_conductor902 (Q : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (δ : ℝ),
        r ≤ Q → 0 < δ → δ < (1 / 2) / Real.log X →
        χ.LFunction ((1 - δ : ℝ) : ℂ) = 0 →
        ∀ (p : ℕ → Prop) [DecidablePred p],
          ((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊).filter p).card ≤ C * X ^ a := by
  obtain ⟨X₀, hX₀, hfree⟩ := no_exceptional_zero_bounded_conductor902 Q
  have hX₀pos : 0 < X₀ := by linarith
  refine ⟨X₀, hX₀pos, ?_⟩
  intro X hX r _ χ δ hr hδ hclose hzero p _
  have hXX₀ : X < X₀ := lt_of_not_ge fun hge =>
    hfree X hge r χ δ hr hδ hclose hzero
  have hcard : (Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊).card ≤ ⌊X⌋₊ := by
    rw [Nat.card_Icc]
    have hc : 1 ≤ ⌈X / 2⌉₊ := Nat.ceil_pos.mpr (by linarith)
    omega
  calc
    (((Finset.Icc ⌈X / 2⌉₊ ⌊X⌋₊).filter p).card : ℝ) ≤ (⌊X⌋₊ : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans hcard)
    _ ≤ X := Nat.floor_le (by linarith)
    _ ≤ X₀ := hXX₀.le
    _ ≤ X₀ * X ^ a := le_mul_of_one_le_right hX₀pos.le (Real.one_le_rpow (by linarith) ha)

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.no_exceptional_zero_bounded_conductor902
#print axioms LeanLab.BhowmikGrimmelt2026.exceptional_count_bounded_conductor902
