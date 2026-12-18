import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
The height and error comparison for the zero sum in Liu and Zhan 1997
Lemma 5.1, pages 388 and 389. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter

theorem square_window_explicit_height (B : ℝ) (hB : 0 < B) :
    ∀ᶠ Y : ℝ in atTop, 16 ≤ Y ∧ ∀ u q : ℝ,
      Y ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * Y / Real.log Y ^ (4 * B) →
      1 ≤ q → q ≤ Real.log Y ^ B →
      let T := (Y / u) * Real.log Y ^ (2 * B + 1)
      u ≤ Y / 4 ∧ 2 ≤ T ∧ T ≤ Real.sqrt Y / 2 ∧
      (q ^ 2 * T) ^ (12 / 5 : ℝ) ≤ Y ^ (49 / 50 : ℝ) ∧
      Y * (Real.sqrt Y * Real.log Y ^ 2 / T) ^ 2 = u ^ 2 * Real.log Y ^ (2 - 4 * B) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop (4 * B + 1)
    (by norm_num : (0 : ℝ) < 1 / 120)).bound one_pos
  have hLlim := (tendsto_rpow_atTop (by positivity : 0 < 4 * B)).comp Real.tendsto_log_atTop
  have hYlim := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 11 / 120)
  filter_upwards [hlog, hLlim.eventually_ge_atTop 12, hYlim.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop 6, eventually_ge_atTop (16 : ℝ)]
    with Y hlog hL12 hY2 hL6 hY
  refine ⟨hY, ?_⟩
  intro u q hu hU hq hQ T
  let L := Real.log Y
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hu0 : 0 < u := (Real.rpow_pos_of_pos hY0 _).trans_le hu
  have hP : 0 < L ^ (4 * B) := Real.rpow_pos_of_pos hL0 _
  have hT0 : 0 < T := by dsimp [T, L]; positivity
  have hu4 : u ≤ Y / 4 := hU.trans (by
    rw [div_le_div_iff₀ hP (by norm_num : (0 : ℝ) < 4)]
    change 12 ≤ L ^ (4 * B) at hL12
    nlinarith [mul_le_mul_of_nonneg_left hL12 hY0.le])
  have hT2 : 2 ≤ T := calc
    _ ≤ (Y / u) * L := by
      have hrat : 4 ≤ Y / u := by rw [le_div_iff₀ hu0]; linarith
      nlinarith [mul_le_mul hrat hL6 (by norm_num : (0 : ℝ) ≤ 6) (by positivity : 0 ≤ Y / u)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hlog' : L ^ (4 * B + 1) ≤ Y ^ (1 / 120 : ℝ) := by
    change ‖L ^ (4 * B + 1)‖ ≤ 1 * ‖Y ^ (1 / 120 : ℝ)‖ at hlog
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hY0.le _), one_mul] at hlog
    exact hlog
  have hratio : Y / u ≤ Y ^ (2 / 5 : ℝ) := calc
    _ ≤ Y / Y ^ (3 / 5 : ℝ) := div_le_div_of_nonneg_left hY0.le (by positivity) hu
    _ = Y ^ (1 : ℝ) / Y ^ (3 / 5 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hY0]; congr 1; norm_num
  have hQT : q ^ 2 * T ≤ Y ^ (49 / 120 : ℝ) := calc
    _ ≤ (L ^ B) ^ 2 * (Y ^ (2 / 5 : ℝ) * L ^ (2 * B + 1)) :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) hQ 2)
        (mul_le_mul_of_nonneg_right hratio (by positivity)) hT0.le (by positivity)
    _ = Y ^ (2 / 5 : ℝ) * L ^ (4 * B + 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hL0.le]
      rw [mul_left_comm, ← Real.rpow_add hL0]
      congr 2
      ring
    _ ≤ Y ^ (2 / 5 : ℝ) * Y ^ (1 / 120 : ℝ) := mul_le_mul_of_nonneg_left hlog' (by positivity)
    _ = _ := by rw [← Real.rpow_add hY0]; congr 1; norm_num
  have hThalf : T ≤ Real.sqrt Y / 2 := calc
    _ ≤ q ^ 2 * T := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ q ^ 2) hT0.le
    _ ≤ Y ^ (49 / 120 : ℝ) := hQT
    _ ≤ _ := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow]
      calc
        _ ≤ Y ^ (49 / 120 : ℝ) * Y ^ (11 / 120 : ℝ) :=
          mul_le_mul_of_nonneg_left hY2 (by positivity)
        _ = _ := by rw [← Real.rpow_add hY0]; congr 1; norm_num
  refine ⟨hu4, hT2, hThalf, ?_, ?_⟩
  · calc
      _ ≤ (Y ^ (49 / 120 : ℝ)) ^ (12 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hQT (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hY0.le]; congr 1; norm_num
  have hTpow : T ^ 2 = (Y / u) ^ 2 * L ^ (4 * B + 2) := by
    change ((Y / u) * L ^ (2 * B + 1)) ^ 2 = _
    rw [mul_pow, ← Real.rpow_two (L ^ (2 * B + 1)), ← Real.rpow_mul hL0.le]
    congr 2
    ring
  rw [div_pow, mul_pow, Real.sq_sqrt hY0.le, ← pow_mul, hTpow]
  change Y * (Y * L ^ 4 / ((Y / u) ^ 2 * L ^ (4 * B + 2))) = _
  calc
    _ = u ^ 2 * (L ^ (4 : ℕ) / L ^ (4 * B + 2)) := by
      field_simp [hY0.ne', hu0.ne', (Real.rpow_pos_of_pos hL0 (4 * B + 2)).ne']
    _ = _ := by
      rw [← Real.rpow_natCast L 4, ← Real.rpow_sub hL0]
      push_cast
      congr 2
      ring

/-- The two Montgomery ranges and the middle Huxley range each leave a
fixed saving after taking the height to the exponent forty-nine over one
hundred twenty. The middle range uses the loss one over one hundred fifty. -/
theorem square_hybrid_density_exponents (σ : ℝ) (hσ : σ ≤ 1) :
    (σ ≤ 3 / 4 →
      (49 / 120 : ℝ) * (3 * (1 - σ) / (2 - σ)) ≤ (299 / 300) * (1 - σ)) ∧
    (σ ≤ 5 / 6 →
      (49 / 120 : ℝ) * ((12 / 5) * (1 - σ) + 1 / 150) ≤ (299 / 300) * (1 - σ)) ∧
    (5 / 6 ≤ σ →
      (49 / 120 : ℝ) * (2 * (1 - σ) / σ) ≤ (299 / 300) * (1 - σ)) := by
  have hgap : 0 ≤ 1 - σ := sub_nonneg.mpr hσ
  refine ⟨fun hlo => ?_, fun hmid => ?_, fun hhi => ?_⟩
  · have hb : 0 < 2 - σ := by linarith
    rw [← mul_div_assoc, div_le_iff₀ hb]
    nlinarith [mul_nonneg hgap (show 0 ≤ 3 / 4 - σ by linarith)]
  · linarith
  · have hb : 0 < σ := by linarith
    rw [← mul_div_assoc, div_le_iff₀ hb]
    nlinarith [mul_nonneg hgap (show 0 ≤ σ - 5 / 6 by linarith)]

end LeanLab.KumchevLiu2007.BlockSplit628
