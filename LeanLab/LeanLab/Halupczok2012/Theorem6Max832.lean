import LeanLab.Halupczok2012.Decomp598Theorem6
import LeanLab.Halupczok2012.Progression398

/-!
Halupczok journal page 340, the maximum supplement to Theorem 3.1.
https://doi.org/10.5802/jtnb.839
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Decomp598Theorem6

open Finset
open scoped Classical

/-- The maximum supplement to Theorem 3.1, Halupczok page 340.
CONDITIONAL ON the first moment of display 2.4. Choose a residue for each
first modulus. The same bound holds for every choice, which gives the
sum of the maxima over the finitely many residues. -/
theorem theorem6_max_of_display24
    (h24 : type_of% @kawada_thm22_display24) :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ B : ℝ, 0 < B ∧
    ∀ c1 c2 c3 : ℝ, 0 < c1 → 0 < c2 → 0 < c3 → ∀ a2 : ℤ, ∃ C Y0 : ℝ,
    ∀ X1 X2 Y Q1 Q2 : ℝ, Y0 ≤ Y → c1 * X1 ^ (2 / 3 + ε) ≤ Y →
      Y ≤ X1 → Y ≤ X2 → X2 ≤ 2 * X1 - Y →
      1 ≤ Q1 → Q1 ≤ c2 * Y ^ (1 / 2 : ℝ) →
      1 ≤ Q2 → Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
      ∀ a1 : ℕ → ℤ,
      ∑ q1 ∈ Icc 1 ⌊Q1⌋₊,
        ∑ k ∈ (kRange X1 Y).filter (fun k => ((2 * k : ℕ) : ℤ) ≡ a1 q1 [ZMOD q1]),
          ∑ q2 ∈ Icc 1 ⌊Q2⌋₊, |binSumAP X2 Y q2 a2 (2 * k) - Sqa (2 * k) q2 a2 * Y| ≤
        C * Y ^ 2 * Real.log Y ^ (-A) := by
  intro A ε hA hε
  obtain ⟨B24, hB24, h24b⟩ := h24 (2 * A + 9) ε (by linarith) hε
  obtain ⟨BP, _, hpointb⟩ := inner_error_pointwise ε hε
  let B := max B24 BP
  refine ⟨B, lt_of_lt_of_le hB24 (le_max_left _ _), ?_⟩
  intro c1 c2 c3 hc1 hc2 hc3 a2
  obtain ⟨D, YD, hD, hPt⟩ := hpointb c1 c3 hc1 hc3 a2
  obtain ⟨E, YE, hFirst⟩ := h24b c1 c3 hc1 hc3 a2
  let M := 2 * (2 + |Real.log c2|) ^ 3 + c2 ^ 2
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨Real.sqrt (D * M * max E 0), max (Real.exp 1) (max YD YE), ?_⟩
  intro X1 X2 Y Q1 Q2 hY hlow hYX1 hYX2 hX2 hQ11 hQ1 hQ21 hQ2 a1
  have hYe : Real.exp 1 ≤ Y := (le_max_left _ _).trans hY
  have hY1 : 1 ≤ Y := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hYe
  have hY0 : 0 ≤ Y := by linarith
  have hX20 : 0 ≤ X2 := hY0.trans hYX2
  have hL1 : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hYe
  have hL : 0 < Real.log Y := by linarith
  have hYD : YD ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hY)
  have hYE : YE ≤ Y := (le_max_right _ _).trans ((le_max_right _ _).trans hY)
  have hlevel (b : ℝ) (hb : b ≤ B) :
      Q2 ≤ c3 * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-b) := by
    refine hQ2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hb)
  let N := ⌊Q1⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hQ11)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNy : (N : ℝ) ≤ c2 * Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow]
    exact (Nat.floor_le (by linarith : 0 ≤ Q1)).trans hQ1
  have hlogN : 1 + Real.log N ≤ (2 + |Real.log c2|) * Real.log Y := by
    have hl := Real.log_le_log hN0 hNy
    rw [Real.log_mul hc2.ne' (Real.sqrt_pos.mpr (by linarith : 0 < Y)).ne',
      Real.log_sqrt hY0] at hl
    have hC := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ 1 + |Real.log c2| by positivity)
    nlinarith [le_abs_self (Real.log c2)]
  have hN2 : (N : ℝ) ^ 2 ≤ c2 ^ 2 * Y := by
    calc
      _ ≤ (c2 * Real.sqrt Y) ^ 2 := pow_le_pow_left₀ hN0.le hNy 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hY0]
  let W := kRange X1 Y
  have hWin : ∀ m ∈ W.image (fun k : ℕ => 2 * k),
      2 * X1 < (m : ℝ) ∧ (m : ℝ) ≤ 2 * X1 + 2 * Y := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    have ⟨hk₁, hk₂⟩ := (mem_filter.mp hk).2
    push_cast
    exact ⟨by linarith, by linarith⟩
  have hm := Progression398.residue_moment (show 0 ≤ 2 * Y by positivity) hWin N a1
  rw [sum_image (fun _ _ _ _ h => by omega)] at hm
  have hm' : ∑ k ∈ W,
      (((Icc 1 N).filter (fun q : ℕ => ((2 * k : ℕ) : ℤ) ≡ a1 q [ZMOD q])).card : ℝ) ^ 2 ≤
        M * Y * Real.log Y ^ 5 := by
    have hLn : 0 ≤ 1 + Real.log N := by positivity
    have hpow : Real.log Y ^ 3 ≤ Real.log Y ^ 5 :=
      pow_le_pow_right₀ hL1 (by decide : (3 : ℕ) ≤ 5)
    have hone : 1 ≤ Real.log Y ^ 5 := one_le_pow₀ hL1
    calc
      _ ≤ (2 * Y) * (1 + Real.log N) ^ 3 + (N : ℝ) ^ 2 := hm
      _ ≤ (2 * Y) * ((2 + |Real.log c2|) * Real.log Y) ^ 3 + c2 ^ 2 * Y :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLn hlogN 3) (by positivity)) hN2
      _ = (2 * (2 + |Real.log c2|) ^ 3 * Y) * Real.log Y ^ 3 + (c2 ^ 2 * Y) * 1 := by ring
      _ ≤ (2 * (2 + |Real.log c2|) ^ 3 * Y) * Real.log Y ^ 5 +
          (c2 ^ 2 * Y) * Real.log Y ^ 5 :=
        add_le_add (mul_le_mul_of_nonneg_left hpow (by positivity))
          (mul_le_mul_of_nonneg_left hone (by positivity))
      _ = _ := by dsimp [M]; ring
  let w (k : ℕ) := ∑ q2 ∈ Icc 1 ⌊Q2⌋₊,
    |binSumAP X2 Y q2 a2 (2 * k) - Sqa (2 * k) q2 a2 * Y|
  have hP := hPt X1 X2 Y Q2 hYD hlow hYX1 hYX2 hX2 hQ21 (hlevel BP (le_max_right _ _))
  have hF := hFirst X1 X2 Y Q2 hYE hlow hYX1 hYX2 hX2 hQ21 (hlevel B24 (le_max_left _ _))
  have hw : ∑ k ∈ W, w k ≤ max E 0 * Y ^ 2 * Real.log Y ^ (-(2 * A + 9)) := by
    unfold w W
    rw [sum_comm]
    exact hF.trans (by gcongr; exact le_max_left _ _)
  have hs := filtered_first_moment_cauchy W (Icc 1 N)
    (fun q k : ℕ => ((2 * k : ℕ) : ℤ) ≡ a1 q [ZMOD q]) w
    (D * Y * Real.log Y ^ 4) (M * Y * Real.log Y ^ 5)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    (by positivity) (by positivity) hP hm'
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) (hs.trans ?_)
  calc
    _ ≤ (D * Y * Real.log Y ^ 4) * (M * Y * Real.log Y ^ 5) *
        (max E 0 * Y ^ 2 * Real.log Y ^ (-(2 * A + 9))) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (D * M * max E 0) * (Y ^ 2) ^ 2 *
        (Real.log Y ^ 4 * Real.log Y ^ 5 * Real.log Y ^ (-(2 * A + 9))) := by ring
    _ = _ := by rw [log_cancel hL, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]

end LeanLab.Halupczok2012.Decomp598Theorem6
