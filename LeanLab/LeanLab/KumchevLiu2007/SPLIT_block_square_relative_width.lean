import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_model

/-!
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real MeasureTheory Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF. Class EASY. P0088 page 4 display 14 and page 15.
In the short block range, qQ is eventually at least Y to the five eighths
and at most Y times P to the minus fourth. Four more powers of P fit
inside Y to the one twentieth. -/
theorem blockSquareWidth_eventually (B ε : ℝ) (_hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      3 ≤ X ∧ (Real.log X ^ B) ^ 4 ≤ windowY X ε ^ (1 / 20 : ℝ) ∧
      ∀ H : ℝ, X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        windowY X ε ^ (5 / 8 : ℝ) ≤ (q : ℝ) * (H / Real.log X ^ B) ∧
          (q : ℝ) * (H / Real.log X ^ B) ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) := by
  have h4 := (isLittleO_log_rpow_rpow_atTop (4 * B)
    (by norm_num : (0 : ℝ) < 7 / 240)).bound one_pos
  have h5 := (isLittleO_log_rpow_rpow_atTop (5 * B)
    (by norm_num : (0 : ℝ) < 7 / 288)).bound one_pos
  filter_upwards [h4, h5, Filter.eventually_ge_atTop (3 : ℝ)] with X h4 h5 hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  let P := Real.log X ^ B
  have hP : 0 < P := Real.rpow_pos_of_pos hL B
  have hP4 : P ^ 4 ≤ X ^ (7 / 240 : ℝ) := by
    dsimp only [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, Nat.cast_ofNat, mul_comm B]
    simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] using h4
  have hP5 : P ^ 5 ≤ X ^ (7 / 288 : ℝ) := by
    dsimp only [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, Nat.cast_ofNat, mul_comm B]
    simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] using h5
  refine ⟨hX, hP4.trans ?_, ?_⟩
  · rw [windowY, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  intro H hlo hhi q hq hqP
  have hH : 0 ≤ H := (mul_nonneg (Real.rpow_nonneg hX0.le _) (zpow_nonneg hP.le _)).trans hlo
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hbound : windowY X ε ^ (5 / 8 : ℝ) * P ^ 5 ≤ X ^ (7 / 18 + ε) := by
    rw [windowY, ← Real.rpow_mul hX0.le]
    calc
      _ ≤ X ^ ((7 / 12 + ε / 2) * (5 / 8 : ℝ)) * X ^ (7 / 288 : ℝ) :=
        mul_le_mul_of_nonneg_left hP5 (Real.rpow_nonneg hX0.le _)
      _ = X ^ ((7 / 12 + ε / 2) * (5 / 8 : ℝ) + 7 / 288) :=
        (Real.rpow_add hX0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  change _ ≤ (q : ℝ) * (H / P) ∧ (q : ℝ) * (H / P) ≤ _
  constructor
  · calc
      _ ≤ X ^ (7 / 18 + ε) / P ^ 5 := (le_div_iff₀ (pow_pos hP 5)).mpr hbound
      _ = (X ^ (7 / 18 + ε) * P ^ (-4 : ℤ)) / P := by
        rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_div, pow_succ]
      _ ≤ H / P := div_le_div_of_nonneg_right hlo hP.le
      _ ≤ (q : ℝ) * (H / P) := le_mul_of_one_le_left (div_nonneg hH hP.le) hq1
  · calc
      _ ≤ P * (H / P) := mul_le_mul_of_nonneg_right hqP (div_nonneg hH hP.le)
      _ = H := by field_simp
      _ ≤ _ := hhi

/-- LEAF. Class EASY. P0088 page 5 hypothesis A2.2 and page 2 display 5.
A relative window contains at most one plus its length divided by the
square root of Y integer squares from the square window. -/
theorem card_relativeSquares_le {Y δ t : ℝ} (hY : 0 < Y) (hδ : 0 ≤ δ)
    (ht : t ≤ Y) :
    (((squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)).card : ℝ) ≤
        δ * Y / Real.sqrt Y + 1 := by
  let S := (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)
  change (S.card : ℝ) ≤ _
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let b := S.max' hS
    have ha := S.min'_mem hS
    have hb := S.max'_mem hS
    have hab : a ≤ b := S.min'_le _ hb
    have hsub : S ⊆ Finset.Icc a b := fun m hm =>
      Finset.mem_Icc.mpr ⟨S.min'_le _ hm, S.le_max' _ hm⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcast : (S.card : ℝ) ≤ (↑(b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_sub (by omega : a ≤ b + 1), Nat.cast_add, Nat.cast_one] at hcast
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have haY : Real.sqrt Y / 2 ≤ (a : ℝ) := (Finset.mem_filter.mp ha'.1).2.1
    have hbY : Real.sqrt Y / 2 ≤ (b : ℝ) := (Finset.mem_filter.mp hb'.1).2.1
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hgap : (b : ℝ) - a ≤ δ * Y / Real.sqrt Y := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hY)]
      calc
        _ ≤ ((b : ℝ) - a) * ((b : ℝ) + a) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hab')
        _ = (b : ℝ) ^ 2 - (a : ℝ) ^ 2 := by ring
        _ ≤ δ * t := by linarith [ha'.2.1, hb'.2.2]
        _ ≤ δ * Y := mul_le_mul_of_nonneg_left ht hδ
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    positivity

/-- LEAF. Class EASY. P0088 page 5 hypothesis A2.2. Counting squares
and using bounded coefficients suffices when the relative length times Y
is at most Y to the three fifths. -/
theorem relativeSquareEnergy_short_le {Y δ W P : ℝ} {c : ℕ → ℂ}
    (hY : 1 ≤ Y) (hδ : 0 ≤ δ) (hshort : δ * Y ≤ Y ^ (3 / 5 : ℝ))
    (hW : Y ^ (5 / 8 : ℝ) ≤ W) (hP : 0 < P)
    (hlog : P ^ 4 ≤ Y ^ (1 / 20 : ℝ)) (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ 3) :
    relativeSquareEnergy Y δ c ≤ 36 * W ^ 2 * P ^ (-4 : ℤ) := by
  have hY0 : 0 < Y := by linarith
  let A := Y ^ (1 / 10 : ℝ)
  have hA : 1 ≤ A := Real.one_le_rpow hY (by norm_num)
  have hwidth : δ * Y / Real.sqrt Y ≤ A := by
    refine (div_le_div_of_nonneg_right hshort (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hY0]
    norm_num [A]
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (Y / 4) Y) :
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2 ≤
          (6 * A) ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le_of_le _ fun m hm => hc m (Finset.mem_filter.mp hm).1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := card_relativeSquares_le hY0 hδ ht.2
    linarith
  have hIntegral := intervalIntegral.integral_mono_on (by linarith : Y / 4 ≤ Y)
    (relativeSquareEnergy_integrable Y δ c) intervalIntegrable_const hpoint
  change relativeSquareEnergy Y δ c ≤ _ at hIntegral
  rw [intervalIntegral.integral_const, smul_eq_mul] at hIntegral
  calc
    _ ≤ (Y - Y / 4) * (6 * A) ^ 2 := hIntegral
    _ ≤ Y * (6 * A) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 36 * Y ^ (6 / 5 : ℝ) := by
      have hpow : A ^ 2 = Y ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
        norm_num [A]
      calc
        _ = 36 * (Y * (A ^ 2)) := by ring
        _ = 36 * (Y ^ (1 : ℝ) * Y ^ (1 / 5 : ℝ)) := by rw [hpow, Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hY0]
          norm_num
    _ ≤ 36 * W ^ 2 * P ^ (-4 : ℤ) := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4)]
      have hsq : (Y ^ (5 / 8 : ℝ)) ^ 2 ≤ W ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hY0.le _) hW 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le] at hsq
      norm_num at hsq
      calc
        _ = 36 * (Y ^ (6 / 5 : ℝ) * P ^ 4) := by ring
        _ ≤ 36 * (Y ^ (6 / 5 : ℝ) * Y ^ (1 / 20 : ℝ)) := by gcongr
        _ = 36 * Y ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_add hY0]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 36)

/-- P0088 page 5 hypothesis A2.2. At the full relative length W over Y,
the bound obtained by counting terms with unit coefficient norms exceeds
the required logarithmic scale once P to the fourth exceeds C. -/
theorem relativeSquare_counting_bound_too_weak {Y W P C : ℝ}
    (hY : 0 < Y) (hW : 0 < W) (hP : 0 < P) (hC : C < P ^ 4) :
    C * W ^ 2 * P ^ (-4 : ℤ) < Y * (W / Real.sqrt Y + 1) ^ 2 := by
  have hsqrt : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  calc
    _ < W ^ 2 := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos hP 4)]
      simpa only [mul_comm C (W ^ 2)] using mul_lt_mul_of_pos_left hC (sq_pos_of_pos hW)
    _ = Y * (W / Real.sqrt Y) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hY.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hW.le hsqrt.le) (by linarith) 2) hY.le

end LeanLab.KumchevLiu2007.BlockSplit628
