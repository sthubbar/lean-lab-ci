/-
Kumchev and Liu, P0088 pages 2, 4, 15 and 16.
Parameter checks for the shorter residue and for the range of Theorem 1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp556a
import LeanLab.KumchevLiu2007.DQRoughBlockBulkDecisions
import LeanLab.KumchevLiu2007.DQMajorArcBlockDecisions
import LeanLab.KumchevLiu2007.Thm1Written
import LeanLab.KumchevLiu2007.Eq53Core1117
import LeanLab.KumchevLiu2007.SPLIT_low_H_shorter_residue_by_theta
import LeanLab.KumchevLiu2007.DQLowHLargeEpsDecisions
import LeanLab.KumchevLiu2007.SPLIT_low_H_cutoff_witness
import LeanLab.KumchevLiu2007.SPLIT_low_H_bulk_minor_counterexample
import LeanLab.KumchevLiu2007.SPLIT_eventually_shortest_block_fits

namespace LeanLab.KumchevLiu2007.Task823

open Real Filter Task556a

/-- LEAF. Class EASY. P0088 page 2 Theorem 1 and page 16 display 53.
On the nonempty theorem range, half the window parameter gives a fixed
positive theta margin even when the interval is clipped to the window. -/
theorem printed_range_theta_margin {X H ε : ℝ} (hX : 1 < X) (hε : 0 < ε)
    (hlo : X ^ (7 / 18 + ε) ≤ H) (hhi : H ≤ X) :
    windowY X ε ^ (2 / 3 + ε / 2) ≤ min H (windowY X ε) := by
  have hpow : X ^ (7 / 18 + ε) ≤ X ^ (1 : ℝ) := by
    simpa only [Real.rpow_one] using hlo.trans hhi
  have he := (Real.rpow_le_rpow_left_iff hX).mp hpow
  have hθ : 7 / 12 + ε / 2 ≤ 1 := by linarith
  have hθpos : 0 ≤ 7 / 12 + ε / 2 := by linarith
  have hX0 : 0 ≤ X := le_trans zero_le_one hX.le
  rw [windowY, ← Real.rpow_mul hX0]
  apply le_min
  · apply le_trans _ hlo
    apply Real.rpow_le_rpow_of_exponent_le hX.le
    nlinarith [mul_le_mul_of_nonneg_right hθ hε.le]
  · apply Real.rpow_le_rpow_of_exponent_le hX.le
    exact mul_le_of_le_one_right hθpos (by linarith)

/-- LEAF. Class EASY. P0088 page 4 window and page 16 display 53.
Throughout the proposed residue the whole window eventually lies below
the shortest discounted block, for every fixed logarithmic exponent. -/
theorem window_below_discounted_block (D ε : ℝ) (hε : 11 / 24 ≤ ε) :
    ∀ᶠ X : ℝ in atTop,
      windowY X ε < X ^ (7 / 18 + ε) * (Real.log X ^ D) ^ (-4 : ℤ) := by
  filter_upwards [Task768.eventually_shortest_block_fits D ε,
    eventually_gt_atTop (1 : ℝ)] with X hfit hX
  apply lt_of_not_ge
  intro h
  have hpower := (Real.rpow_le_rpow_left_iff hX).mp (hfit h)
  linarith

/-- LEAF. Class MEDIUM. P0088 page 7 A2.3 and pages 15 and 16.
At epsilon five sixths the bulk bound with two log powers fails on a minor
arc inside every length restriction of the shorter residue. The same
witness works for every positive theta margin. -/
theorem shorter_residue_bulk_obstruction (A B C : ℝ) (hB : 0 ≤ B) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop,
      let X := (2 * (N : ℝ)) ^ 2
      let Y := windowY X (5 / 6)
      let P := Real.log X ^ B
      let α := 1 / (2 * P)
      X ^ (1 - (5 / 6 : ℝ)) < N ∧ (N : ℝ) ≤ X ∧ (N : ℝ) ≤ Y ∧
        (N : ℝ) < X ^ (7 / 18 + 5 / 6 : ℝ) ∧
        (N : ℝ) < X ^ (7 / 18 + 5 / 6 : ℝ) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) ∧
        (∀ η : ℝ, 0 < η → (N : ℝ) < Y ^ (2 / 3 + η)) ∧
        α ∉ majorArcs N P ∧ C * (N : ℝ) ^ 2 / Real.log X ^ (2 : ℝ) <
          ∫ t in Y / 4..Y, ‖roughShortSum Y P N α t‖ ^ 2 := by
  have ht : Tendsto (fun n : ℝ => (2 * n) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hcap := (ht.comp tendsto_natCast_atTop_atTop).eventually
    (window_below_discounted_block (B + A) (5 / 6) (by norm_num))
  filter_upwards [Task768.low_H_bulk_minor_counterexample hB hC, hcap,
    eventually_ge_atTop (2 : ℕ)] with N hold hshort hN
  obtain ⟨hlo, hHX, hHY, hJ, hminor, he⟩ := hold
  refine ⟨hlo, hHX, hHY, hJ, hHY.trans_lt hshort, ?_, hminor, he⟩
  intro η hη
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hX : 1 < (2 * (N : ℝ)) ^ 2 := by nlinarith
  rw [windowY, show 7 / 12 + (5 / 6 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  calc
    (N : ℝ) < Real.sqrt ((2 * (N : ℝ)) ^ 2) := by rw [Real.sqrt_sq (by positivity)]; linarith
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)

/-- LEAF. Class EASY. P0088 page 15 after display 52 and page 16 display 53.
At every epsilon in the shorter residue, twice Y to two thirds satisfies
all its length restrictions for every fixed positive theta margin and all
large X. The page 15 cutoff fails at this length for every auxiliary margin. -/
theorem shorter_residue_misses_page15 {ε B : ℝ} (A : ℝ) (hlo : 11 / 24 ≤ ε)
    (hhi : ε ≤ 5 / 6) (hB : 0 < B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let H := 2 * Y ^ (2 / 3 : ℝ)
      X ^ (1 - ε) < H ∧ H ≤ X ∧ H ≤ Y ∧ H < X ^ (7 / 18 + ε) ∧
        H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) ∧
        H < Y ^ (2 / 3 + η) ∧
        ∀ δ : ℝ, 0 ≤ δ → H * Y ^ (-(1 / 2 : ℝ)) * Real.log X ^ (-(2 * B)) <
          Y ^ (1 / 6 + δ / 2) := by
  have ht : 0 < (7 / 12 + ε / 2) * η := mul_pos (by linarith) hη
  filter_upwards [Task768.low_H_cutoff_witness ε B hlo hhi hB,
    window_below_discounted_block (B + A) ε hlo, (tendsto_rpow_atTop ht).eventually_gt_atTop 2,
    eventually_gt_atTop (0 : ℝ)] with X hw hblock hmargin hX
  obtain ⟨hl, hx, hy, hj, hfail⟩ := hw
  refine ⟨hl, hx, hy, hj, hy.trans_lt hblock, ?_, hfail⟩
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos hX _
  have hηY : 2 < windowY X ε ^ η := by
    rw [windowY, ← Real.rpow_mul hX.le]
    exact hmargin
  rw [Real.rpow_add hY, mul_comm (2 : ℝ)]
  exact mul_lt_mul_of_pos_left hηY (Real.rpow_pos_of_pos hY _)

/-- LEAF. Class EASY. P0088 page 16 display 53 and the first moment bound
of Task768. For A above one, no fixed count constant absorbs the loss in
the expression supplied by the first moment bound. That bound applies for
A below two. The comparison concerns its upper bound alone. -/
theorem first_moment_bound_too_large {A : ℝ} (hA : 1 < A) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, 0 < H →
      C * H / Real.log X ^ A < 132098 * H / Real.log X ^ (2 - A) := by
  have hd : 0 < 2 * A - 2 := by linarith
  have ht := ((tendsto_rpow_atTop hd).comp Real.tendsto_log_atTop).eventually_gt_atTop
    (C / 132098)
  filter_upwards [ht, eventually_gt_atTop (1 : ℝ)] with X hx hX
  have hL := Real.log_pos hX
  change C / 132098 < Real.log X ^ (2 * A - 2) at hx
  have hscale : C < 132098 * Real.log X ^ (2 * A - 2) := by linarith
  have heq : Real.log X ^ (2 * A - 2) * Real.log X ^ (2 - A) = Real.log X ^ A := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  intro H hH
  apply (div_lt_div_iff₀ (Real.rpow_pos_of_pos hL A) (Real.rpow_pos_of_pos hL _)).mpr
  calc
    _ < (132098 * Real.log X ^ (2 * A - 2)) * H * Real.log X ^ (2 - A) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hscale hH) (Real.rpow_pos_of_pos hL _)
    _ = _ := by rw [← heq]; ring

/-- LEAF. Class MEDIUM. P0088 pages 15 and 16, limit of the range of
display 53. The shorter residue for every A above one is equivalent to
the existing unwritten hypothesis LowHResidue. The equivalence compares
two assumptions about the exceptional count. -/
theorem shorter_residue_iff_named :
    (∀ (A : ℝ) (hA : 1 < A), type_of% (Task768.leaf_low_H_residue_below_theta A hA)) ↔
      DQLowHLargeEps.LowHResidue := by
  constructor
  · intro hshort A hA
    let a := A + 1
    obtain ⟨B0, hB0, h⟩ := hshort a (by dsimp [a]; linarith)
    refine ⟨B0, hB0, ?_⟩
    intro B hB ε hlo hhi
    obtain ⟨η, hη, C, X1, hC, hX1, hc⟩ := h B hB ε hlo hhi
    obtain ⟨X2, hcap⟩ := eventually_atTop.mp (window_below_discounted_block (B + a) ε hlo)
    refine ⟨η, hη, C, max (max X1 X2) (Real.exp 1), hC,
      hX1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
    intro X H hX hlow hHX hHY hJ hθ
    have hx1 := ((le_max_left X1 X2).trans (le_max_left _ (Real.exp 1))).trans hX
    have hx2 := ((le_max_right X1 X2).trans (le_max_left _ (Real.exp 1))).trans hX
    have hx0 : 0 < X := by linarith
    have hL : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hx0).mpr ((le_max_right _ _).trans hX)
    have hlen := hHY.trans_lt (hcap X hx2)
    have hs := hc X H hx1 hlow hHX hHY hJ hlen hθ
    have hcard := U1534.cnt_mono (S := fun n => InH2 n ∧
        Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n)
      (T := fun n => InH2 n ∧
        Real.sqrt (windowY X ε) * Real.log X ^ (-a) < err53 X ε B n)
      (fun n hn => ⟨hn.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by dsimp [a]; linarith))
        (Real.sqrt_nonneg _)) hn.2⟩) X H
    refine ((Nat.cast_le (α := ℝ)).mpr hcard).trans (hs.trans ?_)
    apply div_le_div_of_nonneg_left
    · exact mul_nonneg hC.le ((Real.rpow_pos_of_pos hx0 _).trans hlow).le
    · exact Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) A
    · exact Real.rpow_le_rpow_of_exponent_le hL (by dsimp [a]; linarith)
  · intro hres A hA
    obtain ⟨B0, hB0, h⟩ := hres A (zero_lt_one.trans hA)
    refine ⟨B0, hB0, ?_⟩
    intro B hB ε hlo hhi
    obtain ⟨η, hη, C, X0, hC, hX0, hc⟩ := h B hB ε hlo hhi
    exact ⟨η, hη, C, X0, hC, hX0,
      fun X H hx hl hHX hHY hJ _ hθ => hc X H hx hl hHX hHY hJ hθ⟩

/-- LEAF. Class EASY. P0088 page 16 before display 53.
CONDITIONAL ON the existing unwritten LowHResidue. This gives the
exact sealed conclusion at each exponent above one. -/
theorem leaf_low_H_residue_below_theta_of_named (h : DQLowHLargeEps.LowHResidue)
    (A : ℝ) (hA : 1 < A) : type_of% (Task768.leaf_low_H_residue_below_theta A hA) :=
  shorter_residue_iff_named.mpr h A hA

/-- LEAF. Class MEDIUM. P0088 page 2 Theorem 1 and page 16 display 53.
CONDITIONAL ON the named display 53 count in its printed theta range.
That hypothesis gives the count on the entire interval range of Theorem 1. -/
theorem printed_count_of_display53_theta (hθ : DQLowHLargeEps.Display53Theta)
    (A : ℝ) (hA : 0 < A) : type_of% (Task129.eq53_full_range A hA) := by
  obtain ⟨B0, hB0, h⟩ := hθ A hA
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hε
  by_cases he : ε ≤ 11 / 18
  · obtain ⟨C, X0, hC, hX0, hc⟩ := h B hB ε hε (by linarith) (ε / 2) (half_pos hε)
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hx hlow hhigh
    have hx1 : 1 < X := by linarith
    obtain ⟨hH, hY⟩ := le_min_iff.mp (printed_range_theta_margin hx1 hε hlow hhigh)
    by_cases hf : H ≤ windowY X ε
    · exact hc X H hx hH hf
    · exact Eq53Core1117.cnt53_reduce A B ε X H C hx1.le (le_of_not_ge hf) hC.le
        (hc X _ hx hY le_rfl)
  · refine ⟨1, 2, one_pos, le_rfl, ?_⟩
    intro X H hx hlo hhi
    have hx1 : 1 < X := by linarith
    have hpow : X ^ (7 / 18 + ε) ≤ X ^ (1 : ℝ) := by
      simpa only [Real.rpow_one] using hlo.trans hhi
    have := (Real.rpow_le_rpow_left_iff hx1).mp hpow
    exfalso
    linarith

/-- LEAF. Class MEDIUM. P0088 page 2 displays 4 to 9 and page 4 parameters.
In the epsilon range of the shorter residue the printed Theorem 1 count
has a uniform power saving from support on its printed interval lengths. -/
theorem printed_exceptions_power_saving {X H ε : ℝ} (B K δ : ℝ) (hK : 0 ≤ K)
    (hX : 2 ≤ X) (hε : 11 / 24 ≤ ε) (hlo : X ^ (7 / 18 + ε) ≤ H) :
    (cntIoc (fun n => InH2 n ∧
      K * ‖Task129.main2 X (windowY X ε) (Real.log X ^ B) n‖ * Real.log X ^ (-1 + δ) <
        ‖(Task129.primeCount X (windowY X ε) n : ℂ) -
          Task129.main2 X (windowY X ε) (Real.log X ^ B) n‖) X H : ℝ) ≤
      2 * H / X ^ (5 / 144 : ℝ) := by
  let Y := windowY X ε
  let S := fun n => InH2 n ∧
    K * ‖Task129.main2 X Y (Real.log X ^ B) n‖ * Real.log X ^ (-1 + δ) <
      ‖(Task129.primeCount X Y n : ℂ) - Task129.main2 X Y (Real.log X ^ B) n‖
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hY : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith : 0 ≤ 7 / 12 + ε / 2)
  have hgap : Y * X ^ (5 / 144 : ℝ) ≤ H := by
    calc _ = X ^ ((7 / 12 + ε / 2) + 5 / 144) := (Real.rpow_add hX0 _ _).symm
      _ ≤ X ^ (7 / 18 + ε) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ ≤ H := hlo
  have hYH : Y ≤ H := (le_mul_of_one_le_right (zero_le_one.trans hY)
    (Real.one_le_rpow hX1 (by norm_num : 0 ≤ (5 / 144 : ℝ)))).trans hgap
  have hsup : ∀ n, S n → (n : ℝ) < X + Y := fun n =>
    Task129W.bad_support X ε B K δ (zero_le_one.trans hY) n hK
      (Real.rpow_nonneg (Real.log_nonneg hX1) _)
  have hc := (Nat.cast_le (α := ℝ)).mpr (Task129.cnt_le_of_support S X Y H hYH hsup)
  have hcard := hc.trans (Eq53Core1117.cnt_le_length_add_one S X Y hX0.le (zero_le_one.trans hY))
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hX0 _)).mpr
  calc
    _ ≤ (2 * Y) * X ^ (5 / 144 : ℝ) :=
      mul_le_mul_of_nonneg_right (hcard.trans (by linarith)) (Real.rpow_nonneg hX0.le _)
    _ ≤ 2 * H := by linarith [mul_assoc 2 Y (X ^ (5 / 144 : ℝ))]

/-- LEAF. Class EASY. P0088 page 2 Theorem 1 and its windows.
On the printed lengths in the epsilon range of the shorter residue the
exceptional count saves every fixed log power. The threshold in X is
uniform in epsilon and in the parameters of the exceptional set. -/
theorem printed_exceptions_uniform_log_saving (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ ε H B K δ : ℝ, 11 / 24 ≤ ε → 0 ≤ K →
      X ^ (7 / 18 + ε) ≤ H →
      (cntIoc (fun n => InH2 n ∧
        K * ‖Task129.main2 X (windowY X ε) (Real.log X ^ B) n‖ * Real.log X ^ (-1 + δ) <
          ‖(Task129.primeCount X (windowY X ε) n : ℂ) -
            Task129.main2 X (windowY X ε) (Real.log X ^ B) n‖) X H : ℝ) ≤
        H / Real.log X ^ A := by
  filter_upwards [Eq53Core1117.eventually_two_log_rpow_le A (5 / 144) (by norm_num),
    eventually_ge_atTop (2 : ℝ)] with X hlog hX
  intro ε H B K δ hε hK hH
  refine (printed_exceptions_power_saving B K δ hK hX hε hH).trans ?_
  have hXp : 0 < X := by linarith
  have hHp := (Real.rpow_pos_of_pos hXp _).le.trans hH
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hXp _)
    (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) A)).mpr
  calc
    _ = H * (2 * Real.log X ^ A) := by ring
    _ ≤ H * X ^ (5 / 144 : ℝ) := mul_le_mul_of_nonneg_left hlog hHp

/-- LEAF. Class MEDIUM. P0088 page 2 Theorem 1 and page 16 display 55.
CONDITIONAL ON the display 53 count on the printed Theorem 1 lengths.
Combine the circle estimate with the proved residual estimate. -/
theorem thm1_of_printed_count (h53 : type_of% @Task129.eq53_full_range) :
    Task129.kumchev_liu_thm1 := by
  intro A hA
  obtain ⟨Bc, hBc, hc⟩ := Task129.circle_input_of_estimates A hA (fun X _ => X)
    (fun _ _ _ _ => le_rfl) (h53 (A + 5) (by linarith)) (Task129.eq48_49_series_lower A hA)
  obtain ⟨Br, hBr, hr⟩ := Task129.residual_input A hA
  let B := max Bc Br
  refine ⟨B, lt_of_lt_of_le hBc (le_max_left _ _), ?_⟩
  intro δ ε hδ hε
  obtain ⟨Cc, Kc, Xc, hCc, hKc, hXc, hc⟩ := hc B (le_max_left _ _) ε hε
  obtain ⟨Cr, Kr, Xr, hCr, hKr, hXr, hr⟩ := hr B (le_max_right _ _) δ ε hδ hε
  obtain ⟨L0, hL0, hL⟩ := Task129.log_absorption δ hδ
  refine ⟨Cc + Cr, Kc + Kr, max (max Xc Xr) (Real.exp L0),
    by positivity, by positivity, le_trans hXc (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro X H hX hH hHX
  have hXc' : Xc ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXr' : Xr ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have he : Real.exp L0 ≤ X := le_trans (le_max_right _ _) hX
  have hXp : 0 < X := lt_of_lt_of_le (Real.exp_pos _) he
  have hlog : L0 ≤ Real.log X := by
    rw [← Real.log_exp L0]
    exact Real.log_le_log (Real.exp_pos _) he
  let Y := Task129.windowY X ε
  let P := Real.log X ^ B
  let badc := fun n => InH2 n ∧ Kc * ‖Task129.main2 X Y P n‖ *
    (Real.log X ^ (-1 : ℝ) * Real.log (Real.log X)) <
    ‖(Task129.roughCount X Y P n : ℂ) - Task129.main2 X Y P n‖
  let badr := fun n => InH2 n ∧ Kr * ‖Task129.main2 X Y P n‖ * Real.log X ^ (-1 + δ) <
    |Task129.residualCount X Y P n|
  have sub : ∀ n, (InH2 n ∧ (Kc + Kr) * ‖Task129.main2 X Y P n‖ * Real.log X ^ (-1 + δ) <
      ‖(Task129.primeCount X Y n : ℂ) - Task129.main2 X Y P n‖) → badc n ∨ badr n := by
    intro n ⟨hn, hbad⟩
    by_contra h
    have hgood := not_or.mp h
    have hcv : ‖(Task129.roughCount X Y P n : ℂ) - Task129.main2 X Y P n‖ ≤
        Kc * ‖Task129.main2 X Y P n‖ * (Real.log X ^ (-1 : ℝ) * Real.log (Real.log X)) := by
      exact le_of_not_gt (fun hh => hgood.1 ⟨hn, hh⟩)
    have hrv : |Task129.residualCount X Y P n| ≤
        Kr * ‖Task129.main2 X Y P n‖ * Real.log X ^ (-1 + δ) := by
      exact le_of_not_gt (fun hh => hgood.2 ⟨hn, hh⟩)
    have hcv' : ‖(Task129.roughCount X Y P n : ℂ) - Task129.main2 X Y P n‖ ≤
        Kc * ‖Task129.main2 X Y P n‖ * Real.log X ^ (-1 + δ) :=
      hcv.trans (mul_le_mul_of_nonneg_left (hL _ hlog) (by positivity))
    have hrv' : ‖(Task129.roughCount X Y P n : ℂ) - (Task129.primeCount X Y n : ℂ)‖ ≤
        Kr * ‖Task129.main2 X Y P n‖ * Real.log X ^ (-1 + δ) := by
      have heq : (Task129.roughCount X Y P n : ℂ) - (Task129.primeCount X Y n : ℂ) =
          (Task129.residualCount X Y P n : ℂ) := by
        simp only [Task129.residualCount, Complex.ofReal_sub, Complex.ofReal_natCast]
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      exact hrv
    have hcombined := Task129.combine_errors hcv' hrv'
    have heq : Kc * ‖Task129.main2 X Y P n‖ * Real.log X ^ (-1 + δ) +
        Kr * ‖Task129.main2 X Y P n‖ * Real.log X ^ (-1 + δ) =
        (Kc + Kr) * ‖Task129.main2 X Y P n‖ * Real.log X ^ (-1 + δ) := by ring
    rw [heq] at hcombined
    exact (not_lt_of_ge hcombined) hbad
  have hcount := le_trans (U1534.cnt_mono sub X H) (U1534.cnt_or_le badc badr X H)
  have hcountR : (cntIoc (fun n => InH2 n ∧
      (Kc + Kr) * ‖Task129.main2 X Y P n‖ * Real.log X ^ (-1 + δ) <
      ‖(Task129.primeCount X Y n : ℂ) - Task129.main2 X Y P n‖) X H : ℝ) ≤
      (cntIoc badc X H : ℝ) + (cntIoc badr X H : ℝ) := by exact_mod_cast hcount
  have hcb := hc X H hXc' hH hHX
  have hrb := hr X H hXr' hH hHX
  calc _ ≤ (cntIoc badc X H : ℝ) + (cntIoc badr X H : ℝ) := hcountR
    _ ≤ Cc * H / Real.log X ^ A + Cr * H / Real.log X ^ A := add_le_add hcb hrb
    _ = (Cc + Cr) * H / Real.log X ^ A := by ring

/-- LEAF. Class EASY. P0088 page 2 Theorem 1 and page 16 display 53.
CONDITIONAL ON the count under the two printed theta restrictions alone. -/
theorem thm1_of_display53_theta (hθ : DQLowHLargeEps.Display53Theta) :
    Task129.kumchev_liu_thm1 :=
  thm1_of_printed_count (printed_count_of_display53_theta hθ)

/-- LEAF. Class EASY. P0088 page 2 Theorem 1, page 7 display 28 and
hypothesis A2.3, and page 16 display 53. CONDITIONAL ON the existing
major arc block estimate and rough minor arc estimate. -/
theorem thm1_of_named_blocks (hM : DQMajorArcBlock.MajorArcBlockHyp)
    (hR : DQRoughBlockBulk.RoughA23Hyp) : Task129.kumchev_liu_thm1 :=
  thm1_of_printed_count fun A hA =>
    Eq53Core1117.eq53_full_range_of_block_mean_square A hA
      (DQMajorArcBlock.weighted_block_mean_square_of_hyps hM
        (DQRoughBlockBulk.rough_block_bulk_of_hyp hR))

end LeanLab.KumchevLiu2007.Task823
