/-
Kumchev and Liu 2007, P0088 pages 5 to 8 and 16. Job P11, 2026-12-25: the
major arc mean square on the shorter residue below the written theta2 range,
Task768r.leaf_low_H_residue_major_mean_square, split along the four term
identity of page 7 display 28, Task768e.major_error_decomposition_pos, which
holds for every positive block length at most Y P^(-4).

On the residue range X^(1-ε) < H < Y^(2/3+η) the arcs of M have width
P/(qH), and the four terms of display 28 behave differently.
- termA minus the singular main term, display 27. On M0 the models S1* and S2*
  are independent of H once 2 P^2 < H and H ≤ Y P^(-2), so termA equals its
  value at the block length Y P^(-4), where
  Task768e.termA_main_of_lower_bound applies. PROVED here for every ε.
- termD, display 26. The same independence of H reduces it to the existing
  LEAF Task768e.leaf_termD_low_theta at the block length Y P^(-4). No new
  leaf is cut for it.
- termC, display 24. The outer model mean square
  Task768e.outer_square_model_mean_square_of_width needs the arcs of M
  narrower than 1/(4 sqrt Y), that is H above 4 sqrt Y P. On the residue range
  this holds for ε < 17/30 and large X, PROVED here. For ε at least 17/30 the
  arcs can be wider than 1/sqrt Y, where the square model T2 has no decay;
  that part is the LEAF leaf_P11_termC_wide_arcs_mean_square.
- termB, display 20. Gallagher's lemma with hypothesis A2.2 at the arc width
  P/(qH). For H below sqrt Y P^4 the Cauchy route of display 16 gives nothing,
  so the whole residue range is the LEAF leaf_P11_termB_residue_mean_square.

Both new leaves are UNWRITTEN RESIDUE, OPEN, not cited results: P0088 page 15
verifies its hypotheses only for theta2 at least 2/3 + ε and page 16 states
display 53 only there. No paper error is claimed. AI wrote the Lean code.
Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp556b
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms

namespace LeanLab.KumchevLiu2007.P11

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a BlockSplit628 Task768e
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-! ### The residue range for large X -/

/-- PROVED. The size facts of the residue range, for X large in terms of B and
ε: X ≥ 3, 2 P^6 < Y, 2 P^2 < X^(1-ε), and Y^(3/4) ≤ Y P^(-4). -/
theorem residue_range_eventually (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) (hε56 : ε ≤ 5 / 6) :
    ∀ᶠ X : ℝ in Filter.atTop, 3 ≤ X ∧
      2 * (Real.log X ^ B) ^ (6 : ℕ) < windowY X ε ∧
      2 * (Real.log X ^ B) ^ (2 : ℕ) < X ^ (1 - ε) ∧
      windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (6 * B) (by norm_num : (0 : ℝ) < 7 / 12)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 := (isLittleO_log_rpow_rpow_atTop (2 * B) (by linarith : (0 : ℝ) < 1 - ε)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  have h3 := (isLittleO_log_rpow_rpow_atTop (4 * B) (by norm_num : (0 : ℝ) < 7 / 48)).bound
    one_pos
  filter_upwards [h1, h2, h3, Filter.eventually_ge_atTop (3 : ℝ)] with X h1 h2 h3 hX3
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    exact Real.exp_one_lt_three.le.trans hX3
  have hL : 0 < Real.log X := by linarith
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 hB.le
  have hP : 0 < Real.log X ^ B := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at h1 h2 h3
  have hpow : ∀ k : ℕ, (Real.log X ^ B) ^ k = Real.log X ^ ((k : ℝ) * B) := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, mul_comm]
  have hY : windowY X ε = X ^ (7 / 12 + ε / 2) := rfl
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow hX1 (by linarith)
  refine ⟨hX3, ?_, ?_, ?_⟩
  · have h6 : (Real.log X ^ B) ^ (6 : ℕ) ≤ 1 / 4 * X ^ (7 / 12 : ℝ) := by
      rw [hpow]
      simpa using h1
    have hXY : X ^ (7 / 12 : ℝ) ≤ windowY X ε := by
      rw [hY]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hXpos : 0 < X ^ (7 / 12 : ℝ) := Real.rpow_pos_of_pos hX0 _
    linarith
  · have h2' : (Real.log X ^ B) ^ (2 : ℕ) ≤ 1 / 4 * X ^ (1 - ε) := by
      rw [hpow]
      simpa using h2
    have hXpos : 0 < X ^ (1 - ε) := Real.rpow_pos_of_pos hX0 _
    linarith
  · have h4 : (Real.log X ^ B) ^ (4 : ℕ) ≤ X ^ (7 / 48 : ℝ) := by
      rw [hpow]
      simpa using h3
    have hroot : X ^ (7 / 48 : ℝ) ≤ windowY X ε ^ (1 / 4 : ℝ) := by
      rw [hY, ← Real.rpow_mul hX0.le]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hYpos : 0 < windowY X ε := by linarith
    have hsplit : windowY X ε = windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * windowY X ε ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hYpos]
      norm_num
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4)]
    calc windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ 4
        ≤ windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * windowY X ε ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (h4.trans hroot) (Real.rpow_nonneg hYpos.le _)
      _ = windowY X ε := hsplit.symm

/-- PROVED. The two arc width conditions of page 5 displays 16 and 17 for a
block length H with 2 P^2 < H and H ≤ Y P^(-2), given 2 P^4 < Y. -/
theorem widths_of_range {Y H P : ℝ} (hP1 : 1 ≤ P) (hY : 2 * P ^ (4 : ℕ) < Y)
    (hH : 2 * P ^ (2 : ℕ) < H) (hHY : H ≤ Y * P ^ (-2 : ℤ)) :
    (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹ ∧
      P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1 := by
  have hP : 0 < P := by linarith
  have hP2 : 0 < P ^ (2 : ℕ) := by positivity
  have hP4 : 0 < P ^ (4 : ℕ) := by positivity
  have hHpos : 0 < H := by linarith
  have hYpos : 0 < Y := by linarith
  have e2 : P ^ (-2 : ℤ) = (P ^ (2 : ℕ))⁻¹ := by rw [zpow_neg]; norm_cast
  rw [e2] at hHY ⊢
  have hR : Y * (P ^ (2 : ℕ))⁻¹ / P = Y / P ^ (3 : ℕ) := by
    field_simp
  have hHP : H / P > 0 := by positivity
  rw [hR]
  have hRpos : 0 < Y / P ^ (3 : ℕ) := by positivity
  constructor
  · rw [inv_le_inv₀ hRpos hHP, div_le_div_iff₀ hP (by positivity)]
    have : H * P ^ (2 : ℕ) ≤ Y := by
      rwa [le_mul_inv_iff₀ hP2] at hHY
    nlinarith
  · rw [inv_div, inv_div]
    have hA : P * (P ^ (3 : ℕ) / Y) < 1 / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hYpos]
      nlinarith
    have hB : P * (P / H) < 1 / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hHpos]
      nlinarith
    linarith

/-! ### Independence of the block length on M0 -/

/-- PROVED. On M0 the model S1* does not depend on the block length, once
both block lengths satisfy the arc width conditions. -/
theorem S1star_eq_on_M0 {X Y H H' P α : ℝ} (hP1 : 1 ≤ P) (hY : 0 ≤ Y)
    (hδ : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹)
    (hs : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1)
    (hδ' : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H' / P)⁻¹)
    (hs' : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H' / P)⁻¹) < 1)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P) :
    S1star X Y H P α = S1star X Y H' P α := by
  have hP : 0 < P := by linarith
  have hδ0 : 0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹ := by positivity
  have h1 : (Y * P ^ (-2 : ℤ) / P)⁻¹ < 1 := by
    have hb : 0 ≤ (H / P)⁻¹ := hδ0.trans hδ
    nlinarith
  rw [Ioc_inter_majorArcs_eq_arcs hP1 h1] at hα
  simp only [Set.mem_iUnion, exists_prop] at hα
  obtain ⟨v, hv, -, harc⟩ := hα
  rw [Task768e.S1star_on_arc hv hδ hs harc, Task768e.S1star_on_arc hv hδ' hs' harc]

/-- PROVED. On M0 the model S2* does not depend on the block length, once
both block lengths satisfy the arc width conditions. -/
theorem S2star_eq_on_M0 {Y H H' P α : ℝ} (hP1 : 1 ≤ P) (hY : 0 ≤ Y)
    (hδ : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹)
    (hs : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1)
    (hδ' : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H' / P)⁻¹)
    (hs' : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H' / P)⁻¹) < 1)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P) :
    S2star Y H P α = S2star Y H' P α := by
  have hP : 0 < P := by linarith
  have hδ0 : 0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹ := by positivity
  have h1 : (Y * P ^ (-2 : ℤ) / P)⁻¹ < 1 := by
    have hb : 0 ≤ (H / P)⁻¹ := hδ0.trans hδ
    nlinarith
  rw [Ioc_inter_majorArcs_eq_arcs hP1 h1] at hα
  simp only [Set.mem_iUnion, exists_prop] at hα
  obtain ⟨v, hv, -, harc⟩ := hα
  rw [Task768e.S2star_on_arc hv hδ hs harc, Task768e.S2star_on_arc hv hδ' hs' harc]

/-- PROVED. Page 7 display 28, first term: termA does not depend on the block
length under the arc width conditions. -/
theorem termA_eq_of_widths {X Y H H' P : ℝ} (hP1 : 1 ≤ P) (hY : 0 ≤ Y)
    (hδ : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹)
    (hs : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1)
    (hδ' : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H' / P)⁻¹)
    (hs' : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H' / P)⁻¹) < 1) (n : ℕ) :
    termA X Y H P n = termA X Y H' P n := by
  unfold termA
  apply setIntegral_congr_fun (measurableSet_Ioc.inter (measurableSet_majorArcs _ _))
  intro α hα
  simp only
  rw [S1star_eq_on_M0 hP1 hY hδ hs hδ' hs' hα, S2star_eq_on_M0 hP1 hY hδ hs hδ' hs' hα]

/-- PROVED. Page 7 display 28, fourth term: termD does not depend on the block
length under the arc width conditions. -/
theorem termD_eq_of_widths {X Y H H' P : ℝ} (hP1 : 1 ≤ P) (hY : 0 ≤ Y)
    (hδ : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹)
    (hs : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1)
    (hδ' : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H' / P)⁻¹)
    (hs' : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H' / P)⁻¹) < 1) (n : ℕ) :
    termD X Y H P n = termD X Y H' P n := by
  unfold termD
  apply setIntegral_congr_fun (measurableSet_Ioc.inter (measurableSet_majorArcs _ _))
  intro α hα
  simp only
  rw [S1star_eq_on_M0 hP1 hY hδ hs hδ' hs' hα, S2star_eq_on_M0 hP1 hY hδ hs hδ' hs' hα]

/-! ### Pointwise bounds on the residue range -/

/-! The pointwise shape of displays 20, 24, 26 and 27 on the residue range: for X
large, every block length between X^(1-ε) and Y P^(-4) and every n, the term is
at most C sqrt Y P^(-1/4). Written out in each statement, so that the file adds
no Prop valued definition. -/

/-- PROVED. Page 7 display 27 on the residue range, for every ε in (0, 5/6]:
termA is independent of the block length on M0, and the block length Y P^(-4)
is covered by Task768e.termA_main_of_lower_bound. -/
theorem termA_residue_pointwise (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) (hε56 : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ 3 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (1 - ε) < H → H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ, ‖termA X (windowY X ε) H (Real.log X ^ B) n -
        series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
        C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, X1, hC, hbound⟩ := termA_main_of_lower_bound B hB ε hε hε56
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp (residue_range_eventually B ε hB hε hε56)
  refine ⟨C, max X1 (max X2 3), hC, le_max_of_le_right (le_max_right _ _), ?_⟩
  intro X H hX hlo hhi n
  obtain ⟨hX3, hPY, hP2, -⟩ := hX2 X (le_of_max_le_left (le_of_max_le_right hX))
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3
  set P := Real.log X ^ B with hPdef
  set Y := windowY X ε with hYdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hP : 0 < P := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith)
  have hP46 : P ^ (4 : ℕ) ≤ P ^ (6 : ℕ) := pow_le_pow_right₀ hP1 (by norm_num)
  have h2P4 : 2 * P ^ (4 : ℕ) < Y := by linarith
  have h2P6 : 2 * P ^ (6 : ℕ) < Y := hPY
  have hP24 : P ^ (-4 : ℤ) ≤ P ^ (-2 : ℤ) := zpow_le_zpow_right₀ hP1 (by norm_num)
  have hH : 2 * P ^ (2 : ℕ) < H := hP2.trans hlo
  have hHY : H ≤ Y * P ^ (-2 : ℤ) := hhi.trans (mul_le_mul_of_nonneg_left hP24 (by linarith))
  obtain ⟨hδ, hs⟩ := widths_of_range hP1 h2P4 hH hHY
  have hH' : 2 * P ^ (2 : ℕ) < Y * P ^ (-4 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    calc 2 * P ^ (2 : ℕ) * P ^ (4 : ℕ) = 2 * P ^ (6 : ℕ) := by ring
      _ < Y := by linarith
  have hHY' : Y * P ^ (-4 : ℤ) ≤ Y * P ^ (-2 : ℤ) :=
    mul_le_mul_of_nonneg_left hP24 (by linarith)
  obtain ⟨hδ', hs'⟩ := widths_of_range hP1 h2P4 hH' hHY'
  have hlo' : X ^ (7 / 18 : ℝ) * P ^ (-4 : ℤ) ≤ Y * P ^ (-4 : ℤ) := by
    refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hP.le _)
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have heq := termA_eq_of_widths (X := X) hP1 (by linarith) hδ hs hδ' hs' n
  rw [heq]
  exact hbound X (Y * P ^ (-4 : ℤ)) (le_of_max_le_left hX) hlo' le_rfl n

/-- Page 6 display 26 on the residue range, CONDITIONAL ON the existing LEAF
Task768e.leaf_termD_low_theta: termD is independent of the block length on M0,
and the block length Y P^(-4) lies in the range of that leaf. -/
theorem termD_residue_pointwise (B ε : ℝ) (hB : 0 < B) (hε : 11 / 24 ≤ ε)
    (hε56 : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ 3 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (1 - ε) < H → H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ, ‖termD X (windowY X ε) H (Real.log X ^ B) n‖ ≤
        C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  have hε0 : 0 < ε := by linarith
  obtain ⟨C, X1, hC, hD⟩ := leaf_termD_low_theta B hB ε hε0 hε56 (1 / 12) (by norm_num)
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp (residue_range_eventually B ε hB hε0 hε56)
  refine ⟨C, max X1 (max X2 3), hC, le_max_of_le_right (le_max_right _ _), ?_⟩
  intro X H hX hlo hhi n
  obtain ⟨hX3, hPY, hP2, -⟩ := hX2 X (le_of_max_le_left (le_of_max_le_right hX))
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hXgt : 1 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3
  set P := Real.log X ^ B with hPdef
  set Y := windowY X ε with hYdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hP : 0 < P := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith)
  have hP46 : P ^ (4 : ℕ) ≤ P ^ (6 : ℕ) := pow_le_pow_right₀ hP1 (by norm_num)
  have h2P4 : 2 * P ^ (4 : ℕ) < Y := by linarith
  have h2P6 : 2 * P ^ (6 : ℕ) < Y := hPY
  have hP24 : P ^ (-4 : ℤ) ≤ P ^ (-2 : ℤ) := zpow_le_zpow_right₀ hP1 (by norm_num)
  have hH : 2 * P ^ (2 : ℕ) < H := hP2.trans hlo
  have hHY : H ≤ Y * P ^ (-2 : ℤ) := hhi.trans (mul_le_mul_of_nonneg_left hP24 (by linarith))
  obtain ⟨hδ, hs⟩ := widths_of_range hP1 h2P4 hH hHY
  have hH' : 2 * P ^ (2 : ℕ) < Y * P ^ (-4 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    calc 2 * P ^ (2 : ℕ) * P ^ (4 : ℕ) = 2 * P ^ (6 : ℕ) := by ring
      _ < Y := by linarith
  have hHY' : Y * P ^ (-4 : ℤ) ≤ Y * P ^ (-2 : ℤ) :=
    mul_le_mul_of_nonneg_left hP24 (by linarith)
  obtain ⟨hδ', hs'⟩ := widths_of_range hP1 h2P4 hH' hHY'
  have hlo' : Y ^ (2 / 3 + 1 / 12 : ℝ) * P ^ (-4 : ℤ) ≤ Y * P ^ (-4 : ℤ) := by
    refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hP.le _)
    calc Y ^ (2 / 3 + 1 / 12 : ℝ) ≤ Y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      _ = Y := Real.rpow_one Y
  have hmid' : Y * P ^ (-4 : ℤ) < X ^ (7 / 18 + ε) * P ^ (-4 : ℤ) := by
    refine mul_lt_mul_of_pos_right ?_ (zpow_pos hP _)
    rw [hYdef]
    unfold windowY
    exact Real.rpow_lt_rpow_of_exponent_lt hXgt (by linarith)
  have heq := termD_eq_of_widths (X := X) hP1 (by linarith) hδ hs hδ' hs' n
  rw [heq]
  exact (inner_prime_correction_norm_le X Y (Y * P ^ (-4 : ℤ)) P n).trans
    (hD X (Y * P ^ (-4 : ℤ)) (le_of_max_le_left hX) hlo' hmid' le_rfl)

/-- PROVED. Page 6 display 24 on the residue range with narrow arcs, ε < 17/30:
there X^(1-ε) exceeds 4 sqrt Y P for large X, so the arcs of M are narrower
than 1/(4 sqrt Y) and Task768e.outer_square_model_mean_square_of_width applies. -/
theorem termC_residue_pointwise_narrow (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε17 : ε < 17 / 30) :
    ∃ C X0 : ℝ, 0 < C ∧ 3 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (1 - ε) < H → H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ, ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ≤
        C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  have hε56 : ε ≤ 5 / 6 := by linarith
  obtain ⟨D, hD, hE⟩ := outer_square_model_mean_square_of_width B ε hB hε hε56
  have hgap : (0 : ℝ) < 17 / 24 - 5 * ε / 4 := by linarith
  have hw := (isLittleO_log_rpow_rpow_atTop B hgap).bound (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp hE
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp (residue_range_eventually B ε hB hε hε56)
  obtain ⟨X3, hX3⟩ := Filter.eventually_atTop.mp hw
  refine ⟨Real.sqrt (2 * D), max X1 (max X2 (max X3 3)), Real.sqrt_pos.2 (by positivity),
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _)), ?_⟩
  intro X H hX hlo hhi n
  have hXa : X1 ≤ X := le_of_max_le_left hX
  have hXb : X2 ≤ X := le_of_max_le_left (le_of_max_le_right hX)
  have hXc : X3 ≤ X := le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hX))
  obtain ⟨hX3', hPY, hP2, -⟩ := hX2 X hXb
  have hXpos : 0 < X := by linarith
  have hX1' : 1 ≤ X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3'
  have hL : 0 < Real.log X := by linarith
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 hB.le
  have hP : 0 < Real.log X ^ B := by linarith
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow hX1' (by linarith)
  have hYX : windowY X ε ≤ X := by
    change X ^ (7 / 12 + ε / 2 : ℝ) ≤ X
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1' (by linarith : 7 / 12 + ε / 2 ≤ 1)
  have hH : 2 * (Real.log X ^ B) ^ (2 : ℕ) < H := hP2.trans hlo
  have hHpos : 0 < H := by
    have : 0 < 2 * (Real.log X ^ B) ^ (2 : ℕ) := by positivity
    linarith
  have hPH : Real.log X ^ B / H ≤ 1 / (4 * Real.sqrt (windowY X ε)) := by
    have h := hX3 X hXc
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at h
    have hroot : Real.sqrt (windowY X ε) = X ^ (7 / 24 + ε / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      change (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (1 / 2 : ℝ) = _
      rw [← Real.rpow_mul hXpos.le]
      congr 1
      ring
    have hprod : 4 * Real.sqrt (windowY X ε) * Real.log X ^ B ≤ X ^ (1 - ε) := by
      rw [hroot]
      calc 4 * X ^ (7 / 24 + ε / 4 : ℝ) * Real.log X ^ B
          ≤ 4 * X ^ (7 / 24 + ε / 4 : ℝ) * (1 / 4 * X ^ (17 / 24 - 5 * ε / 4)) := by
            gcongr
        _ = X ^ (7 / 24 + ε / 4 : ℝ) * X ^ (17 / 24 - 5 * ε / 4) := by ring
        _ = X ^ (1 - ε) := by
            rw [← Real.rpow_add hXpos]
            congr 1
            ring
    have hsq : 0 < 4 * Real.sqrt (windowY X ε) := by
      have : 0 < Real.sqrt (windowY X ε) := Real.sqrt_pos.2 (by linarith)
      linarith
    rw [div_le_div_iff₀ hHpos hsq, one_mul]
    calc Real.log X ^ B * (4 * Real.sqrt (windowY X ε))
        = 4 * Real.sqrt (windowY X ε) * Real.log X ^ B := by ring
      _ ≤ X ^ (1 - ε) := hprod
      _ ≤ H := hlo.le
  exact prime_pair_integral_le (sub_nonneg.mpr hYX) hY1 Set.inter_subset_left
    (S2star (windowY X ε) H (Real.log X ^ B)) (Task768e.S2star_memLp_top _ _ _) hD.le
    (hX1 X hXa H hH hPH) hP n

/-! ### From a pointwise bound to the mean square in the shape of the target -/

/-- PROVED. The finite mean square over the interval of a pointwise bound
C sqrt Y P^(-1/4), when B is at least 6 A: the P saving absorbs the three
logarithms. -/
theorem mean_square_of_pointwise {X H Y L A B C : ℝ} (hX0 : 0 ≤ X) (hH1 : 1 ≤ H) (hY : 0 ≤ Y)
    (hL1 : 1 ≤ L) (hB : 6 * A ≤ B) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ C * Real.sqrt Y * (L ^ B) ^ (-(1 / 4 : ℝ))) :
    (∑ n ∈ intervalNumbers X H, ‖f n‖ ^ 2) ≤ 2 * C ^ 2 * H * Y / L ^ (3 * A) := by
  have hLpos : 0 < L := by linarith
  have hLB : 0 ≤ L ^ B := Real.rpow_nonneg hLpos.le _
  have hR : ((L ^ B) ^ (-(1 / 4 : ℝ))) ^ 2 ≤ (L ^ (3 * A))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLB, ← Real.rpow_mul hLpos.le,
      ← Real.rpow_neg hLpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    push_cast
    linarith
  have hc : ((intervalNumbers X H).card : ℝ) ≤ 2 * H := by
    rw [Task556b.intervalNumbers_eq_Ioc hX0]
    exact Task506aTask271a.interval_card_le hX0 hH1
  have hterm : ∀ n, ‖f n‖ ^ 2 ≤ C ^ 2 * Y * (L ^ (3 * A))⁻¹ := by
    intro n
    calc ‖f n‖ ^ 2 ≤ (C * Real.sqrt Y * (L ^ B) ^ (-(1 / 4 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hf n) 2
      _ = C ^ 2 * Y * ((L ^ B) ^ (-(1 / 4 : ℝ))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hY]
      _ ≤ C ^ 2 * Y * (L ^ (3 * A))⁻¹ := by gcongr
  calc (∑ n ∈ intervalNumbers X H, ‖f n‖ ^ 2)
      ≤ ∑ _n ∈ intervalNumbers X H, C ^ 2 * Y * (L ^ (3 * A))⁻¹ :=
        Finset.sum_le_sum (fun n _ => hterm n)
    _ = ((intervalNumbers X H).card : ℝ) * (C ^ 2 * Y * (L ^ (3 * A))⁻¹) := by simp
    _ ≤ 2 * H * (C ^ 2 * Y * (L ^ (3 * A))⁻¹) := by
        apply mul_le_mul_of_nonneg_right hc
        have : 0 ≤ (L ^ (3 * A))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hLpos.le _)
        positivity
    _ = 2 * C ^ 2 * H * Y / L ^ (3 * A) := by ring

/-- PROVED. A pointwise residue bound gives the mean square shape of the target
once B is at least 6 A, with η = 1/12. -/
theorem meanSquareShape_of_pointwise (F : ℝ → ℝ → ℝ → ℝ → ℕ → ℂ) (A B ε : ℝ)
    (hA : 2 ≤ A) (hB : 6 * A ≤ B) (hε : 0 < ε) (hε56 : ε ≤ 5 / 6)
    (hpt : ∃ C X0 : ℝ, 0 < C ∧ 3 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      X ^ (1 - ε) < H → H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ, ‖F X (windowY X ε) H (Real.log X ^ B) n‖ ≤
        C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ))) :
    ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖F X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  have hBpos : 0 < B := by linarith
  obtain ⟨C, X1, hC, hX1, hbound⟩ := hpt
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp (residue_range_eventually B ε hBpos hε hε56)
  refine ⟨1 / 12, by norm_num, 2 * C ^ 2, max X1 X2, by positivity,
    le_trans (by norm_num) (hX1.trans (le_max_left _ _)), ?_⟩
  intro X H hX hlo _ _ _ _ hθ
  obtain ⟨hX3, -, hP2, hYP⟩ := hX2 X (le_of_max_le_right hX)
  have hXpos : 0 < X := by linarith
  have hX1' : 1 ≤ X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3
  have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg hXpos.le _
  have hH1 : 1 ≤ H := by
    have h1 : (1 : ℝ) ≤ X ^ (1 - ε) := Real.one_le_rpow hX1' (by linarith)
    linarith
  have hhi : H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) := hθ.le.trans hYP
  exact mean_square_of_pointwise hXpos.le hH1 hY0 hL1 hB _
    (hbound X H (le_of_max_le_left hX) hlo hhi)

/-! ### The two new LEAFs -/

/-- LEAF: P0088 page 6 display 20 on the shorter residue below the written
theta2 range, as a mean square over the interval. Class HARD.
UNWRITTEN RESIDUE, OPEN, not a cited result. Gallagher's lemma with hypothesis
A2.2 at the arc width P/(qH); for H below sqrt Y P^4 the Cauchy route of
display 16 gives no saving, and the paper writes nothing there. -/
theorem leaf_P11_termB_residue_mean_square (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF: P0088 page 6 display 24 on the shorter residue below the written
theta2 range with wide arcs, 17/30 ≤ ε ≤ 5/6, as a mean square over the
interval. Class HARD. UNWRITTEN RESIDUE, OPEN, not a cited result. For these ε
the block length X^(1-ε) is below 4 sqrt Y P, so the arcs of M can be wider
than 1/sqrt Y, where the square model T2 of display 22 has no decay. -/
theorem leaf_P11_termC_wide_arcs_mean_square (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      17 / 30 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-! ### The four terms in the shape of the target -/

/-- PROVED. Display 27 on the residue range in the shape of the target. -/
theorem termA_residue_mean_square (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 11 / 24 ≤ ε → ε ≤ 5 / 6 →
      ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖termA X (windowY X ε) H (Real.log X ^ B) n -
              series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  refine ⟨6 * A, by linarith, ?_⟩
  intro B hB ε hlo hhi
  exact meanSquareShape_of_pointwise
    (fun X Y H P n => termA X Y H P n - series2 n P * (singInt X Y P n : ℂ)) A B ε hA hB
    (by linarith) hhi (termA_residue_pointwise B ε (by linarith) (by linarith) hhi)

/-- Display 26 on the residue range in the shape of the target, CONDITIONAL ON
Task768e.leaf_termD_low_theta. -/
theorem termD_residue_mean_square (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 11 / 24 ≤ ε → ε ≤ 5 / 6 →
      ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖termD X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  refine ⟨6 * A, by linarith, ?_⟩
  intro B hB ε hlo hhi
  exact meanSquareShape_of_pointwise (fun X Y H P n => termD X Y H P n) A B ε hA hB
    (by linarith) hhi (termD_residue_pointwise B ε (by linarith) hlo hhi)

/-- Display 24 on the residue range in the shape of the target: PROVED for
ε < 17/30, and CONDITIONAL ON leaf_P11_termC_wide_arcs_mean_square beyond. -/
theorem termC_residue_mean_square (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 11 / 24 ≤ ε → ε ≤ 5 / 6 →
      ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  obtain ⟨B1, hB1, hwide⟩ := leaf_P11_termC_wide_arcs_mean_square A hA
  refine ⟨max (6 * A) B1, lt_max_of_lt_left (by linarith), ?_⟩
  intro B hB ε hlo hhi
  have hB0 : 0 < B := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hB)
  by_cases hε17 : ε < 17 / 30
  · exact meanSquareShape_of_pointwise (fun X Y H P n => termC X Y H P n) A B ε hA
      ((le_max_left _ _).trans hB) (by linarith) hhi (termC_residue_pointwise_narrow B ε hB0 (by linarith) hε17)
  · exact hwide B ((le_max_right _ _).trans hB) ε (not_lt.mp hε17) hhi

/-- Display 20 on the residue range in the shape of the target, CONDITIONAL ON
leaf_P11_termB_residue_mean_square. -/
theorem termB_residue_mean_square (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 11 / 24 ≤ ε → ε ≤ 5 / 6 →
      ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) :=
  leaf_P11_termB_residue_mean_square A hA

/-! ### Assembly -/

/-- PROVED. Four term mean square inequality. -/
theorem norm_add_four_sq_le (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := norm_add₄_le
  have h0 : 0 ≤ ‖a + b + c + d‖ := norm_nonneg _
  calc ‖a + b + c + d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
          sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- PROVED. A smaller η keeps the upper block bound. -/
theorem block_lt_of_eta_le {X ε H η η' : ℝ} (hX : 1 ≤ X) (hε : 0 ≤ ε)
    (hη : η ≤ η') (h : H < windowY X ε ^ (2 / 3 + η)) : H < windowY X ε ^ (2 / 3 + η') := by
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow hX (by linarith)
  exact h.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))

/-- Exact twin of Task768r.leaf_low_H_residue_major_mean_square, assembled from
the four terms of display 28. PROVED pieces: the identity, display 27, and
display 24 for ε < 17/30. CONDITIONAL ON Task768e.leaf_termD_low_theta,
leaf_P11_termB_residue_mean_square and leaf_P11_termC_wide_arcs_mean_square. -/
theorem low_H_residue_major_mean_square_of_leaves (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖majorError X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  obtain ⟨BA, hBA, hmA⟩ := termA_residue_mean_square A hA
  obtain ⟨BB, hBB, hmB⟩ := termB_residue_mean_square A hA
  obtain ⟨BC, hBC, hmC⟩ := termC_residue_mean_square A hA
  obtain ⟨BD, hBD, hmD⟩ := termD_residue_mean_square A hA
  refine ⟨max (max BA BB) (max BC BD), lt_max_of_lt_left (lt_max_of_lt_left hBA), ?_⟩
  intro B hB ε hlo hhi
  have hBpos : 0 < B := lt_of_lt_of_le hBA (le_trans (le_max_left _ _) ((le_max_left _ _).trans hB))
  obtain ⟨ηA, hηA, CA, XA, hCA, hXA, hA'⟩ :=
    hmA B (le_trans (le_max_left _ _) ((le_max_left _ _).trans hB)) ε hlo hhi
  obtain ⟨ηB, hηB, CB, XB, hCB, hXB, hB'⟩ :=
    hmB B (le_trans (le_max_right _ _) ((le_max_left _ _).trans hB)) ε hlo hhi
  obtain ⟨ηC, hηC, CC, XC, hCC, hXC, hC'⟩ :=
    hmC B (le_trans (le_max_left _ _) ((le_max_right _ _).trans hB)) ε hlo hhi
  obtain ⟨ηD, hηD, CD, XD, hCD, hXD, hD'⟩ :=
    hmD B (le_trans (le_max_right _ _) ((le_max_right _ _).trans hB)) ε hlo hhi
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp
    (residue_range_eventually B ε hBpos (by linarith) hhi)
  set η := min (min ηA ηB) (min (min ηC ηD) (1 / 12)) with hηdef
  have hη : 0 < η := lt_min (lt_min hηA hηB) (lt_min (lt_min hηC hηD) (by norm_num))
  refine ⟨η, hη, 4 * (CA + CB + CC + CD), max (max XA XB) (max (max XC XD) X2),
    by positivity, hXA.trans (le_max_of_le_left (le_max_left _ _)), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hxA : XA ≤ X := le_of_max_le_left (le_of_max_le_left hX)
  have hxB : XB ≤ X := le_of_max_le_right (le_of_max_le_left hX)
  have hxC : XC ≤ X := le_of_max_le_left (le_of_max_le_left (le_of_max_le_right hX))
  have hxD : XD ≤ X := le_of_max_le_right (le_of_max_le_left (le_of_max_le_right hX))
  have hx2 : X2 ≤ X := le_of_max_le_right (le_of_max_le_right hX)
  obtain ⟨hX3, -, hP2, hYP⟩ := hX2 X hx2
  have hX1 : 1 ≤ X := by linarith
  have hε0 : 0 ≤ ε := by linarith
  have hθA := block_lt_of_eta_le hX1 hε0 (by
    simp only [hηdef]; exact (min_le_left _ _).trans (min_le_left _ _)) hθ
  have hθB := block_lt_of_eta_le hX1 hε0 (by
    simp only [hηdef]; exact (min_le_left _ _).trans (min_le_right _ _)) hθ
  have hθC := block_lt_of_eta_le hX1 hε0 (by
    simp only [hηdef]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hθ
  have hθD := block_lt_of_eta_le hX1 hε0 (by
    simp only [hηdef]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) hθ
  have hθ0 : H < windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) := block_lt_of_eta_le hX1 hε0 (by
    simp only [hηdef]; exact (min_le_right _ _).trans (min_le_right _ _)) hθ
  have hsA := hA' X H hxA hlow hHX hHY hH718 hshort hθA
  have hsB := hB' X H hxB hlow hHX hHY hH718 hshort hθB
  have hsC := hC' X H hxC hlow hHX hHY hH718 hshort hθC
  have hsD := hD' X H hxD hlow hHX hHY hH718 hshort hθD
  have hHpos : 0 < H := by
    have hL1 : 1 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact Real.exp_one_lt_three.le.trans hX3
    have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos (by linarith) _
    have : 0 < 2 * (Real.log X ^ B) ^ (2 : ℕ) := by positivity
    linarith
  have hhi : H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) := hθ0.le.trans hYP
  have hsplit : ∀ n : ℕ, majorError X (windowY X ε) H (Real.log X ^ B) n =
      (termA X (windowY X ε) H (Real.log X ^ B) n -
        series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)) +
      termB X (windowY X ε) H (Real.log X ^ B) n +
      termC X (windowY X ε) H (Real.log X ^ B) n +
      termD X (windowY X ε) H (Real.log X ^ B) n := fun n =>
    major_error_decomposition_pos hX3 hBpos hHpos hhi n
  calc (∑ n ∈ intervalNumbers X H,
        ‖majorError X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2)
      ≤ ∑ n ∈ intervalNumbers X H, 4 *
          (‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ^ 2 +
          ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2 +
          ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2 +
          ‖termD X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro n _
        rw [hsplit n]
        exact norm_add_four_sq_le _ _ _ _
    _ = 4 * ((∑ n ∈ intervalNumbers X H,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ^ 2) +
          (∑ n ∈ intervalNumbers X H, ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) +
          (∑ n ∈ intervalNumbers X H, ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) +
          (∑ n ∈ intervalNumbers X H, ‖termD X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
    _ ≤ 4 * (CA * H * windowY X ε / Real.log X ^ (3 * A) +
          CB * H * windowY X ε / Real.log X ^ (3 * A) +
          CC * H * windowY X ε / Real.log X ^ (3 * A) +
          CD * H * windowY X ε / Real.log X ^ (3 * A)) := by gcongr
    _ = 4 * (CA + CB + CC + CD) * H * windowY X ε / Real.log X ^ (3 * A) := by ring

end LeanLab.KumchevLiu2007.P11

#print axioms LeanLab.KumchevLiu2007.P11.residue_range_eventually
#print axioms LeanLab.KumchevLiu2007.P11.termA_eq_of_widths
#print axioms LeanLab.KumchevLiu2007.P11.termD_eq_of_widths
#print axioms LeanLab.KumchevLiu2007.P11.termA_residue_pointwise
#print axioms LeanLab.KumchevLiu2007.P11.termC_residue_pointwise_narrow
#print axioms LeanLab.KumchevLiu2007.P11.termD_residue_pointwise
#print axioms LeanLab.KumchevLiu2007.P11.termA_residue_mean_square
#print axioms LeanLab.KumchevLiu2007.P11.low_H_residue_major_mean_square_of_leaves
