/- AI wrote this Lean code. Goldbach is open.
Nonempty parameter ranges for P0088 page 4 displays 14 and 15
and the block geometry after page 15 display 52. -/
import LeanLab.KumchevLiu2007.Block628
import LeanLab.KumchevLiu2007.MajorCutBase686
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
namespace LeanLab.KumchevLiu2007.Task686
open Real Filter Task556a

set_option maxHeartbeats 800000 in
theorem edge_parameters_nonempty (B ε R : ℝ) (hB : 0 < B) (hε : 0 < ε) (hε' : ε < 1 / 6) :
    ∃ X H M : ℝ, ∃ q : ℕ, 3 ≤ X ∧ R ≤ X ∧ 2 ≤ H ∧
      X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H ∧
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) ∧
      1 ≤ M ∧ M < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
      windowY X ε ^ (1 / 6 + ε / 2) < 2 * M ∧
      1 ≤ q ∧ Real.log X ^ B < (q : ℝ) ∧ (q : ℝ) ≤ H / Real.log X ^ B ∧
      IsCoprime (1 : ℤ) (q : ℤ) ∧
      |(q : ℝ) * (1 / (q : ℝ)) - 1| < (H / Real.log X ^ B)⁻¹ ∧
      (1 : ℝ) ≤ Real.log X ^ B := by
  let γ : ℝ := 7 / 12 + ε / 2
  let δ : ℝ := γ * (1 / 12 - ε / 2)
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hδ : 0 < δ := mul_pos hγ (by linarith)
  have e6 := (isLittleO_log_rpow_rpow_atTop (6 * B) hγ).bound (by norm_num : (0 : ℝ) < 1 / 2)
  have e2 := (isLittleO_log_rpow_rpow_atTop (2 * B) hδ).bound (by norm_num : (0 : ℝ) < 1 / 2)
  have eL := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have eP := ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  obtain ⟨X, hXR, hL, hP2, hp6, hp2⟩ :=
    ((eventually_ge_atTop (max R 3)).and (eL.and (eP.and (e6.and e2)))).exists
  have hX3 : 3 ≤ X := (le_max_right R 3).trans hXR
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  let H := Y * P ^ (-4 : ℤ)
  let M := Y ^ (1 / 6 + ε / 2)
  let q := ⌈P⌉₊ + 1
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hPpos : 0 < P := Real.rpow_pos_of_pos hLpos _
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 hγ.le
  have hP6 : P ^ 6 = L ^ (6 * B) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    congr 1
    push_cast
    ring
  have hP2eq : P ^ 2 = L ^ (2 * B) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    congr 1
    push_cast
    ring
  have h6 : 2 * P ^ 6 ≤ Y := by
    change ‖L ^ (6 * B)‖ ≤ (1 / 2 : ℝ) * ‖Y‖ at hp6
    have hp6' : L ^ (6 * B) ≤ (1 / 2 : ℝ) * Y := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos _),
        abs_of_pos hYpos] using hp6
    rw [← hP6] at hp6'
    linarith
  have h2 : P ^ 2 < Y ^ (1 / 12 - ε / 2) := by
    change ‖L ^ (2 * B)‖ ≤ (1 / 2 : ℝ) * ‖X ^ δ‖ at hp2
    have hp2' : L ^ (2 * B) ≤ (1 / 2 : ℝ) * X ^ δ := by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos _),
        abs_of_pos (Real.rpow_pos_of_pos hXpos _)] using hp2
    have hpow : X ^ δ = Y ^ (1 / 12 - ε / 2) := by
      dsimp [δ, Y, windowY, γ]
      rw [← Real.rpow_mul hXpos.le]
    rw [← hP2eq, hpow] at hp2'
    have hpos := Real.rpow_pos_of_pos hYpos (1 / 12 - ε / 2)
    linarith
  have hHpos : 0 < H := mul_pos hYpos (zpow_pos hPpos _)
  have hHeq : H = Y / P ^ 4 := by dsimp [H]; rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hPP : P * (P + 2) ≤ 2 * P ^ 2 := by change 2 ≤ P at hP2; nlinarith
  have hbudget : P * (P + 2) ≤ H := by
    rw [hHeq, le_div_iff₀ (pow_pos hPpos 4)]
    calc P * (P + 2) * P ^ 4 ≤ (2 * P ^ 2) * P ^ 4 :=
        mul_le_mul_of_nonneg_right hPP (pow_nonneg hPpos.le _)
      _ = 2 * P ^ 6 := by ring
      _ ≤ Y := h6
  have hH2 : 2 ≤ H := by change 2 ≤ P at hP2; nlinarith
  have hlo : X ^ (7 / 18 + ε) * P ^ (-4 : ℤ) ≤ H := by
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (zpow_pos hPpos _))
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hMpos : 0 < M := Real.rpow_pos_of_pos hYpos _
  have hM1 : 1 ≤ M := Real.one_le_rpow hY1 (by linarith)
  have hMprod : M * Y ^ (1 / 12 - ε / 2) = Y ^ (1 / 4 : ℝ) := by
    dsimp [M]
    rw [← Real.rpow_add hYpos]
    congr 1
    ring
  have hM0 : M < Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hPpos 2)]
    exact (mul_lt_mul_of_pos_left h2 hMpos).trans_eq hMprod
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq1)
  have hqP : P < (q : ℝ) := by
    have h := Nat.le_ceil P
    dsimp [q]
    push_cast
    linarith
  have hqle : (q : ℝ) ≤ P + 2 := by
    have h := Nat.ceil_lt_add_one hPpos.le
    dsimp [q]
    push_cast
    linarith
  have hqH : (q : ℝ) ≤ H / P := by
    rw [le_div_iff₀ hPpos]
    have h := mul_le_mul_of_nonneg_left hqle hPpos.le
    nlinarith
  have hclose : |(q : ℝ) * (1 / (q : ℝ)) - 1| < (H / P)⁻¹ := by
    rw [mul_one_div_cancel (ne_of_gt hqpos), sub_self, abs_zero]
    positivity
  refine ⟨X, H, M, q, hX3, (le_max_left R 3).trans hXR, hH2, hlo, le_rfl,
    hM1, hM0, ?_, hq1, hqP, hqH, isCoprime_one_left, hclose, ?_⟩
  · change M < 2 * M
    linarith
  · change 2 ≤ P at hP2
    linarith


example (R : ℝ) : ∃ X H : ℝ, 3 ≤ X ∧ R ≤ X ∧ 2 ≤ H ∧
    X ^ (7 / 18 + (1 / 10 : ℝ)) * (Real.log X ^ (1 : ℝ)) ^ (-4 : ℤ) ≤ H ∧
    H ≤ windowY X (1 / 10) * (Real.log X ^ (1 : ℝ)) ^ (-4 : ℤ) ∧
    (1 : ℝ) ∈ Set.Ioc 0 1 ∩ majorArcs
      (windowY X (1 / 10) * (Real.log X ^ (1 : ℝ)) ^ (-2 : ℤ)) (Real.log X ^ (1 : ℝ)) := by
  obtain ⟨X, H, hX, hR, hH, hlo, hhi⟩ :=
    Task628.block_range_nonempty 1 (1 / 10) R (by norm_num) (by norm_num)
  have hXpos : 0 < X := by linarith
  have hP1 : 1 ≤ Real.log X ^ (1 : ℝ) := by
    rw [Real.rpow_one, Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX
  have hP : 0 < Real.log X ^ (1 : ℝ) := by linarith
  have hY : 0 < windowY X (1 / 10) := Real.rpow_pos_of_pos hXpos _
  refine ⟨X, H, hX, hR, hH, hlo, hhi, ⟨by norm_num, by norm_num⟩, ?_⟩
  refine ⟨1, by norm_num, by simpa using hP1, 1, by norm_num, ?_⟩
  simp only [Nat.cast_one, Int.cast_one, one_mul, sub_self, abs_zero]
  positivity

example : type_of% (edge_parameters_nonempty 2 (1 / 10) 100 (by norm_num) (by norm_num) (by norm_num)) :=
  edge_parameters_nonempty 2 (1 / 10) 100 (by norm_num) (by norm_num) (by norm_num)

end LeanLab.KumchevLiu2007.Task686
#print axioms LeanLab.KumchevLiu2007.Task686.edge_parameters_nonempty
