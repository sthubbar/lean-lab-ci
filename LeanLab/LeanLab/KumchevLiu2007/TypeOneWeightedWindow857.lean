import LeanLab.KumchevLiu2007.TypeOneSquareWindowWeighted788
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.InteriorHalvesAux

/-!
P0088 page 10 Lemma 3.1 and page 11 display 42.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.1 and page 11 display 42. The weighted Type I
bound on the full clipped window uses a local logarithmic length margin. -/
theorem type_one_weighted_square_blocks_at_margin (A : ℝ) (hA : 0 < A) :
    ∃ B0 C : ℝ, 0 < B0 ∧ 0 < C ∧ ∀ B : ℝ, B0 ≤ B →
      ∀ X Y H : ℝ, 4 ≤ Real.log X → 1 ≤ Y → Y ≤ X →
        Real.sqrt Y * Real.log X ^ (A + 15) ≤ H → H ≤ X →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ R : ℝ, 1 ≤ R → R * Real.log X ^ B ≤ 2 * Y ^ (1 / 4 : ℝ) →
        ∀ w : ℕ → ℂ, (∀ n, n ≠ 0 → ‖w n‖ ≤ (n.divisors.card : ℝ)) →
        quadraticEnergy (squareWindow Y) H α (Y / 4) Y
          (cofactorTypeIWeight R w) ≤ C * H ^ 2 / Real.log X ^ A := by
  let B0 : ℝ := 2 * A + (2 ^ (2 * 5) : ℕ) + 2
  let C : ℝ := 2 * 4 ^ (15 : ℕ) + 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))
  refine ⟨B0, C + C, by dsimp [B0]; positivity, by dsimp [C]; positivity, ?_⟩
  intro B hB X Y H hLX hY hYX hHmargin hHX α q a hcop hqlo hqhi hdir R hR hRcap w hw
  let L := Real.log X
  let P := L ^ B
  let P' := L ^ (B - 1)
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hP' : 0 < P' := Real.rpow_pos_of_pos hL0 _
  have hEqP : P' * L = P := by
    dsimp only [P, P']
    calc
      L ^ (B - 1) * L = L ^ (B - 1) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = L ^ B := by rw [← Real.rpow_add hL0, sub_add_cancel]
  have hB' : 2 * A + (2 ^ (2 * 5) : ℕ) + 1 ≤ B - 1 := by
    norm_num [B0] at hB ⊢
    linarith
  have hPP' : P' ≤ P := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hH0 : 0 ≤ H := (by positivity : 0 ≤ Real.sqrt Y * L ^ (A + 15)).trans hHmargin
  have hCut : R ≤ (Y / 4) ^ (1 / 4 : ℝ) / P' := by
    apply (le_div_iff₀ hP').2
    have hMul : (R * P') * L ≤ 2 * Y ^ (1 / 4 : ℝ) := by rwa [mul_assoc, hEqP]
    have hHalf : (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        _ = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    calc
      _ ≤ 1 / 2 * Y ^ (1 / 4 : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hLX (show 0 ≤ R * P' by positivity)]
      _ ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hHalf (by positivity)
      _ = _ := by rw [show Y / 4 = (1 / 4 : ℝ) * Y by ring,
          Real.mul_rpow (show 0 ≤ (1 / 4 : ℝ) by norm_num) (show 0 ≤ Y by linarith)]
  have hq : 0 < q := by exact_mod_cast hP.trans hqlo
  have hQR : (q : ℝ) ≤ H / P' :=
    hqhi.trans (div_le_div_of_nonneg_left hH0 hP' hPP')
  have half (x : ℝ) (hx : Y / 4 ≤ x) :
      quadraticEnergy (squareWindow Y) H α x (2 * x) (cofactorTypeIWeight R w) ≤ C * H ^ 2 / L ^ A :=
    type_one_square_window_weighted_energy A (B - 1) X Y x H α R q a hA.le hB' (by linarith)
      hY hYX hx hHmargin hHX hR
      (hCut.trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by linarith) hx (by norm_num)) hP'.le))
      hcop (hPP'.trans hqlo.le) hQR (display41_of_minor hq hqhi hdir).le w hw
  have hLeft := half (Y / 4) le_rfl
  have hRight := half (Y / 2) (by linarith)
  rw [show 2 * (Y / 4) = Y / 2 by ring] at hLeft
  rw [show 2 * (Y / 2) = Y by ring] at hRight
  let f (n : ℕ) : ℂ := cofactorTypeIWeight R w n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hLI := short_sum_sq_intervalIntegrable (squareWindow Y) f H (Y / 4) (Y / 2)
  have hRI := short_sum_sq_intervalIntegrable (squareWindow Y) f H (Y / 2) Y
  unfold quadraticEnergy at hLeft hRight ⊢
  change (∫ t in Y / 4..Y, ‖∑ n ∈ (squareWindow Y).filter
    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H), f n‖ ^ 2) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hLI hRI]
  exact (add_le_add hLeft hRight).trans_eq (by dsimp [L]; ring)

/-- P0088 page 10 Lemma 3.1 and page 11 display 42 on the two clipped
halves. The divisor bounded convolution and the fixed cutoff constant fit
the shifted logarithmic budget on the full block. -/
theorem type_one_weighted_square_blocks (A : ℝ) (hA : 0 < A) :
    ∃ B0 C : ℝ, 0 < B0 ∧ 0 < C ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H → H ≤ X →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ R : ℝ, 1 ≤ R → R * Real.log X ^ B ≤ 2 * windowY X ε ^ (1 / 4 : ℝ) →
        ∀ w : ℕ → ℂ, (∀ n, n ≠ 0 → ‖w n‖ ≤ (n.divisors.card : ℝ)) →
        quadraticEnergy (squareWindow (windowY X ε)) H α (windowY X ε / 4) (windowY X ε)
          (cofactorTypeIWeight R w) ≤ C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, C, hB0, hC, h⟩ := type_one_weighted_square_blocks_at_margin A hA
  refine ⟨B0, C, hB0, hC, ?_⟩
  intro B hB ε hε hεhi
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (A + 15 + 4 * B) (7 / 72) 1 (by norm_num) zero_lt_one)
  refine ⟨max T (Real.exp 4), ?_, ?_⟩
  · exact (by linarith [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans (le_max_right _ _)
  intro X H hX hlo hHX α q a hcop hqlo hqhi hdir R hR hRcap w hw
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  have hXe := (le_max_right T (Real.exp 4)).trans hX
  have hX1 : 1 ≤ X := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)).trans hXe
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  have hLX : 4 ≤ L := (Real.le_log_iff_exp_le hX0).2 hXe
  have hL0 : 0 < L := by linarith
  have hY : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith)
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hP : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hHmargin : Real.sqrt Y * L ^ (A + 15) ≤ H := by
    have hsY : Real.sqrt Y = X ^ (7 / 24 + ε / 4) := by
      dsimp only [Y, windowY]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
      congr 1
      ring
    have hLog : L ^ (A + 15 + 4 * B) ≤ X ^ (7 / 72 : ℝ) := by
      simpa only [L, one_mul] using hT X ((le_max_left _ _).trans hX)
    have hLP : L ^ (A + 15) * P ^ (4 : ℕ) = L ^ (A + 15 + 4 * B) := by
      dsimp only [P]
      rw [← Real.rpow_mul_natCast hL0.le, ← Real.rpow_add hL0]
      congr 1
      push_cast
      ring
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at hlo
    refine ((le_div_iff₀ (pow_pos hP 4)).2 ?_).trans hlo
    rw [mul_assoc, hLP]
    calc
      _ ≤ Real.sqrt Y * X ^ (7 / 72 : ℝ) := mul_le_mul_of_nonneg_left hLog (Real.sqrt_nonneg _)
      _ = X ^ (7 / 24 + ε / 4 + 7 / 72) := by rw [hsY, Real.rpow_add hX0 (7 / 24 + ε / 4) (7 / 72)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  exact h B hB X Y H hLX hY hYX hHmargin hHX α q a hcop hqlo hqhi hdir R hR hRcap w hw

end LeanLab.KumchevLiu2007.BlockSplit628
