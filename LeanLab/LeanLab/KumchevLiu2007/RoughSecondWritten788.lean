/-
P0088 page 11 Lemma 3.4, page 15 display 52 and page 7 hypothesis A2.3.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorWrittenEnergy874
import LeanLab.KumchevLiu2007.SPLIT_lemma34_second_sum_dyadic_b
import LeanLab.KumchevLiu2007.SPLIT_leaf_case1_small_D
import LeanLab.KumchevLiu2007.SPLIT_leaf_case2_middle_D

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Filter MeasureTheory Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 display 42. Recombining the weighted Type I blocks
gives the exact sealed short window estimate for the small divisor convolution. -/
theorem type_one_case_window_second_written_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Eq33RouteD.SplitB.leaf_lemma31_window A hA) := by
  exact Eq33RouteD.SplitB.leaf_lemma31_window A hA

end LeanLab.KumchevLiu2007.BlockSplit628

namespace LeanLab.KumchevLiu2007.Eq33RouteD

open Real Complex Filter MeasureTheory LeanLab.KumchevLiu2007 Task556a BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 15. The written-range mean square for one dyadic block of the second sum of display 52. -/
theorem lemma34_second_sum_dyadic (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + ε / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, hb⟩ := cofactor_dyadic_written_energy (A + 2) (by linarith)
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, h⟩ := hb B hB ε hε
  refine ⟨9 * C, X0, by positivity, by linarith, ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose M hM
  have hX3 := hX0.trans hX
  have hεhi := written_range_epsilon_le (by linarith : 1 < X) hlo hhi
  have hYX : windowY X ε ≤ X := by
    simpa only [windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
        (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hab : windowY X ε / 4 ≤ windowY X ε := by
    have hp : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
    linarith
  exact cofactorEnergy_of_dyadic hX3 hYX hab hC.le (h X H hX hlo hhi α q a hcop hqP hqQ hclose M hM)

end LeanLab.KumchevLiu2007.Eq33RouteD

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Filter MeasureTheory Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 15 display 52. The second rough sum on one dyadic prime block
has the required saving on the full clipped window. -/
theorem lemma34_second_sum_dyadic_written_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Eq33RouteD.lemma34_second_sum_dyadic A hA) := by
  exact Eq33RouteD.lemma34_second_sum_dyadic A hA

/-- P0088 page 11 display 42. The exact sealed small divisor leaf on the
written range follows by specializing the uniform dyadic estimate. -/
theorem second_dyadic_case_one_written_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Eq33RouteD.SplitB.leaf_case1_small_D A hA) := by
  exact Eq33RouteD.SplitB.leaf_case1_small_D A hA

/-- P0088 pages 11 and 12 display 42. The exact sealed large divisor leaf on the
written range follows by specializing the uniform dyadic estimate. -/
theorem second_dyadic_case_three_written_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Eq33RouteD.SplitB.leaf_case3_large_D A hA) := by
  exact Eq33RouteD.SplitB.leaf_case3_large_D A hA

/-- P0088 page 15 display 52. The sum of the dyadic prime blocks
costs at most nine times the square of the logarithm. -/
theorem cofactorEnergy_of_prime_blocks {X Y H α z Z C A : ℝ}
    (hX : 3 ≤ X) (hY : 0 ≤ Y) (hZ : Z ≤ X) (hC : 0 ≤ C)
    (hblock : ∀ M : ℝ, 1 ≤ M →
      cofactorEnergy Y H α (Y / 4) Y
        (fun n => ∑ p ∈ cofactorPrimes z Z M n, roughWeight z (n / p)) ≤
          C * H ^ 2 / Real.log X ^ (A + 2)) :
    cofactorEnergy Y H α (Y / 4) Y
      (fun n => ∑ p ∈ (Finset.range (n + 1)).filter
        (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z ∧ p ∣ n),
          roughWeight z (n / p)) ≤ (9 * C) * H ^ 2 / Real.log X ^ A := by
  obtain ⟨J, hJ, hJL⟩ := cofactor_dyadic_count hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  let w (j n : ℕ) := ∑ p ∈ cofactorPrimes z Z ((2 : ℝ) ^ j) n, roughWeight z (n / p)
  have hw (n : ℕ) :
      (∑ p ∈ (Finset.range (n + 1)).filter
        (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z ∧ p ∣ n),
          roughWeight z (n / p)) = ∑ j ∈ Finset.range J, w j n := by
    unfold w cofactorPrimes
    refine dyadic_partition _ J _ fun p hp => ?_
    obtain ⟨_, hpp, _, hpZ, _⟩ := Finset.mem_filter.mp hp
    exact ⟨hpp.ne_zero, by exact_mod_cast hpZ.trans (hZ.trans_lt hJ)⟩
  let χ (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hDy := dyadic_mean_square_le (squareWindow Y) J w χ H (Y / 4) Y
    (C * H ^ 2 / Real.log X ^ (A + 2)) (by linarith)
    (fun j _ => hblock ((2 : ℝ) ^ j) (one_le_pow₀ (by norm_num)))
  unfold cofactorEnergy quadraticEnergy
  simp_rw [hw]
  refine hDy.trans ?_
  have h9 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) J) hJL 2
  refine (mul_le_mul_of_nonneg_right h9 (by positivity)).trans_eq ?_
  rw [mul_pow, Real.rpow_add hL, Real.rpow_two]
  field_simp
  ring

/-- P0088 page 15 display 52. Recombine the dyadic prime blocks. -/
theorem lemma34_second_sum_written_clean (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ (Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m),
              roughWeight (windowY X ε ^ (1 / 6 + ε / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B2, hB2, h2⟩ := lemma34_second_sum_dyadic_written_clean (A + 2) (by linarith)
  refine ⟨B2, hB2, fun B hB ε hε => ?_⟩
  have hBpos : 0 < B := hB2.trans_le hB
  obtain ⟨C, X0, hC, hX0, k⟩ := h2 B hB ε hε
  refine ⟨9 * C, max X0 3, by positivity, hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hH hHX α q a hcop hqP hqQ hclose
  have hXa : X0 ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hε1 := written_range_epsilon_le hX1 hH hHX
  have hY0 : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos (by linarith) _
  have hz0X : windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ X := by
    have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 hBpos.le
    have hw : (Real.log X ^ B) ^ (-2 : ℤ) ≤ 1 := by
      rw [zpow_neg]
      exact inv_le_one_of_one_le₀ (one_le_zpow₀ hP1 (by norm_num))
    have hY4 : windowY X ε ^ (1 / 4 : ℝ) ≤ X := by
      rw [windowY, ← Real.rpow_mul (by linarith)]
      calc
        X ^ ((7 / 12 + ε / 2) * (1 / 4)) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
        _ = X := Real.rpow_one X
    have hY4' : 0 ≤ windowY X ε ^ (1 / 4 : ℝ) := Real.rpow_nonneg hY0.le _
    calc
      _ ≤ windowY X ε ^ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hw hY4'
      _ ≤ X := by linarith
  exact cofactorEnergy_of_prime_blocks hX3 hY0.le hz0X hC.le
    (k X H hXa hH hHX α q a hcop hqP hqQ hclose)

end LeanLab.KumchevLiu2007.BlockSplit628

namespace LeanLab.KumchevLiu2007.Task556a

open Real Filter MeasureTheory BlockSplit628 Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. P0088 page 11 Lemma 3.4, applied to the two sums of page 15
display 52. The conclusion is precisely the rough weight A2.3 of page 7.
The written range is page 16 after display 55. The two specialized bilinear
estimates, Buchstab identity and parameter conversion remain within this leaf. -/
theorem lemma34_rough_minor_input (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := lemma34_first_sum_written_clean A hA
  obtain ⟨B2, hB2, h2⟩ := lemma34_second_sum_written_clean A hA
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, fun B hB ε hε => ?_⟩
  have hBpos : 0 < B := (lt_max_of_lt_left hB1).trans_le hB
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B ((le_max_left _ _).trans hB) ε hε
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B ((le_max_right _ _).trans hB) ε hε
  obtain ⟨X3, hX3, k3⟩ := display52_identity B ε hBpos hε
  obtain ⟨X4, hX4, k4⟩ := logPower_le_H B ε hε
  refine ⟨2 * C1 + 2 * C2, max X1 (max X2 (max X3 X4)), by positivity,
    hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hH hHX α hα
  have hXa : X1 ≤ X := (le_max_left _ _).trans hX
  have hXb : X2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXc : X3 ≤ X :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hXd : X4 ≤ X :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hX2 : 2 ≤ X := hX1.trans hXa
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hY : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos (by linarith) _
  have hq : 0 ≤ H ^ 2 / Real.log X ^ A := by positivity
  obtain ⟨q, a, hcop, hqP, hqQ, hclose⟩ :=
    minor_arc_dirichlet (Real.rpow_pos_of_pos hL B) (k4 X H hXd hH) hα
  have e1 := k1 X H hXa hH hHX α q a hcop hqP hqQ hclose
  have e2 := k2 X H hXb hH hHX α q a hcop hqP hqQ hclose
  unfold roughShortSum
  by_cases hz : windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤
      windowY X ε ^ (1 / 6 + ε / 2)
  · refine (e1 _ hz).trans ?_
    have hr : C1 * H ^ 2 / Real.log X ^ A = C1 * (H ^ 2 / Real.log X ^ A) := by ring
    have hr' : (2 * C1 + 2 * C2) * H ^ 2 / Real.log X ^ A =
        (2 * C1 + 2 * C2) * (H ^ 2 / Real.log X ^ A) := by ring
    rw [hr, hr']
    exact mul_le_mul_of_nonneg_right (by linarith) hq
  · have hid := k3 X hXc (not_le.mp hz).le
    refine (short_sum_sub_mean_square_le (squareWindow (windowY X ε)) _ _ _
      (fun m : ℕ => (fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) : ℂ))
      H _ _ _ _ (by linarith) hid (e1 _ le_rfl) e2).trans ?_
    apply le_of_eq
    ring

end LeanLab.KumchevLiu2007.Task556a

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- P0088 page 7 hypothesis A2.3 and page 15 display 52 on the complete written window. -/
theorem lemma34_rough_minor_input_written_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Task556a.lemma34_rough_minor_input A hA) := by
  exact Task556a.lemma34_rough_minor_input A hA

end LeanLab.KumchevLiu2007.BlockSplit628

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SplitB

/-- The split statement is character for character the parent leaf. -/
example : type_of% @leaf_case1_small_D := leaf_case1_small_D_split

/-- The split statement is character for character the parent leaf. -/
example : type_of% @leaf_case2_middle_D := leaf_case2_middle_D_split

end LeanLab.KumchevLiu2007.Eq33RouteD.SplitB
