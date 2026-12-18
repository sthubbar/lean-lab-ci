/-
P0088 page 7 hypothesis A2.3 and page 15 display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.RoughSecondWritten788
import LeanLab.KumchevLiu2007.SPLIT_rough_a23_hyp_F2085

namespace LeanLab.KumchevLiu2007.F2085

open Real Complex Filter MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Task628
open BlockSplit628 Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 15 display 52. The second rough sum on a relative dyadic prime block. -/
theorem leaf_second_sum_block_F2085 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, C, hB0, hC, h⟩ := cofactor_dyadic_energy_of_cutoff (A + 2) (by linarith)
  refine ⟨B0, hB0, fun B hB ε hε hεhi η hη => ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (2 * B) (7 * η / 24) 1 (by linarith) zero_lt_one)
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (A + 2 + 2 + 15) (7 / 72) 1 (by norm_num) zero_lt_one)
  have h3exp : (3 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  refine ⟨9 * C, max T (max S (Real.exp 4)), by positivity,
    (by linarith : (2 : ℝ) ≤ Real.exp 4).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose M _
  let Y := windowY X ε
  let z : ℝ := Y ^ (1 / 6 + η / 2)
  let P : ℝ := Real.log X ^ B
  have hXe := ((le_max_right S (Real.exp 4)).trans (le_max_right T _)).trans hX
  have hX3 := h3exp.trans hXe
  have hX0 : 0 < X := by linarith
  have hL4 := (Real.le_log_iff_exp_le hX0).2 hXe
  have hL : 0 < Real.log X := by linarith
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hY0 : 0 < Y := by linarith
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
        (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hz : 1 ≤ z := Real.one_le_rpow hY (by linarith)
  have hab : Y / 4 ≤ Y := by linarith
  have hHmargin : Real.sqrt Y * Real.log X ^ ((A + 2) + 2 + 15) ≤ H := by
    have hLog : Real.log X ^ (A + 2 + 2 + 15) ≤ X ^ (7 / 72 : ℝ) := by
      simpa only [one_mul] using hS X (((le_max_left S _).trans (le_max_right T _)).trans hX)
    have he : (7 / 12 + ε / 2) * (1 / 2) + 7 / 72 ≤ (7 / 12 + ε / 2) * (2 / 3 + η) := by
      nlinarith [mul_nonneg hε.le hη.le]
    calc
      _ ≤ Real.sqrt Y * X ^ (7 / 72 : ℝ) := mul_le_mul_of_nonneg_left hLog (Real.sqrt_nonneg _)
      _ = X ^ ((7 / 12 + ε / 2) * (1 / 2) + 7 / 72) := by
        rw [Real.rpow_add hX0, Real.sqrt_eq_rpow]
        simp only [Y, windowY, Real.rpow_mul hX0.le]
      _ ≤ Y ^ (2 / 3 + η) := by
        simpa only [Y, windowY, ← Real.rpow_mul hX0.le] using
          Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) he
      _ ≤ H := hlo
  have hPz : P * z ≤ H / (Real.sqrt Y * P) := by
    have hP0 : 0 < P := Real.rpow_pos_of_pos hL _
    have hLog : Real.log X ^ (2 * B) ≤ X ^ (7 * η / 24) := by
      simpa only [one_mul] using hT X ((le_max_left _ _).trans hX)
    have hP2 : P ^ 2 ≤ Y ^ (η / 2) := by
      dsimp only [P, Y, windowY]
      rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_mul hX0.le]
      exact (by simpa only [Nat.cast_ofNat, mul_comm B] using hLog :
          Real.log X ^ (B * (2 : ℝ)) ≤ X ^ (7 * η / 24)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [mul_nonneg hε.le hη.le]))
    apply (le_div_iff₀ (mul_pos (Real.sqrt_pos.2 hY0) hP0)).2
    calc
      _ = z * Real.sqrt Y * P ^ 2 := by ring
      _ ≤ z * Real.sqrt Y * Y ^ (η / 2) := mul_le_mul_of_nonneg_left hP2 (by positivity)
      _ = Y ^ (2 / 3 + η) := by
        dsimp [z]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0, ← Real.rpow_add hY0]
        congr 1
        ring
      _ ≤ H := hlo
  exact cofactorEnergy_of_dyadic hX3 hYX hab hC.le
    (h B hB X Y H z hX3 hL4 hY hYX hHmargin (hhi.trans hYX) hz hPz α q a hcop hqP hqQ hclose M)

end LeanLab.KumchevLiu2007.F2085

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 15 display 52. The second rough sum in a dyadic prime block
has the required mean square on the relative range of hypothesis A2.3. -/
theorem lemma34_second_sum_block_F2085_clean (A : ℝ) (hA : 0 < A) :
    type_of% (F2085.leaf_second_sum_block_F2085 A hA) :=
  F2085.leaf_second_sum_block_F2085 A hA

end LeanLab.KumchevLiu2007.BlockSplit628

namespace LeanLab.KumchevLiu2007.F2085

open Real Complex MeasureTheory Task556a Eq33RouteD BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 11 Lemma 3.4, as applied on page 15 after display 52 to the
second sum of display 52, with x = Y, y = H, (m, k) = (p, m / p) and
z = z1 = Y^(1/6 + eta/2), the primes p running from z1 up to the cutoff
z0 = Y^(1/4) P^(-2) of page 8 display 34, in the range of hypothesis A2.3 on
page 7. The paper splits the p range into O(log X) dyadic blocks M at most
x^(1/4) L^(-2B) and applies the lemma with A + 2 to each. The hypothesis on
alpha is display 41 with y = H. Class HARD. -/
theorem leaf_second_sum_F2085 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε / Real.log X ^ A →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ (Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, hb⟩ := lemma34_second_sum_block_F2085_clean (A + 2) (by linarith)
  refine ⟨B0, hB0, fun B hB ε hε hεhi η hη => ?_⟩
  obtain ⟨C, X0, hC, hX0, h⟩ := hb B hB ε hε hεhi η hη
  refine ⟨9 * C, max X0 3, by positivity, hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose
  have hX3 := (le_max_right X0 (3 : ℝ)).trans hX
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  let Y := windowY X ε
  let P : ℝ := Real.log X ^ B
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
        (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hHY : H ≤ Y := hhi.trans (div_le_self (by linarith) (Real.one_le_rpow hL1 hA.le))
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 (hB0.trans_le hB).le
  have hPinv : P ^ (-2 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hY4 : Y ^ (1 / 4 : ℝ) ≤ Y := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hY (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hZ : Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ X :=
    ((mul_le_of_le_one_right (by positivity) hPinv).trans hY4).trans hYX
  exact cofactorEnergy_of_prime_blocks hX3 (by linarith : 0 ≤ Y) hZ hC.le
    (h X H ((le_max_left _ _).trans hX) hlo hHY α q a hcop hqP hqQ hclose)

end LeanLab.KumchevLiu2007.F2085

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- P0088 page 15 display 52. The prime block bounds sum to the full second
rough estimate on the relative range. -/
theorem lemma34_second_sum_F2085_clean (A : ℝ) (hA : 0 < A) :
    type_of% (F2085.leaf_second_sum_F2085 A hA) := by
  exact F2085.leaf_second_sum_F2085 A hA

end LeanLab.KumchevLiu2007.BlockSplit628
