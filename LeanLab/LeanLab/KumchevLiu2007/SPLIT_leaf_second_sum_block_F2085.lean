/-
Split of the second-sum estimate on one dyadic block.

The two outer block ranges give empty finite sums. The interior range is split
at the midpoint of the integration interval. The assembly adds the two half
integrals and uses a constant large enough for both estimates.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_second_sum_F2085

namespace LeanLab.KumchevLiu2007.F2085

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Task628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF Show that a dyadic block at or above the upper prime cutoff has empty
support, so its coefficient in the second sum is zero. -/
theorem leaf_second_sum_block_empty_above_cutoff_F2085 (X ε B η M : ℝ) (m : ℕ)
    (hcut : windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ M) :
                (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hp1, hMp, hp2M⟩ := Finset.mem_filter.mp hp
  obtain ⟨-, hpp, hpz1, hpz0, hpm⟩ := Finset.mem_filter.mp hp1
  linarith

/-- LEAF Show that a dyadic block at or below the rough cutoff has empty
support, so its coefficient in the second sum is zero. -/
theorem leaf_second_sum_block_empty_below_rough_cutoff_F2085 (X ε B η M : ℝ) (m : ℕ)
    (hcut : 2 * M ≤ windowY X ε ^ (1 / 6 + η / 2)) :
                (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hp1, hMp, hp2M⟩ := Finset.mem_filter.mp hp
  obtain ⟨-, hpp, hpz1, hpz0, hpm⟩ := Finset.mem_filter.mp hp1
  linarith

/-- The full-interval second-sum block estimate, re-derived from the
upstream cofactor dyadic energy input without citing the split parent leaf. -/
private theorem full_second_sum_block_F2085 (A : ℝ) (hA : 0 < A) :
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
  obtain ⟨B0, C, hB0, hC, h⟩ :=
    LeanLab.KumchevLiu2007.BlockSplit628.cofactor_dyadic_energy_of_cutoff (A + 2) (by linarith)
  refine ⟨B0, hB0, fun B hB ε hε hεhi η hη => ?_⟩
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (LeanLab.KumchevLiu2007.Eq33RouteC.log_rpow_le_eventually (2 * B) (7 * η / 24) 1 (by linarith) zero_lt_one)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (LeanLab.KumchevLiu2007.Eq33RouteC.log_rpow_le_eventually (A + 2 + 2 + 15) (7 / 72) 1 (by norm_num) zero_lt_one)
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
  exact LeanLab.KumchevLiu2007.BlockSplit628.cofactorEnergy_of_dyadic hX3 hYX hab hC.le
    (h B hB X Y H z hX3 hL4 hY hYX hHmargin (hhi.trans hYX) hz hPz α q a hcop hqP hqQ hclose M)

/-- Restrict a nonnegative short-sum mean-square estimate to a subinterval. -/
private theorem second_sum_block_interval_le_of_full_F2085
    {S : Finset ℕ} {c : ℕ → ℂ} {H a b u v K : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hfull : (∫ t in a..b,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        c m‖ ^ 2) ≤ K) :
    (∫ t in u..v,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        c m‖ ^ 2) ≤ K := by
  have hint := Eq33RouteD.short_sum_sq_intervalIntegrable S c H a b
  exact (intervalIntegral.integral_mono_interval hau huv hvb
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint).trans hfull

/-- LEAF Bound the second-sum mean square on the left half of the integration
interval for a block lying strictly between the two prime cutoffs. -/
theorem leaf_second_sum_block_left_half_F2085 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        M < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
        windowY X ε ^ (1 / 6 + η / 2) < 2 * M →
        (∫ t in windowY X ε / 4..windowY X ε / 2,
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
  obtain ⟨B0, hB0, h⟩ := full_second_sum_block_F2085 A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' η hη => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε' η hη
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hHl hHu α q a hcop hqP hqQ hclose M hM htop hlow
  have hXpos : 0 < X := by linarith
  have hY : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos hXpos _
  exact second_sum_block_interval_le_of_full_F2085
    (a := windowY X ε / 4) (b := windowY X ε)
    (u := windowY X ε / 4) (v := windowY X ε / 2)
    le_rfl (by linarith) (by linarith)
    (k X H hX hHl hHu α q a hcop hqP hqQ hclose M hM)

/-- LEAF Bound the second-sum mean square on the right half of the integration
interval for a block lying strictly between the two prime cutoffs. -/
theorem leaf_second_sum_block_right_half_F2085 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        M < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
        windowY X ε ^ (1 / 6 + η / 2) < 2 * M →
        (∫ t in windowY X ε / 2..windowY X ε,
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
  obtain ⟨B0, hB0, h⟩ := full_second_sum_block_F2085 A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' η hη => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε' η hη
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hHl hHu α q a hcop hqP hqQ hclose M hM htop hlow
  have hXpos : 0 < X := by linarith
  have hY : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos hXpos _
  exact second_sum_block_interval_le_of_full_F2085
    (a := windowY X ε / 4) (b := windowY X ε)
    (u := windowY X ε / 2) (v := windowY X ε)
    (by linarith) (by linarith) le_rfl
    (k X H hX hHl hHu α q a hcop hqP hqQ hclose M hM)

/-- Assembly: add the two interior half-window estimates, or use the empty
coefficient identities outside the interior block range. -/
theorem leaf_second_sum_block_F2085_split (A : ℝ) (hA : 0 < A) :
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
  obtain ⟨B3, hB3, h3⟩ := leaf_second_sum_block_left_half_F2085 A hA
  obtain ⟨B4, hB4, h4⟩ := leaf_second_sum_block_right_half_F2085 A hA
  refine ⟨max B3 B4, lt_of_lt_of_le hB3 (le_max_left _ _), fun B hB ε hε hε' η hη => ?_⟩
  obtain ⟨C3, X3, hC3, hX3, k3⟩ := h3 B ((le_max_left _ _).trans hB) ε hε hε' η hη
  obtain ⟨C4, X4, hC4, hX4, k4⟩ := h4 B ((le_max_right _ _).trans hB) ε hε hε' η hη
  have hCpos : 0 < 2 * max C3 C4 := by
    have hMx : 0 < max C3 C4 := lt_of_lt_of_le hC3 (le_max_left _ _)
    linarith
  refine ⟨2 * max C3 C4, max X3 X4, hCpos, hX3.trans (le_max_left _ _), ?_⟩
  intro X H hX hHl hHu α q a hcop hqP hqQ hclose M hM
  have hXa : X3 ≤ X := (le_max_left _ _).trans hX
  have hXb : X4 ≤ X := (le_max_right _ _).trans hX
  have h1 : 1 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos h1
  have hq : (0 : ℝ) ≤ H ^ 2 / Real.log X ^ A :=
    div_nonneg (by positivity) (Real.rpow_pos_of_pos hL A).le
  by_cases htop : windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ M
  · have hzero : ∀ t : ℝ,
      ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 = (0 : ℝ) := by
      intro t
      have hsum : ∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        rw [leaf_second_sum_block_empty_above_cutoff_F2085 X ε B η M m htop, zero_mul]
      rw [hsum]
      simp
    have hInt : (∫ t in windowY X ε / 4..windowY X ε, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) = 0 := by
      rw [show (fun t : ℝ => ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) = fun _ => (0 : ℝ) from funext hzero]
      simp
    rw [hInt]
    refine div_nonneg (mul_nonneg (le_of_lt hCpos)
      (by positivity)) (Real.rpow_pos_of_pos hL A).le
  · push Not at htop
    by_cases hlow : 2 * M ≤ windowY X ε ^ (1 / 6 + η / 2)
    · have hzero : ∀ t : ℝ,
        ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 = (0 : ℝ) := by
        intro t
        have hsum : ∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) = 0 := by
          apply Finset.sum_eq_zero
          intro m _
          rw [leaf_second_sum_block_empty_below_rough_cutoff_F2085 X ε B η M m hlow, zero_mul]
        rw [hsum]
        simp
      have hInt : (∫ t in windowY X ε / 4..windowY X ε, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) = 0 := by
        rw [show (fun t : ℝ => ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) = fun _ => (0 : ℝ) from funext hzero]
        simp
      rw [hInt]
      refine div_nonneg (mul_nonneg (le_of_lt hCpos)
        (by positivity)) (Real.rpow_pos_of_pos hL A).le
    · push Not at hlow
      have hint1 : IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) volume
          (windowY X ε / 4) (windowY X ε / 2) :=
        Eq33RouteD.short_sum_sq_intervalIntegrable (squareWindow (windowY X ε))
          (fun m : ℕ => (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) H _ _
      have hint2 : IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) volume
          (windowY X ε / 2) (windowY X ε) :=
        Eq33RouteD.short_sum_sq_intervalIntegrable (squareWindow (windowY X ε))
          (fun m : ℕ => (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) H _ _
      rw [(intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm]
      have e1 := k3 X H hXa hHl hHu α q a hcop hqP hqQ hclose M hM htop hlow
      have e2 := k4 X H hXb hHl hHu α q a hcop hqP hqQ hclose M hM htop hlow
      have hkey3 : C3 * H ^ 2 / Real.log X ^ A = C3 * (H ^ 2 / Real.log X ^ A) := by ring
      have hkey4 : C4 * H ^ 2 / Real.log X ^ A = C4 * (H ^ 2 / Real.log X ^ A) := by ring
      have hkeyC : (2 * max C3 C4) * H ^ 2 / Real.log X ^ A =
          (2 * max C3 C4) * (H ^ 2 / Real.log X ^ A) := by ring
      rw [hkey3] at e1
      rw [hkey4] at e2
      rw [hkeyC] at ⊢
      have hb3 : C3 * (H ^ 2 / Real.log X ^ A) ≤
          max C3 C4 * (H ^ 2 / Real.log X ^ A) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hq
      have hb4 : C4 * (H ^ 2 / Real.log X ^ A) ≤
          max C3 C4 * (H ^ 2 / Real.log X ^ A) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hq
      have hsum : (∫ t in (windowY X ε / 4)..(windowY X ε / 2), ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) +
          (∫ t in (windowY X ε / 2)..windowY X ε, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          2 * max C3 C4 * (H ^ 2 / Real.log X ^ A) := by
        linarith
      exact hsum


end LeanLab.KumchevLiu2007.F2085
