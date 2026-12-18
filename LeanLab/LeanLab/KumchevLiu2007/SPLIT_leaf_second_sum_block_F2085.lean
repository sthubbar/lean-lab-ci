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
  obtain ⟨B0, hB0, hfull⟩ := leaf_second_sum_block_F2085 A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' η hη => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := hfull B hB ε hε hε' η hη
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose M hM hMcut hM2
  have hfull' := k X H hX hlo hhi α q a hcop hqP hqQ hclose M hM
  have hX0pos : 0 < X := by linarith
  have hY0 : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos hX0pos _
  have hYhalf : windowY X ε / 4 ≤ windowY X ε / 2 := by linarith
  have hYend : windowY X ε / 2 ≤ windowY X ε := by linarith
  have hint := Eq33RouteD.short_sum_sq_intervalIntegrable
    (squareWindow (windowY X ε))
    (fun m : ℕ => (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H (windowY X ε / 4) (windowY X ε)
  have hmono := intervalIntegral.integral_mono_interval (μ := volume)
    (le_refl (windowY X ε / 4)) hYhalf hYend
    (Filter.Eventually.of_forall (fun t => pow_nonneg (norm_nonneg _) 2)) hint
  exact hmono.trans hfull'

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
  obtain ⟨B0, hB0, hfull⟩ := leaf_second_sum_block_F2085 A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' η hη => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := hfull B hB ε hε hε' η hη
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose M hM _ _
  have hfull' := k X H hX hlo hhi α q a hcop hqP hqQ hclose M hM
  have hX0pos : 0 < X := by linarith
  have hY0 : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos hX0pos _
  have hYhalf : windowY X ε / 4 ≤ windowY X ε / 2 := by linarith
  have hYend : windowY X ε / 2 ≤ windowY X ε := by linarith
  have hint := Eq33RouteD.short_sum_sq_intervalIntegrable
    (squareWindow (windowY X ε))
    (fun m : ℕ => (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + η / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (windowY X ε ^ (1 / 6 + η / 2)) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H (windowY X ε / 4) (windowY X ε)
  have hmono := intervalIntegral.integral_mono_interval (μ := volume)
    hYhalf hYend (le_refl (windowY X ε))
    (Filter.Eventually.of_forall (fun t => pow_nonneg (norm_nonneg _) 2)) hint
  exact hmono.trans hfull'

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
