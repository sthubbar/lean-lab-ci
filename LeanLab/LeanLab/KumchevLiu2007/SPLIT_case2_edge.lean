import LeanLab.KumchevLiu2007.SecondDyadicCases1122
import LeanLab.KumchevLiu2007.SecondDyadicEdgePoint1123

namespace LeanLab.KumchevLiu2007.SecondDyadicCases1122

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Bound each block coefficient by twice the divisor count, using the size
of the square window to allow at most two large prime factors. -/
theorem case2_edge_coef_norm_le (X ε B M D : ℝ) (hX : 1 ≤ X) (hε : 0 < ε) (m : ℕ)
    (hm : m ∈ squareWindow (windowY X ε)) :
    ‖∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
        (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
        p ∣ m)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
          (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
          (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 2 * (m.divisors.card : ℝ) := by
  exact SecondDyadicEdgePoint1123.coef_norm_le X ε B M D hX hε m hm

/-- LEAF: Estimate the square of the divisor-count sum on the short edge
interval, uniformly on the stated edge stretch. -/
theorem case2_edge_tau_sum (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ t : ℝ, windowY X ε - 2 * H ≤ t → t ≤ windowY X ε →
        (∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (m.divisors.card : ℝ)) ^ 2 ≤ C * H / Real.log X ^ A := by
  exact SecondDyadicEdgePoint1123.tau_edge_sum A hA

private theorem case2_edge_pointwise_of_leaves (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α M D : ℝ, ∀ t : ℝ, windowY X ε - 2 * H ≤ t → t ≤ windowY X ε →
        ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
                  (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
                  (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 ≤
            C * H / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := case2_edge_tau_sum A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε'
  refine ⟨4 * C, X0, by linarith, hX0, ?_⟩
  intro X H hX hlo hhi α M D t ht1 ht2
  have hX1 : 1 ≤ X := by linarith
  have hk := k X H hX hlo hhi t ht1 ht2
  set S := (squareWindow (windowY X ε)).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) with hS
  set T := ∑ m ∈ S, (m.divisors.card : ℝ) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun m _ => Nat.cast_nonneg _
  have hnorm : ‖∑ m ∈ S,
      (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
          windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
          (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
          p ∣ m)).filter
          (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
        ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
            (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
            (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ≤ 2 * T := by
    refine (norm_sum_le _ _).trans ?_
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hf : ‖fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ = 1 := Circle.norm_coe _
    rw [norm_mul, hf, mul_one]
    exact case2_edge_coef_norm_le X ε B M D hX1 hε m (Finset.mem_filter.1 hm).1
  have hn0 := norm_nonneg (∑ m ∈ S,
      (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
          windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
          (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
          p ∣ m)).filter
          (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
        ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
            (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
            (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
  calc _ ≤ (2 * T) ^ 2 := pow_le_pow_left₀ hn0 hnorm 2
    _ = 4 * T ^ 2 := by ring
    _ ≤ 4 * (C * H / Real.log X ^ A) := by linarith [hk]
    _ = 4 * C * H / Real.log X ^ A := by ring

private theorem case2_edge_integral_le (S : Finset ℕ) (c : ℕ → ℂ) (Y H K : ℝ) (hH : 0 ≤ H)
    (h : ∀ t : ℝ, Y - 2 * H ≤ t → t ≤ Y →
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 ≤ K) :
    (∫ t in Y - 2 * H..Y,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤
      2 * H * K := by
  have hab : Y - 2 * H ≤ Y := by linarith
  calc (∫ t in Y - 2 * H..Y,
        ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2)
      ≤ ∫ _t in Y - 2 * H..Y, K :=
        intervalIntegral.integral_mono_on hab
          (short_sum_sq_intervalIntegrable _ _ _ _ _) intervalIntegrable_const
          (fun t ht => h t ht.1 ht.2)
    _ = 2 * H * K := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem case2_edge_H_nonneg (X H B ε : ℝ) (hX : 2 ≤ X)
    (hlo : X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H) : 0 ≤ H := by
  have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have h1 : 0 ≤ X ^ (7 / 18 + ε) := Real.rpow_nonneg (by linarith) _
  have h2 : 0 ≤ (Real.log X ^ B) ^ (-4 : ℤ) := zpow_nonneg (Real.rpow_nonneg hL _) _
  exact (mul_nonneg h1 h2).trans hlo

private theorem case2_edge_integral_of_leaves (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α M D : ℝ,
        (∫ t in windowY X ε - 2 * H..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
                  (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
                  (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := case2_edge_pointwise_of_leaves A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε'
  refine ⟨2 * C, X0, by linarith, hX0, ?_⟩
  intro X H hX hlo hhi α M D
  have hH : 0 ≤ H := case2_edge_H_nonneg X H B ε (hX0.trans hX) hlo
  refine (case2_edge_integral_le _ _ _ H _ hH
    (fun t ht1 ht2 => k X H hX hlo hhi α M D t ht1 ht2)).trans (le_of_eq ?_)
  ring

/-- Assemble the coefficient, divisor-sum, and interval-integration steps. -/
theorem case2_edge_split (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        M < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
        windowY X ε ^ (1 / 6 + ε / 2) < 2 * M →
        ∀ D : ℝ, Real.log X ^ B < D →
        D ≤ H / (Real.sqrt (windowY X ε) * Real.log X ^ B) →
        (∫ t in windowY X ε - 2 * H..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
                  (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
                  (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := case2_edge_integral_of_leaves A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε'
  exact ⟨C, X0, hC, hX0, fun X H hX hlo hhi α _ _ _ _ _ _ M _ _ _ D _ _ =>
    k X H hX hlo hhi α M D⟩

end LeanLab.KumchevLiu2007.SecondDyadicCases1122

#print axioms LeanLab.KumchevLiu2007.SecondDyadicCases1122.case2_edge_split
