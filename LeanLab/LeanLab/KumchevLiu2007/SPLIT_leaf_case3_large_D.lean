/-
Range split for the large dyadic divisor case. Below the cutoff the analytic
estimate is kept as one leaf. At and above the cutoff, every divisor block in
the square window is empty; the second leaf records that finite identity.
-/
import LeanLab.KumchevLiu2007.SPLIT_lemma34_second_sum_dyadic_b
import LeanLab.KumchevLiu2007.RoughSecondWritten788

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SplitB

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: The analytic mean-square estimate on the range below the product of
the square-window parameter and the logarithmic factor. The factorization,
restriction removal and bilinear estimate are needed on this range. -/
theorem leaf_case3_large_D_core (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        H < windowY X ε * Real.log X ^ B →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        ∀ j : ℕ, H / (Real.sqrt (windowY X ε) * Real.log X ^ B) < (2 : ℝ) ^ j →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
                (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
                (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := BlockSplit628.second_dyadic_case_three_written_clean A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, hWin⟩ := h B hB ε hε
  exact ⟨C, X0, hC, hX0, fun X H hX hlo hhi _ => hWin X H hX hlo hhi⟩

/-- LEAF: At and above the cutoff, each dyadic divisor block of an index in the
square window is empty. Hence the whole prime-and-divisor sum for that index
is zero, before multiplication by the Fourier factor or integration. -/
theorem leaf_case3_large_D_block_empty (X ε B H M : ℝ) (j m : ℕ)
    (hY : 0 < windowY X ε) (hLB : 0 < Real.log X ^ B)
    (hH : windowY X ε * Real.log X ^ B ≤ H)
    (hj : H / (Real.sqrt (windowY X ε) * Real.log X ^ B) < (2 : ℝ) ^ j)
    (hm : m ∈ squareWindow (windowY X ε)) :
    (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
                (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
                (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) = 0 := by
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hroot : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have hcut : Real.sqrt Y < (2 : ℝ) ^ j := calc
    _ = Y * P / (Real.sqrt Y * P) := by
      rw [eq_div_iff (mul_pos hroot hLB).ne', ← mul_assoc, Real.mul_self_sqrt hY.le]
    _ ≤ H / (Real.sqrt Y * P) := div_le_div_of_nonneg_right hH (mul_pos hroot hLB).le
    _ < _ := hj
  apply Finset.sum_eq_zero
  intro p _
  apply Finset.sum_eq_zero
  intro d hd
  have hdmem := Finset.mem_filter.mp hd
  have hdm : d ≤ m :=
    (Nat.divisor_le (Finset.mem_filter.mp hdmem.1).1).trans (Nat.div_le_self _ _)
  have hdmR : (d : ℝ) ≤ m := by exact_mod_cast hdm
  have hmY : (m : ℝ) < Real.sqrt Y := (Finset.mem_filter.mp hm).2.2
  exact (not_lt_of_ge hdmem.2.1 (hdmR.trans_lt (hmY.trans hcut))).elim

/-- The two ranges join at the cutoff; the upper range has zero integrand. -/
theorem leaf_case3_large_D_split (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        ∀ j : ℕ, H / (Real.sqrt (windowY X ε) * Real.log X ^ B) < (2 : ℝ) ^ j →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
                (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
                (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := leaf_case3_large_D_core A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHX α q a hcop hqP hqQ hclose M hM j hj
  by_cases hsmall : H < windowY X ε * Real.log X ^ B
  · exact k X H hX hH hHX hsmall α q a hcop hqP hqQ hclose M hM j hj
  · have hXpos : 0 < X := by linarith
    have hX1 : 1 < X := by linarith
    have hL : 0 < Real.log X := Real.log_pos hX1
    have hY : 0 < windowY X ε := by
      unfold windowY
      exact Real.rpow_pos_of_pos hXpos _
    have hLB : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL B
    have hzero : ∀ t : ℝ,
        (∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
              windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
              (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
              p ∣ m)).filter
              (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
            ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
              (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
              (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) = 0 := by
      intro t
      apply Finset.sum_eq_zero
      intro m hm
      rw [leaf_case3_large_D_block_empty X ε B H M j m hY hLB (not_lt.mp hsmall) hj
        ((Finset.mem_filter.mp hm).1)]
      exact zero_mul _
    have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL A
    rw [show (∫ t in windowY X ε / 4..windowY X ε,
        ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
              windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
              (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
              p ∣ m)).filter
              (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
            ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
              (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
              (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) = 0 from
      by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro t _
          dsimp only
          rw [hzero t]
          norm_num]
    positivity

/-- The assembly has exactly the sealed type. -/
example : type_of% @leaf_case3_large_D := leaf_case3_large_D_split

end LeanLab.KumchevLiu2007.Eq33RouteD.SplitB
