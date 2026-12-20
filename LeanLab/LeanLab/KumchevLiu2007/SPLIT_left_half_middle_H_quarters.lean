import LeanLab.KumchevLiu2007.SPLIT_left_half_middle_H_by_range
import LeanLab.KumchevLiu2007.SPLIT_left_half_quarter_piece
/-
Kumchev and Liu 2007, P0088, page 11 Lemma 3.4 as applied on page 15. Reduction of
SixthSplit.leaf_middle_H_quarter_to_Y, Y/4 < H < Y, by cutting the window t to t + H into four
windows of length H/4: Cauchy-Schwarz is PROVED as quarter_split_integral; the bound for each
shifted quarter window is the LEAF quarter_piece_bound, an application of Lemma 3.4 with
y = H/4. burst-20261211 S5 K1-p4. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- PROVED. The window t to t + H, H >= 0, is the disjoint union of the four windows
t + iH/4 to t + (i+1)H/4, i < 4; by Cauchy-Schwarz |S|^2 <= 4 sum_i |S_i|^2 pointwise,
then integrate over a to b, the integrands being bounded step functions of t, so
interval integrable. AI wrote the Lean code. -/
theorem quarter_split_integral (Y H z α a b : ℝ) (hab : a ≤ b) (hH : 0 ≤ H) :
    (∫ t in a..b,
      ‖∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
      4 * ∑ i ∈ Finset.range 4, ∫ t in a..b,
        ‖∑ m ∈ (squareWindow Y).filter
            (fun m : ℕ => t + (i : ℝ) * (H / 4) < (m : ℝ) ^ 2 ∧
              (m : ℝ) ^ 2 ≤ t + (i : ℝ) * (H / 4) + H / 4),
          roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 := by
  set c : ℕ → ℂ := fun m => roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  set S := squareWindow Y
  set g : ℕ → ℝ → ℝ := fun i t => ‖∑ m ∈ S.filter
            (fun m : ℕ => t + (i : ℝ) * (H / 4) < (m : ℝ) ^ 2 ∧
              (m : ℝ) ^ 2 ≤ t + (i : ℝ) * (H / 4) + H / 4), c m‖ ^ 2 with hg
  have hgi : ∀ i, IntervalIntegrable (g i) volume a b := by
    intro i
    have := Eq33RouteD.short_sum_sq_intervalIntegrable S c (H / 4) (a + (i : ℝ) * (H / 4))
      (b + (i : ℝ) * (H / 4))
    have h2 := this.comp_add_right ((i : ℝ) * (H / 4))
    rw [add_sub_cancel_right, add_sub_cancel_right] at h2
    exact h2
  have hpt : ∀ t : ℝ, ‖∑ m ∈ S.filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 ≤
      4 * ∑ i ∈ Finset.range 4, g i t := by
    intro t
    have hdec : (∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) =
        ∑ i ∈ Finset.range 4, ∑ m ∈ S.filter
            (fun m : ℕ => t + (i : ℝ) * (H / 4) < (m : ℝ) ^ 2 ∧
              (m : ℝ) ^ 2 ≤ t + (i : ℝ) * (H / 4) + H / 4), c m := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat]
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      simp only [h2, h3] at *
      split_ifs <;> first
        | (simp; done)
        | (exfalso; simp only [not_and_or, not_lt, not_le, zero_mul, one_mul, add_zero] at *;
           casesm* _ ∨ _, _ ∧ _ <;> linarith)
    rw [hdec]
    calc ‖∑ i ∈ Finset.range 4, ∑ m ∈ S.filter
            (fun m : ℕ => t + (i : ℝ) * (H / 4) < (m : ℝ) ^ 2 ∧
              (m : ℝ) ^ 2 ≤ t + (i : ℝ) * (H / 4) + H / 4), c m‖ ^ 2
        ≤ (∑ i ∈ Finset.range 4, ‖∑ m ∈ S.filter
            (fun m : ℕ => t + (i : ℝ) * (H / 4) < (m : ℝ) ^ 2 ∧
              (m : ℝ) ^ 2 ≤ t + (i : ℝ) * (H / 4) + H / 4), c m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Finset.range 4).card * ∑ i ∈ Finset.range 4, g i t := sq_sum_le_card_mul_sum_sq
      _ = 4 * ∑ i ∈ Finset.range 4, g i t := by simp
  calc _ ≤ ∫ t in a..b, 4 * ∑ i ∈ Finset.range 4, g i t := by
        apply intervalIntegral.integral_mono_on hab
        · exact Eq33RouteD.short_sum_sq_intervalIntegrable S c H a b
        · exact (IntervalIntegrable.sum (Finset.range 4) fun i _ => hgi i).const_mul 4
        · exact fun t _ => hpt t
    _ = 4 * ∑ i ∈ Finset.range 4, ∫ t in a..b, g i t := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
          fun i _ => hgi i]

/-- LEAF: P0088 page 11 Lemma 3.4 for each quarter window, Y/4 < H < Y: substitute
s = t + iH/4, so s runs over [Y/4 + iH/4, Y/2 + iH/4], inside [Y/4, Y/2] union [Y/2, Y]
plus a range above Y where the square window m^2 < Y is empty; apply Lemma 3.4 with
y = H/4 and x = Y/4 or x = Y/2; q <= H/P gives q <= y (log x)^(-B') for B' < B and
large X. Class MEDIUM. -/
theorem quarter_piece_bound (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        ∀ i ∈ Finset.range 4,
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t + (i : ℝ) * (H / 4) < (m : ℝ) ^ 2 ∧
                (m : ℝ) ^ 2 ≤ t + (i : ℝ) * (H / 4) + H / 4),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  exact quarter_piece_bound_proved A hA

/-- PROVED from quarter_split_integral, CONDITIONAL ON the LEAF quarter_piece_bound. Identical statement to
leaf_middle_H_quarter_to_Y. AI wrote the Lean code. -/
theorem middle_H_quarter_to_Y_of_lemma34 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, hp⟩ := quarter_piece_bound A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := hp B hB ε hε
  refine ⟨16 * C, X0, by positivity, hX0, ?_⟩
  intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz hzY
  have hX2 : 2 ≤ X := hX0.trans hX
  have hY0 : 0 < windowY X ε := Real.rpow_pos_of_pos (by linarith) _
  have hH0 : 0 ≤ H := by linarith
  have hsplit := quarter_split_integral (windowY X ε) H z α (windowY X ε / 4)
    (windowY X ε / 2) (by linarith) hH0
  have hsum : (∑ i ∈ Finset.range 4, ∫ t in (windowY X ε / 4)..(windowY X ε / 2),
        ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t + (i : ℝ) * (H / 4) < (m : ℝ) ^ 2 ∧
              (m : ℝ) ^ 2 ≤ t + (i : ℝ) * (H / 4) + H / 4),
          roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
      ∑ _i ∈ Finset.range 4, C * H ^ 2 / Real.log X ^ A :=
    Finset.sum_le_sum (fun i hi =>
      k X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz hzY i hi)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have : 4 * ((4 : ℕ) * (C * H ^ 2 / Real.log X ^ A) : ℝ) = 16 * C * H ^ 2 / Real.log X ^ A := by
    push_cast; ring
  linarith

/-- PROVED. The statement is identical to the target. -/
example : type_of% @middle_H_quarter_to_Y_of_lemma34 =
    type_of% @leaf_middle_H_quarter_to_Y := rfl

example : type_of% @quarter_piece_bound_proved = type_of% @quarter_piece_bound := rfl

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.middle_H_quarter_to_Y_of_lemma34
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.quarter_split_integral

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.quarter_split_integral
#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.middle_H_quarter_to_Y_of_lemma34
