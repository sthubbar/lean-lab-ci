import LeanLab.KumchevLiu2007.SPLIT_left_half_middle_H_quarters
import LeanLab.KumchevLiu2007.SPLIT_left_half_quarter_edge_cases
/-
Kumchev and Liu 2007, P0088, page 5 hypothesis (A2.3) and page 15, the edge of the
window. The sum of (A2.3) runs over m in I2 = [Y^(1/2)/2, Y^(1/2)) of display (5), so for
t within H/4 of Y the window t < m^2 <= t + H/4 is cut at m^2 < Y. Page 15 applies
Lemma 3.4 of page 11 with x = Y, y = H and does not treat this cut; the LEAF below is the
cut piece over [Y - H/4, Y]. burst-20261212 S1. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1000000 in
/-- Formerly a LEAF, class HARD; PROVED in burst-20261212 S1-p2 CONDITIONAL ON the three
LEAFs of SPLIT_left_half_quarter_edge_cases, by the Moebius expansion of Phi and the dyadic cut
of d as in Prep1122KLLemma34Cases.lemma34_unit_of_cases. P0088 page 5 hypothesis (A2.3) with the sum over m in I2 of display (5), on the
edge t in [Y - H/4, Y] where the square window m^2 < Y cuts the short sum, with y = H/4,
Y/4 < H < Y. The paper's page 15 argument applies page 11 Lemma 3.4, whose proof on pages 11
and 12 runs through display 42 with g_t the indicator of (t^(1/2), (t + y)^(1/2)]; here g_t is
the indicator of (t^(1/2), min ((t + y)^(1/2), Y^(1/2))). The trivial count gives only
H^2 without the log saving, so cancellation in the cut sum is needed. Class HARD. -/
theorem quarter_piece_edge (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => s < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ s + H / 4),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := edge_case_one (A + 2) (by linarith)
  obtain ⟨B2, hB2, h2⟩ := edge_case_two (A + 2) (by linarith)
  obtain ⟨B3, hB3, h3⟩ := edge_case_three (A + 2) (by linarith)
  refine ⟨max B1 (max B2 B3), lt_max_of_lt_left hB1, fun B hB ε hε => ?_⟩
  by_cases hε' : ε ≤ 11 / 36
  · obtain ⟨C1, x1, hC1, hx1, k1⟩ := h1 B ((le_max_left _ _).trans hB) ε hε
    obtain ⟨C2, x2, hC2, hx2, k2⟩ :=
      h2 B (((le_max_left _ _).trans (le_max_right _ _)).trans hB) ε hε
    obtain ⟨C3, x3, hC3, hx3, k3⟩ :=
      h3 B (((le_max_right _ _).trans (le_max_right _ _)).trans hB) ε hε
    refine ⟨9 * max C1 (max C2 C3), max (max x1 (max x2 x3)) 3,
      by positivity, hx1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
    intro X H hX hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz2 hz
    have hxa : x1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
    have hxb : x2 ≤ X :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hX
    have hxc : x3 ≤ X :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hX
    have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
    have hX0 : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hL1 : 1 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hX0]
      linarith [Real.exp_one_lt_d9]
    have hL : 0 < Real.log X := lt_of_lt_of_le one_pos hL1
    obtain ⟨J, hJ1, hJ2⟩ := Prep1122KLLemma34Cases.dyadic_count hX3
    set Y := windowY X ε with hYdef
    have hYeq : Y = X ^ (7 / 12 + ε / 2) := rfl
    have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
    have hYX : Y ≤ X ^ (2 : ℝ) := by
      rw [hYeq]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hsqY : Real.sqrt Y ≤ X := by
      rw [Real.sqrt_le_left hX0.le]
      rw [Real.rpow_two] at hYX; nlinarith
    have hH0 : 0 < H := by linarith
    have hrw : (∫ s in (Y - H / 4)..Y,
        ‖∑ m ∈ (squareWindow Y).filter
            (fun m : ℕ => s < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ s + H / 4),
          roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
        ∫ s in (Y - H / 4)..Y,
        ‖∑ m ∈ (squareWindow Y).filter
            (fun m : ℕ => s < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ s + H / 4),
          (∑ j ∈ Finset.range J, ∑ d ∈ (m.divisors.filter
              (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
              (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      refine congrArg (fun s : ℂ => ‖s‖ ^ 2) (Finset.sum_congr rfl fun k hk => ?_)
      obtain ⟨hkr, hkt, _⟩ := Finset.mem_filter.mp hk
      have hk0 : k ≠ 0 := by
        rintro rfl
        have : (0 : ℝ) < t := by linarith [ht.1]
        norm_num at hkt
        linarith
      have hkY : (k : ℝ) < Real.sqrt Y := by
        unfold squareWindow at hkr
        exact (Finset.mem_filter.mp hkr).2.2
      rw [Prep1122KLLemma34Cases.moebius_rough z hk0, dyadic_partition _ J _ fun d hd => ?_]
      have hd' := (Finset.mem_filter.mp hd).1
      refine ⟨(Nat.pos_of_mem_divisors hd').ne', ?_⟩
      have hdk : (d : ℝ) ≤ k := Nat.cast_le.mpr (Nat.divisor_le hd')
      have : (d : ℝ) < (2 : ℝ) ^ J := by linarith
      exact_mod_cast this
    rw [hrw]
    have hLA2 : 0 < Real.log X ^ (A + 2) := Real.rpow_pos_of_pos hL _
    have hmax : ∀ c : ℝ, c ≤ max C1 (max C2 C3) →
        c * H ^ 2 / Real.log X ^ (A + 2) ≤
          max C1 (max C2 C3) * H ^ 2 / Real.log X ^ (A + 2) :=
      fun c hc => (div_le_div_iff_of_pos_right hLA2).mpr
        (mul_le_mul_of_nonneg_right hc (sq_nonneg H))
    refine (dyadic_mean_square_le (squareWindow Y) J
      (fun j k => ∑ d ∈ (k.divisors.filter
          (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
          (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ))
      (fun k : ℕ => (fourier ((k ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) : ℂ))
      (H / 4) (Y - H / 4) Y (max C1 (max C2 C3) * H ^ 2 / Real.log X ^ (A + 2))
      (by linarith) (fun j _ => ?_)).trans ?_
    · have hD : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      by_cases c1 : (2 : ℝ) ^ j ≤ Real.log X ^ B
      · exact (k1 X H hxa hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz2 hz _ hD c1).trans
          (hmax C1 (le_max_left _ _))
      by_cases c2 : (2 : ℝ) ^ j ≤ H / 4 / Real.sqrt Y / Real.log X ^ B
      · exact (k2 X H hxb hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz2 hz _
          (le_of_lt (not_le.mp c1)) c2).trans
          (hmax C2 ((le_max_left _ _).trans (le_max_right _ _)))
      · exact (k3 X H hxc hH hHU hlo hhi α q a hcop hqP hqQ hclose z hz2 hz _
          (le_of_lt (not_le.mp c2))).trans
          (hmax C3 ((le_max_right _ _).trans (le_max_right _ _)))
    · have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL A
      have hpow : Real.log X ^ (A + 2) = Real.log X ^ A * Real.log X ^ 2 := by
        rw [Real.rpow_add hL, Real.rpow_two]
      rw [hpow]
      have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      have hJsq : (J : ℝ) ^ 2 ≤ 9 * Real.log X ^ 2 := by nlinarith
      have hK : 0 ≤ max C1 (max C2 C3) * H ^ 2 / (Real.log X ^ A * Real.log X ^ 2) :=
        div_nonneg (mul_nonneg (hC1.le.trans (le_max_left _ _)) (sq_nonneg H))
          (mul_pos hLA (pow_pos hL 2)).le
      calc
        _ ≤ 9 * Real.log X ^ 2 *
            (max C1 (max C2 C3) * H ^ 2 / (Real.log X ^ A * Real.log X ^ 2)) :=
          mul_le_mul_of_nonneg_right hJsq hK
        _ = 9 * max C1 (max C2 C3) * H ^ 2 / Real.log X ^ A := by
          field_simp
  · refine ⟨1, 2, one_pos, le_rfl, ?_⟩
    intro X H hX hH hHU _ _ α q a hcop hqP hqQ hclose z hz hzY
    exfalso
    have hlt : X ^ (1 - ε) < X ^ (7 / 18 + ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    linarith

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

#print axioms LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit.quarter_piece_edge
