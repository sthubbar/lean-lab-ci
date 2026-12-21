/-
Kumchev and Liu 2007, P0088 page 16 display 53, the shorter low H residue left
open in Task628.low_H_large_eps for A above one. Split by the size of
theta2 = log H / log Y of page 4 into the cited display 53 range, theta2 at
least 2/3 plus a margin, and the unwritten residue below that margin.
Every epsilon below 11/24 lies wholly in the cited range.
No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_low_H_large_eps_of_shorter_residue
import LeanLab.KumchevLiu2007.SPLIT_display53_theta_low_blocks
import LeanLab.KumchevLiu2007.SPLIT_low_H_residue_below_theta_leaves

namespace LeanLab.KumchevLiu2007.Task768

open Real Task556a
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 16 display 53 in the lab count form. Class HARD.
CITED. Page 8 Proposition 1 display 33 with B at least B0 of A, applied on
page 16 after the page 15 checks of A1.2, A2.2 and A2.3, for Y = X ^ theta1
and H = Y ^ theta2 of page 4, under the line before display 53: theta1 at
least 7/12 plus epsilon over 2 and theta2 at least 2/3 plus epsilon. The
window margin is eps and the H margin is eta; the paper's epsilon is the
smaller one. The count form is display 33 plus the Chebyshev step, as in
Task516a.eq53_prop1. Same body as the named hypothesis
DQLowHLargeEps.Display53Theta for one A.
Split burst-20261208: proved as Task768b.display53_theta_of_blocks from
Task628.weighted_block_mean_square and the new low theta2 block LEAF
Task768b.leaf_block_mean_square_low_theta. -/
theorem leaf_display53_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε →
          (cntIoc (fun n => InH2 n ∧
            Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H : ℝ) ≤
            C * H / Real.log X ^ A :=
  Task768b.display53_theta_of_blocks A hA

/-- LEAF: P0088 page 16 display 53 below the written theta2 range. Class HARD.
UNWRITTEN RESIDUE, OPEN, not a cited result. Epsilon from 11/24 to 5/6 and
H below Y ^ (2/3 + eta) for one margin eta per B and epsilon, with every
length restriction of the shorter residue of
low_H_large_eps_of_shorter_residue. Page 15 checks A2.3 only for theta2 at
least 2/3 plus epsilon, so the paper does not state this range. -/
theorem leaf_low_H_residue_below_theta (A : ℝ) (hA : 1 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (cntIoc (fun n => InH2 n ∧
            Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H : ℝ) ≤
            C * H / Real.log X ^ A := by
  exact Task768r.low_H_residue_below_theta_of_split A hA

/-- Page 4 parameters: Y ^ t is X ^ ((7/12 + eps/2) * t) for X at least 0. -/
theorem windowY_rpow_shorter (X ε t : ℝ) (hX : 0 ≤ X) :
    windowY X ε ^ t = X ^ ((7 / 12 + ε / 2) * t) := by
  unfold windowY
  rw [← Real.rpow_mul hX]

/-- Exponent arithmetic: with eta equal to (1 - eps)/(7/12 + eps/2) - 2/3,
Y ^ (2/3 + eta) is exactly X ^ (1 - eps). -/
theorem theta_margin_exp_shorter (ε : ℝ) (hε : 0 < ε) :
    (7 / 12 + ε / 2) * (2 / 3 + ((1 - ε) / (7 / 12 + ε / 2) - 2 / 3)) = 1 - ε := by
  have h : (7 / 12 + ε / 2) ≠ 0 := by positivity
  field_simp
  ring

/-- The margin eta above is positive exactly when eps is below 11/24. -/
theorem theta_margin_pos_shorter (ε : ℝ) (hε : 0 < ε) (hε' : ε < 11 / 24) :
    0 < (1 - ε) / (7 / 12 + ε / 2) - 2 / 3 := by
  have h : 0 < 7 / 12 + ε / 2 := by positivity
  rw [sub_pos, lt_div_iff₀ h]
  linarith

/-- P0088 page 16 display 53, the shorter residue hshort of
low_H_large_eps_of_shorter_residue for A above one, assembled from the cited
leaf_display53_theta and the unwritten leaf_low_H_residue_below_theta. For eps
below 11/24 every admissible H has theta2 above 2/3 by a fixed margin. -/
theorem low_H_shorter_residue_of_theta_split (A : ℝ) (hA : 1 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 36 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
        H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
        (cntIoc (fun n => InH2 n ∧
          Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H : ℝ) ≤
          C * H / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_display53_theta A (by linarith)
  obtain ⟨B2, hB2, h2⟩ := leaf_low_H_residue_below_theta A hA
  refine ⟨max B1 B2, hB1.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hεlo hεhi
  have hB1' : B1 ≤ B := (le_max_left _ _).trans hB
  have hB2' : B2 ≤ B := (le_max_right _ _).trans hB
  have hε : 0 < ε := by linarith
  by_cases hsmall : ε < 11 / 24
  · obtain ⟨C, X0, hC, hX0, h⟩ :=
      h1 B hB1' ε hε hεhi _ (theta_margin_pos_shorter ε hε hsmall)
    refine ⟨C, X0, hC, hX0, ?_⟩
    intro X H hX hlo _ hHY _ _
    have hX' : 0 ≤ X := by linarith
    apply h X H hX _ hHY
    rw [windowY_rpow_shorter X ε _ hX', theta_margin_exp_shorter ε hε]
    exact hlo.le
  · obtain ⟨η, hη, C1, X1, hC1, hX1, hr⟩ := h2 B hB2' ε (not_lt.mp hsmall) hεhi
    obtain ⟨C2, X2, hC2, hX2, h⟩ := h1 B hB1' ε hε hεhi η hη
    refine ⟨max C1 C2, max X1 X2, hC1.trans_le (le_max_left _ _),
      hX1.trans (le_max_left _ _), ?_⟩
    intro X H hX hlo hHX hHY hH718 hshort
    have hx1 : X1 ≤ X := (le_max_left _ _).trans hX
    have hx2 : X2 ≤ X := (le_max_right _ _).trans hX
    have hX' : 1 < X := by linarith
    have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos (Real.log_pos hX') _
    have hH : 0 ≤ H := (Real.rpow_nonneg (by linarith) _).trans hlo.le
    by_cases hθ : H < windowY X ε ^ (2 / 3 + η)
    · exact (hr X H hx1 hlo hHX hHY hH718 hshort hθ).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hH) hLA.le)
    · exact (h X H hx2 (not_lt.mp hθ) hHY).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hH) hLA.le)

end LeanLab.KumchevLiu2007.Task768
