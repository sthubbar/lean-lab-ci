/-
Residue mean square for the second term of the block decomposition, below the
square root scale times the fourth power of the logarithmic model parameter.
Split of the sealed below-scale statement into the two inputs of the length
split route: the mean
square of the added band created by shortening the block length to the
reference length, and the pointwise bound for the term at block lengths from
the reference length up to the window scale times the inverse fourth power of
the model parameter. The assembly recovers the sealed statement from the two
inputs by a case split on H and the sum of squares identity.
No existing statement is changed.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_P11_termB_residue_mean_square

namespace LeanLab.KumchevLiu2007.P11

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a BlockSplit628 Task768e
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: the added band. The mean square over the interval of the difference
between the termB value at the block length H and the termB value at the
reference length, for H below the reference length. The reference length is
the window scale to the two thirds plus one twelfth exponent times the
inverse fourth power of the model parameter. This is the short part of the
length split: it isolates the integral over the arcs that appear when the
block length is shortened, which is the object the averaging argument of
the residue route bounds. -/
theorem leaf_P11_termB_below_sqrt_scale_added_band (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
        H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
        H < windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) →
        H < windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H < Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (4 : ℕ) →
        (∑ n ∈ intervalNumbers X H,
          ‖termB X (windowY X ε) H (Real.log X ^ B) n -
            termB X (windowY X ε)
              (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
              (Real.log X ^ B) n‖ ^ 2) ≤
          C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- The reference pointwise bound. The norm of the termB value at any
block length from the reference length up to the window scale times the
inverse fourth power of the model parameter, bounded by the square root of
the window scale times the model parameter to the inverse one quarter
power. This is the long part of the length split: at these lengths the
averaging argument of the residue route supplies a pointwise saving, and
squaring and summing it recovers the mean square shape. Proved from
Task768e.leaf_termB_low_theta at eta one twelfth: on the range of epsilon
here, 11/24 at the least, the discount length X^(7/18+eps) P^(-4) is
strictly above the window scale, so the strict hypothesis of that leaf is
automatic. CONDITIONAL on the cited leaves P13.leaf_prime_primitive_energy_upper
and P13.leaf_semiprime_primitive_energy_upper, the Liu and Zhan 1997
Lemma 5.1 inputs of hypothesis A2.2. -/
theorem leaf_P11_termB_below_sqrt_scale_reference_pointwise (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ D X0 : ℝ, 0 < D ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X →
        windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ, ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          D * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  refine ⟨1, one_pos, ?_⟩
  intro B hB ε hlo hhi
  have hBpos : 0 < B := lt_of_lt_of_le one_pos hB
  have hεpos : 0 < ε := by linarith
  obtain ⟨C, X1, hC, hbound⟩ :=
    leaf_termB_low_theta B hBpos ε hεpos hhi (1 / 12) (by norm_num)
  refine ⟨C, max X1 2, hC, le_max_right _ _, ?_⟩
  intro X H hX hlo' hhi'
  have hX2 : 2 ≤ X := (le_max_right X1 2).trans hX
  have hX1 : 1 < X := by linarith
  have hLpos : 0 < Real.log X ^ B :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hYlt : windowY X ε < X ^ (7 / 18 + ε) := by
    change X ^ (7 / 12 + ε / 2 : ℝ) < X ^ (7 / 18 + ε)
    exact Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
  have hmid : H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) :=
    hhi'.trans_lt (mul_lt_mul_of_pos_right hYlt (zpow_pos hLpos _))
  exact hbound X H ((le_max_left X1 2).trans hX) hlo' hmid hhi'

/-- Assembly: the sealed below scale statement, recovered from the added band
leaf and the reference pointwise leaf by the length split at the reference
length: below it the square of the norm is bounded by twice the square of the
added band defect plus twice the square of the reference value, and at or
above it the pointwise bound applies directly. The sum of squares step is
Cauchy, the cardinality step is the interval bound. -/
theorem leaf_P11_termB_residue_below_sqrt_scale_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          H < Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (4 : ℕ) →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  obtain ⟨B1, hB1, hband⟩ := leaf_P11_termB_below_sqrt_scale_added_band A hA
  obtain ⟨B2, hB2, href⟩ := leaf_P11_termB_below_sqrt_scale_reference_pointwise A hA
  refine ⟨max (max (6 * A) B1) B2,
    lt_max_of_lt_left (lt_max_of_lt_left (by linarith)), ?_⟩
  intro B hB ε hlo hhi
  have hBA : 6 * A ≤ B :=
    le_trans (le_max_left (6 * A) B1) ((le_max_left (max (6 * A) B1) B2).trans hB)
  have hB1' : B1 ≤ B :=
    le_trans (le_max_right (6 * A) B1) ((le_max_left (max (6 * A) B1) B2).trans hB)
  have hB2' : B2 ≤ B := (le_max_right (max (6 * A) B1) B2).trans hB
  have hBpos : 0 < B := lt_of_lt_of_le (by linarith) hBA
  obtain ⟨C1, X1, hC1, hX1, hbnd⟩ := hband B hB1' ε hlo hhi
  obtain ⟨D, X2, hD, hX2, href⟩ := href B hB2' ε hlo hhi
  obtain ⟨X3, hX3⟩ := Filter.eventually_atTop.mp
    (residue_range_eventually B ε hBpos (by linarith) hhi)
  refine ⟨1 / 12, by norm_num, 2 * (C1 + 2 * D ^ 2),
    max (max (max X1 X2) X3) 3,
    by positivity, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ hbelowH
  have hx1 : X1 ≤ X := le_trans (le_max_left X1 X2)
    (le_trans (le_max_left (max X1 X2) X3) (le_trans (le_max_left _ 3) hX))
  have hx2 : X2 ≤ X := le_trans (le_max_right X1 X2)
    (le_trans (le_max_left (max X1 X2) X3) (le_trans (le_max_left _ 3) hX))
  have hx3 : X3 ≤ X := le_trans (le_max_right (max X1 X2) X3)
    (le_trans (le_max_left _ 3) hX)
  obtain ⟨hX3', hPY, -, hYP⟩ := hX3 X hx3
  have hXpos : 0 < X := by linarith
  have hX1' : 1 ≤ X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3'
  have hL : 0 < Real.log X := by linarith
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hY0 : 0 ≤ windowY X ε := hYpos.le
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow hX1' (by linarith)
  have hHpos : 0 < H := (Real.rpow_pos_of_pos hXpos (1 - ε)).trans hlow
  have hH1 : 1 ≤ H :=
    (Real.one_le_rpow hX1' (by linarith : (0 : ℝ) ≤ 1 - ε)).trans hlow.le
  have hhi2 : H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) := hθ.le.trans hYP
  have hKupper : windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) ≤
      windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) := by
    refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hP.le _)
    calc windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) ≤ windowY X ε ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      _ = windowY X ε := Real.rpow_one (windowY X ε)
  have hcoef2 : 0 ≤ H * windowY X ε / Real.log X ^ (3 * A) :=
    div_nonneg (mul_nonneg hHpos.le hY0) (Real.rpow_nonneg hL.le _)
  by_cases hc : H < windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ)
  · have hs := hbnd X H hx1 hlow hHX hHY hH718 hshort hθ hc hbelowH
    have hgref : ∀ n : ℕ, ‖termB X (windowY X ε)
        (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
        (Real.log X ^ B) n‖ ≤
        D * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) :=
      fun n => href X _ hx2 le_rfl hKupper n
    have hgsum := mean_square_of_pointwise hXpos.le hH1 hY0 hL1 hBA
      (f := fun n => termB X (windowY X ε)
        (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
        (Real.log X ^ B) n) hgref
    have hsplit : ∀ n : ℕ, ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2 ≤
        2 * (‖termB X (windowY X ε) H (Real.log X ^ B) n -
              termB X (windowY X ε)
                (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
                (Real.log X ^ B) n‖ ^ 2 +
            ‖termB X (windowY X ε)
              (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
              (Real.log X ^ B) n‖ ^ 2) := by
      intro n
      have h1 : ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          ‖termB X (windowY X ε) H (Real.log X ^ B) n -
            termB X (windowY X ε)
              (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
              (Real.log X ^ B) n‖ +
          ‖termB X (windowY X ε)
            (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
            (Real.log X ^ B) n‖ := by
        have h := norm_add_le
          (termB X (windowY X ε) H (Real.log X ^ B) n -
            termB X (windowY X ε)
              (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
              (Real.log X ^ B) n)
          (termB X (windowY X ε)
            (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
            (Real.log X ^ B) n)
        rwa [sub_add_cancel] at h
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine h2.trans (by
        nlinarith [sq_nonneg
          (‖termB X (windowY X ε) H (Real.log X ^ B) n -
            termB X (windowY X ε)
              (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
              (Real.log X ^ B) n‖ -
          ‖termB X (windowY X ε)
            (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
            (Real.log X ^ B) n‖)])
    calc (∑ n ∈ intervalNumbers X H,
          ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2)
        ≤ ∑ n ∈ intervalNumbers X H,
            2 * (‖termB X (windowY X ε) H (Real.log X ^ B) n -
                termB X (windowY X ε)
                  (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
                  (Real.log X ^ B) n‖ ^ 2 +
              ‖termB X (windowY X ε)
                (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
                (Real.log X ^ B) n‖ ^ 2) :=
          Finset.sum_le_sum (fun n _ => hsplit n)
      _ = 2 * ((∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n -
              termB X (windowY X ε)
                (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
                (Real.log X ^ B) n‖ ^ 2) +
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε)
              (windowY X ε ^ (2 / 3 + 1 / 12 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ))
              (Real.log X ^ B) n‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (C1 * H * windowY X ε / Real.log X ^ (3 * A) +
          2 * D ^ 2 * H * windowY X ε / Real.log X ^ (3 * A)) :=
          mul_le_mul_of_nonneg_left (add_le_add hs hgsum) (by norm_num)
      _ = 2 * (C1 + 2 * D ^ 2) * H * windowY X ε / Real.log X ^ (3 * A) := by ring
  · have h2 := href X H hx2 (not_lt.mp hc) hhi2
    have hsum := mean_square_of_pointwise hXpos.le hH1 hY0 hL1 hBA
      (f := fun n => termB X (windowY X ε) H (Real.log X ^ B) n) h2
    refine hsum.trans ?_
    calc 2 * D ^ 2 * H * windowY X ε / Real.log X ^ (3 * A)
        = 2 * D ^ 2 * (H * windowY X ε / Real.log X ^ (3 * A)) := by ring
      _ ≤ 2 * (C1 + 2 * D ^ 2) * (H * windowY X ε / Real.log X ^ (3 * A)) := by
          apply mul_le_mul_of_nonneg_right _ hcoef2
          nlinarith [hC1.le, sq_nonneg D]
      _ = 2 * (C1 + 2 * D ^ 2) * H * windowY X ε / Real.log X ^ (3 * A) := by ring

end LeanLab.KumchevLiu2007.P11

#print axioms LeanLab.KumchevLiu2007.P11.leaf_P11_termB_below_sqrt_scale_added_band
#print axioms LeanLab.KumchevLiu2007.P11.leaf_P11_termB_below_sqrt_scale_reference_pointwise
#print axioms LeanLab.KumchevLiu2007.P11.leaf_P11_termB_residue_below_sqrt_scale_split
