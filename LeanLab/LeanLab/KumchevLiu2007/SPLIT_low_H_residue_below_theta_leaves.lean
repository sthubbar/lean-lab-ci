/-
Kumchev and Liu 2007, P0088 page 16 display 53 below the written theta2 range,
the unwritten residue Task768.leaf_low_H_residue_below_theta.

For saving exponent A between one and two, the residue is proved with zero sorry
directly from the binomial moment bound Task791.low_H_exception_count_sub_two.
For A at least two, the residue is split along the circle method decomposition
Task556b.error_eq_major_add_minor into the major arc mean square and the minor
arc mean square on intervalNumbers X H, followed by the finite Chebyshev step
U1534.chebyshev_count. The minor arc leaf uses minorCoefficient directly and
avoids the refuted bulk Gallagher energy of
Task823.shorter_residue_bulk_obstruction.

No paper error is claimed. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp556b
import LeanLab.KumchevLiu2007.SPLIT_LargeEpsilon628_low_H_large_eps
import LeanLab.KumchevLiu2007.SPLIT_P11_lowH_major

namespace LeanLab.KumchevLiu2007.Task768r

open Real Complex LeanLab.KumchevLiu2007 Task556a
attribute [local instance] Classical.propDecidable

/-- P0088 page 16 display 53 below the written theta2 range for saving exponent
between one and two. Proved directly from Task791.low_H_exception_count_sub_two
since X ^ (1 / 8) ≤ X ^ (1 - ε) < H for ε ≤ 5 / 6 and X ≥ 2. -/
theorem low_H_residue_below_theta_sub_two (A : ℝ) (hA : 1 < A) (hA2 : A < 2) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (cntIoc (fun n => InH2 n ∧
            Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H : ℝ) ≤
            C * H / Real.log X ^ A := by
  refine ⟨1, one_pos, ?_⟩
  intro B hB ε hlo hhi
  obtain ⟨C, hC, hcount⟩ := Task791.low_H_exception_count_sub_two (by linarith) hA2
    (zero_lt_one.trans_le hB) (by linarith : 0 < ε) hhi
  obtain ⟨X0, hcount⟩ := Filter.eventually_atTop.mp hcount
  refine ⟨1, one_pos, C, max X0 2, hC, le_max_right _ _, ?_⟩
  intro X H hX hlow _ _ _ _ _
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hH : X ^ (1 / 8 : ℝ) ≤ H :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
      (by linarith : (1 / 8 : ℝ) ≤ 1 - ε)).trans hlow.le
  exact hcount X ((le_max_left _ _).trans hX) H hH

/-- P0088 pages 7 and 16, major arc mean square on the shorter residue
below the written theta2 range for A at least two. Controls the L2 norm of
majorError over intervalNumbers X H with exponent 3 * A. Split 2026-12-25,
job P11, along the four terms of page 7 display 28 in SPLIT_P11_lowH_major:
display 27 and display 24 for ε < 17/30 are PROVED there; the rest is
CONDITIONAL ON Task768e.leaf_termD_low_theta,
P11.leaf_P11_termB_residue_mean_square and
P11.leaf_P11_termC_wide_arcs_mean_square. UNWRITTEN RESIDUE, OPEN. -/
theorem leaf_low_H_residue_major_mean_square (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖majorError X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) :=
  P11.low_H_residue_major_mean_square_of_leaves A hA

/-- LEAF: P0088 pages 8 and 16, minor arc mean square on the shorter residue
below the written theta2 range for A at least two. Class HARD.
UNWRITTEN RESIDUE, OPEN, not a cited result. Controls the L2 norm of
minorCoefficient over intervalNumbers X H with exponent 3 * A. Avoids the
refuted bulk Gallagher energy of Task823.shorter_residue_bulk_obstruction. -/
theorem leaf_low_H_residue_minor_mean_square (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖minorCoefficient X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- P0088 pages 8 and 16, display 33 mean square on the shorter residue below
the written theta2 range for A at least two, assembled from the major arc and
minor arc mean square leaves via Task556b.error_eq_major_add_minor and
Task506aTask129b.mean_square_add. -/
theorem low_H_residue_mean_square_of_arcs (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H, err53 X ε B n ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  obtain ⟨B1, hB1, hm⟩ := leaf_low_H_residue_major_mean_square A hA
  obtain ⟨B2, hB2, he⟩ := leaf_low_H_residue_minor_mean_square A hA
  refine ⟨max B1 B2, hB1.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hlo hhi
  obtain ⟨η1, hη1, C1, X1, hC1, hX1, hm⟩ := hm B ((le_max_left _ _).trans hB) ε hlo hhi
  obtain ⟨η2, hη2, C2, X2, hC2, hX2, he⟩ := he B ((le_max_right _ _).trans hB) ε hlo hhi
  refine ⟨min η1 η2, lt_min hη1 hη2, 2 * C1 + 2 * C2, max X1 X2, by positivity,
    hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hx1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hx2 : X2 ≤ X := (le_max_right _ _).trans hX
  have hX1' : 1 ≤ X := by linarith
  have hY1 : 1 ≤ windowY X ε := by
    unfold windowY
    exact Real.one_le_rpow hX1' (by linarith)
  have hθ1 : H < windowY X ε ^ (2 / 3 + η1) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [min_le_left η1 η2]))
  have hθ2 : H < windowY X ε ^ (2 / 3 + η2) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith [min_le_right η1 η2]))
  have hmaj := hm X H hx1 hlow hHX hHY hH718 hshort hθ1
  have hmin := he X H hx2 hlow hHX hHY hH718 hshort hθ2
  have hs := Task506aTask129b.mean_square_add (intervalNumbers X H)
    (majorError X (windowY X ε) H (Real.log X ^ B))
    (minorCoefficient X (windowY X ε) H (Real.log X ^ B))
  have herr : ∀ n, err53 X ε B n =
      ‖majorError X (windowY X ε) H (Real.log X ^ B) n +
        minorCoefficient X (windowY X ε) H (Real.log X ^ B) n‖ := by
    intro n
    unfold err53
    rw [Task556b.error_eq_major_add_minor X ε B H n]
  simp_rw [herr]
  calc
    _ ≤ _ := hs
    _ ≤ 2 * (C1 * H * windowY X ε / Real.log X ^ (3 * A)) +
        2 * (C2 * H * windowY X ε / Real.log X ^ (3 * A)) := by linarith
    _ = _ := by ring

/-- P0088 page 16 display 53 on the shorter residue below the written theta2
range for A at least two, from the mean square by Chebyshev's inequality
U1534.chebyshev_count. -/
theorem low_H_residue_count_of_mean_square (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (cntIoc (fun n => InH2 n ∧
            Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H : ℝ) ≤
            C * H / Real.log X ^ A := by
  obtain ⟨B0, hB0, hmean⟩ := low_H_residue_mean_square_of_arcs A hA
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hlo hhi
  obtain ⟨η, hη, C, X0, hC, hX0, hmean⟩ := hmean B hB ε hlo hhi
  refine ⟨η, hη, C, X0, hC, hX0, ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  set T := Real.sqrt (windowY X ε) * Real.log X ^ (-A) with hTdef
  have hT : 0 < T := mul_pos (Real.sqrt_pos.mpr hYpos) (Real.rpow_pos_of_pos hLpos _)
  set s := (Finset.range (⌊X + H⌋₊ + 1)).filter (fun n : ℕ => X < (n : ℝ)) with hsdef
  have hsub : ((Finset.range (⌊X + H⌋₊ + 1)).filter (fun n : ℕ =>
      X < (n : ℝ) ∧ InH2 n ∧ T < err53 X ε B n)) ⊆
      s.filter (fun n => T ≤ |err53 X ε B n|) := by
    intro n hn
    obtain ⟨hr, hXn, _, he⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr, hXn⟩,
      he.le.trans (le_abs_self _)⟩
  have hcard : (cntIoc (fun n => InH2 n ∧ T < err53 X ε B n) X H : ℝ) ≤
      ((s.filter (fun n => T ≤ |err53 X ε B n|)).card : ℝ) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
    simpa only [cntIoc, Finset.filter_congr_decidable] using hcast
  have hcheb := U1534.chebyshev_count s (err53 X ε B) hT
  have hcnt := (mul_le_mul_of_nonneg_right hcard (sq_nonneg T)).trans hcheb
  have hsum := hmean X H hX hlow hHX hHY hH718 hshort hθ
  unfold intervalNumbers at hsum
  have hTsq : T ^ 2 = windowY X ε * Real.log X ^ (-2 * A) := by
    rw [hTdef, mul_pow, Real.sq_sqrt hYpos.le]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    congr 1
    push_cast
    ring
  have heq : C * H / Real.log X ^ A * T ^ 2 =
      C * H * windowY X ε / Real.log X ^ (3 * A) := by
    rw [hTsq, div_eq_mul_inv, div_eq_mul_inv,
      ← Real.rpow_neg hLpos.le, ← Real.rpow_neg hLpos.le]
    calc C * H * Real.log X ^ (-A) * (windowY X ε * Real.log X ^ (-2 * A)) =
        C * H * windowY X ε * (Real.log X ^ (-A) * Real.log X ^ (-2 * A)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hLpos]
        congr 1
        congr 1
        ring
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hT)).mp
    (by simpa only [mul_comm (T ^ 2)] using (hcnt.trans hsum).trans_eq heq.symm)

/-- Exact twin of Task768.leaf_low_H_residue_below_theta: proved with zero sorry
for A between one and two from Task791.low_H_exception_count_sub_two, and
reduced for A at least two to the major and minor arc mean square leaves. -/
theorem low_H_residue_below_theta_of_split (A : ℝ) (hA : 1 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (cntIoc (fun n => InH2 n ∧
            Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H : ℝ) ≤
            C * H / Real.log X ^ A := by
  by_cases hA2 : A < 2
  · exact low_H_residue_below_theta_sub_two A hA hA2
  · exact low_H_residue_count_of_mean_square A (not_lt.mp hA2)

end LeanLab.KumchevLiu2007.Task768r
