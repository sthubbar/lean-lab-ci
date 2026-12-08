/-
Kumchev and Liu 2007, P0088 page 16 display 53 for theta2 at least 2/3 plus a
margin, the cited leaf leaf_display53_theta of
SPLIT_low_H_shorter_residue_by_theta.lean, split along the lab's block reading
of page 8 Proposition 1 display 33.

The lab already carries display 33 on short blocks of n, of length from
X ^ (7/18 + eps) P ^ (-4) up to Y P ^ (-4), as Task628.weighted_block_mean_square.
Page 15 verifies hypothesis A2.3 by Lemma 3.4 whenever theta2 is at least 2/3
plus epsilon, which only asks the block length to be at least about Y ^ (2/3 + eta).
The one new LEAF is display 33 on the blocks of the low slice from
Y ^ (2/3 + eta) P ^ (-4) up to X ^ (7/18 + eps) P ^ (-4). Proved here: the
block cutting of the interval, and the Chebyshev step from display 33 to
display 53, the same step as Task516a.eq53_prop1.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Block628
import LeanLab.KumchevLiu2007.SPLIT_block_low_theta_arcs

namespace LeanLab.KumchevLiu2007.Task768b

open Real LeanLab.KumchevLiu2007 Task556a
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 8 Proposition 1 display 33 on short blocks of n, for the low theta2 slice. Class HARD.
CITED. Page 16 before display 53: theta2 at least 2/3 plus epsilon gives
A2.3 by page 15 Lemma 3.4. Block length from Y ^ (2/3 + eta) P ^ (-4) to
below X ^ (7/18 + eps) P ^ (-4), P = L ^ B; above that see
Task628.weighted_block_mean_square. Paper epsilon: min of eps and eta/2.
Block form: the lab reading of Eq33Window1117.
Split p2: proved by Task768c from two arc LEAFs. -/
theorem leaf_block_mean_square_low_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X X' H : ℝ,
          X0 ≤ X → X ≤ X' → X' ≤ X + windowY X ε →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          (∑ n ∈ intervalNumbers X' H, err53 X ε B n ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ A :=
  Task768c.block_mean_square_low_theta_of_arcs A hA

/-- P0088 page 8 display 33 on every block of length from
Y ^ (2/3 + eta) P ^ (-4) to Y P ^ (-4), from Task628.weighted_block_mean_square
above X ^ (7/18 + eps) P ^ (-4) and the low slice LEAF below it. -/
theorem block_mean_square_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X X' H : ℝ,
          X0 ≤ X → X ≤ X' → X' ≤ X + windowY X ε →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          (∑ n ∈ intervalNumbers X' H, err53 X ε B n ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ A := by
  obtain ⟨B1, hB1, h1⟩ := Task628.weighted_block_mean_square A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_block_mean_square_low_theta A hA
  refine ⟨max B1 B2, hB1.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε hε56 η hη
  obtain ⟨C1, X1, hC1, hX1, h1⟩ := h1 B ((le_max_left _ _).trans hB) ε hε
  obtain ⟨C2, X2, hC2, hX2, h2⟩ := h2 B ((le_max_right _ _).trans hB) ε hε hε56 η hη
  refine ⟨max C1 C2, max X1 X2, hC1.trans_le (le_max_left _ _),
    hX1.trans (le_max_left _ _), ?_⟩
  intro X X' H hX hXX' hX'Y hlo hhi
  have hx1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hx2 : X2 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hP : 0 ≤ (Real.log X ^ B) ^ (-4 : ℤ) :=
    zpow_nonneg (Real.rpow_nonneg (Real.log_pos (by linarith)).le _) _
  have hH : 0 ≤ H :=
    (mul_nonneg (Real.rpow_nonneg hYpos.le _) hP).trans hlo
  have hK : ∀ C C' : ℝ, C ≤ C' →
      C * H * windowY X ε / Real.log X ^ A ≤ C' * H * windowY X ε / Real.log X ^ A := by
    intro C C' hCC
    apply div_le_div_of_nonneg_right _ hLA.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hH) hYpos.le
  by_cases hcase : H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ)
  · exact (h2 X X' H hx2 hXX' hX'Y hlo hcase hhi).trans (hK _ _ (le_max_right _ _))
  · exact (h1 X X' H hx1 hXX' hX'Y (not_lt.mp hcase) hhi).trans (hK _ _ (le_max_left _ _))

/-- P0088 page 8 display 33 over the interval from X to X + H, for
Y ^ (2/3 + eta) at most H at most Y, by cutting it into blocks of length
Y P ^ (-4), the same cutting as Eq33Window1117.eq33_window_range_of_blocks. -/
theorem interval_mean_square_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε →
          (∑ n ∈ intervalNumbers X H, err53 X ε B n ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ A := by
  obtain ⟨B0, hB0, hb⟩ := block_mean_square_theta A hA
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hε hε56 η hη
  obtain ⟨C, X0, hC, hX0, hb⟩ := hb B hB ε hε hε56 η hη
  refine ⟨2 * C, max X0 3, by positivity, hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hHlo hHY
  have hX0X : X0 ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3
  have hLB : 1 ≤ Real.log X ^ B := Real.one_le_rpow hlog1 (hB0.le.trans hB)
  have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos (by linarith) A
  have hp2pos : 0 < (Real.log X ^ B) ^ (-4 : ℤ) := zpow_pos (by linarith) _
  have hp2le : (Real.log X ^ B) ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ hLB (by norm_num))
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hlopos : 0 < windowY X ε ^ (2 / 3 + η) := Real.rpow_pos_of_pos hYpos _
  have hHpos : 0 < H := lt_of_lt_of_le hlopos hHlo
  have hKnn : 0 ≤ C * windowY X ε / Real.log X ^ A :=
    div_nonneg (mul_nonneg hC.le hYpos.le) hLA.le
  unfold intervalNumbers
  by_cases hcase : H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ)
  · have hlo : windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H := by
      have h1 : windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤
          windowY X ε ^ (2 / 3 + η) * 1 :=
        mul_le_mul_of_nonneg_left hp2le hlopos.le
      linarith
    have h1 := hb X X H hX0X le_rfl (by linarith) hlo hcase
    unfold intervalNumbers at h1
    refine h1.trans ?_
    have e1 : C * H * windowY X ε / Real.log X ^ A =
        (C * windowY X ε / Real.log X ^ A) * H := by ring
    have e2 : 2 * C * H * windowY X ε / Real.log X ^ A =
        2 * ((C * windowY X ε / Real.log X ^ A) * H) := by ring
    rw [e1, e2]
    linarith [mul_nonneg hKnn hHpos.le]
  · rw [not_le] at hcase
    have h5 := Eq33Window1117.sum_interval_le_of_blocks (fun n => err53 X ε B n ^ 2)
      (fun n => sq_nonneg _) X H (windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ))
      (C * windowY X ε / Real.log X ^ A) hXpos.le (mul_pos hYpos hp2pos) hcase.le hKnn
      (by
        intro X' hXX' hX'H
        have h1 := hb X X' (windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ)) hX0X hXX'
          (by linarith) (mul_le_mul_of_nonneg_right (hHlo.trans hHY) hp2pos.le) le_rfl
        unfold intervalNumbers at h1
        refine h1.trans (le_of_eq ?_)
        ring)
    refine h5.trans (le_of_eq ?_)
    ring

/-- P0088 page 16 display 53 in the lab count form for theta2 at least
2/3 plus eta, from display 33 by Chebyshev's inequality, the same step as
Task516a.eq53_prop1. The exact statement of
Task768.leaf_display53_theta. -/
theorem display53_theta_of_blocks (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε →
          (cntIoc (fun n => InH2 n ∧
            Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H : ℝ) ≤
            C * H / Real.log X ^ A := by
  obtain ⟨B0, hB0, hmean⟩ := interval_mean_square_theta (3 * A) (by positivity)
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hε hε56 η hη
  obtain ⟨C, X0, hC, hX0, hmean⟩ := hmean B hB ε hε hε56 η hη
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHY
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
  have hsum := hmean X H hX hH hHY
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

end LeanLab.KumchevLiu2007.Task768b

#print axioms LeanLab.KumchevLiu2007.Task768b.block_mean_square_theta
#print axioms LeanLab.KumchevLiu2007.Task768b.interval_mean_square_theta
#print axioms LeanLab.KumchevLiu2007.Task768b.display53_theta_of_blocks
