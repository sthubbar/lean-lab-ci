/-
P0088 page 16 display 53 and its unwritten large epsilon residue.
The corrected block mean square handles every H at least X to the
seven eighteenths plus epsilon. Only a smaller H residue remains a leaf.
The paper does not assert that residue. No paper error is claimed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.EndpointThreshold768
import LeanLab.KumchevLiu2007.Block628
import LeanLab.KumchevLiu2007.SPLIT_low_H_large_eps_of_shorter_residue
import LeanLab.KumchevLiu2007.SPLIT_low_H_shorter_residue_by_theta

namespace LeanLab.KumchevLiu2007.Task628

open Real Complex Filter LeanLab.KumchevLiu2007 Task556a
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 2 display 5: the square window forces every represented
integer to be at least Y over four. -/
theorem block_windowPairs_empty_below (X Y : ℝ) (hY : 0 ≤ Y) (n : ℕ)
    (hn : (n : ℝ) < Y / 4) : windowPairs X Y n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨_, _, _, hl, _, he⟩ := Finset.mem_filter.mp hv
  have hs := Real.sq_sqrt hY
  have hr := Real.sqrt_nonneg Y
  have hm := Nat.cast_nonneg (α := ℝ) v.2
  have hv1 := Nat.cast_nonneg (α := ℝ) v.1
  have he' : (v.1 : ℝ) + (v.2 : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast he
  have hsq : (Real.sqrt Y / 2) ^ 2 ≤ (v.2 : ℝ) ^ 2 :=
    (sq_le_sq₀ (by positivity) hm).mpr hl
  nlinarith

/-- P0088 page 16 display 53: below the support both the rough count and
the singular integral vanish, so the display 53 error is zero. -/
theorem block_err53_vanish_below (X ε B : ℝ) (n : ℕ) (hY : 0 ≤ windowY X ε)
    (hn : (n : ℝ) < windowY X ε / 4) : err53 X ε B n = 0 := by
  simp [err53, roughCount, singInt,
    block_windowPairs_empty_below X _ hY n hn]

/-- The page 16 choice of Y eventually exceeds eight times X when epsilon
exceeds five sixths. This is a support consequence for the lab's large range. -/
theorem block_eventually_large_window (ε : ℝ) (hε : 5 / 6 < ε) :
    ∀ᶠ X : ℝ in atTop, 2 ≤ X ∧ 2 * X < windowY X ε / 4 := by
  have hd : 0 < ε / 2 - 5 / 12 := by linarith
  have hp : ∀ᶠ X : ℝ in atTop, 12 ≤ X ^ (ε / 2 - 5 / 12) :=
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 12)
  filter_upwards [hp, eventually_ge_atTop (2 : ℝ)] with X hp hX
  refine ⟨hX, ?_⟩
  have hX0 : 0 < X := by linarith
  have he : windowY X ε = X * X ^ (ε / 2 - 5 / 12) := by
    unfold windowY
    rw [show (7 / 12 + ε / 2 : ℝ) = 1 + (ε / 2 - 5 / 12) by ring,
      Real.rpow_add hX0, Real.rpow_one]
  rw [he]
  nlinarith

/-- P0088 page 16 display 53, derived support reduction: for epsilon above
five sixths there are eventually no error exceptions anywhere with H at most X. -/
theorem block_eq53_very_large_eps (A B ε : ℝ) (hε : 5 / 6 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, 0 ≤ H → H ≤ X →
      cntIoc (fun n => InH2 n ∧
        Real.sqrt (windowY X ε) * Real.log X ^ (-A) <
          err53 X ε B n) X H = 0 := by
  filter_upwards [block_eventually_large_window ε hε] with X hX
  intro H hH hHX
  unfold cntIoc
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn
  obtain ⟨hr, _, _, herr⟩ := hn
  have hnf : n ≤ ⌊X + H⌋₊ := Nat.lt_succ_iff.mp hr
  have hnr : (n : ℝ) ≤ X + H :=
    (Nat.cast_le.mpr hnf).trans (Nat.floor_le (by linarith [hX.1]))
  have hY : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX.1]) _
  rw [block_err53_vanish_below X ε B n hY (by linarith [hX.2])] at herr
  exact (not_lt_of_ge (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (Real.log_nonneg (by linarith [hX.1])) _))) herr

/-- Page 16 display 53 by finite Chebyshev on the window range.
CONDITIONAL ON the two corrected block inputs through the mean square. -/
theorem count_of_window_mean_square (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ windowY X ε →
        (cntIoc (fun n => InH2 n ∧
          Real.sqrt (windowY X ε) * Real.log X ^ (-A) <
            err53 X ε B n) X H : ℝ) ≤
          C * H / Real.log X ^ A := by
  obtain ⟨B0, hB0, hmean⟩ := weighted_window_mean_square (3 * A) (by positivity)
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hε
  obtain ⟨C, X0, hC, hX0, hmean⟩ := hmean B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHY
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hYpos : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos hXpos _
  let T := Real.sqrt (windowY X ε) * Real.log X ^ (-A)
  have hT : 0 < T := mul_pos (Real.sqrt_pos.mpr hYpos) (Real.rpow_pos_of_pos hLpos _)
  let s := (Finset.range (⌊X + H⌋₊ + 1)).filter (fun n : ℕ => X < (n : ℝ))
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
  have hTsq : T ^ 2 = windowY X ε * Real.log X ^ (-2 * A) := by
    dsimp [T]
    rw [mul_pow, Real.sq_sqrt hYpos.le]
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

/-- P0088 page 16, parameter separation for the unwritten residue. If H is
above X to one minus epsilon and below X to seven eighteenths plus epsilon,
then epsilon is above eleven thirty sixths. -/
theorem low_H_epsilon {X H ε : ℝ} (hX : 1 < X)
    (hlo : X ^ (1 - ε) < H) (hhi : H < X ^ (7 / 18 + ε)) :
    11 / 36 < ε := by
  have h := (Real.rpow_lt_rpow_left_iff hX).mp (hlo.trans hhi)
  linarith

/-- LEAF, UNWRITTEN RESIDUE. This is only the part of the sealed
Task516a.eq53_large_eps not supplied by the corrected block mean square or
by empty support. P0088 page 16 display 53 is the reference for the error
and threshold. The paper does not state this H range. It is not cited as
a proved paper result. The upper bounds H below X to seven eighteenths
plus epsilon and H at most Y remove the parts already handled separately.
No small parameter test certified a counterexample. -/
theorem low_H_large_eps (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 36 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
        H < X ^ (7 / 18 + ε) →
        (cntIoc (fun n => InH2 n ∧
          Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H : ℝ) ≤
          C * H / Real.log X ^ A := by
  by_cases hs : A < 1
  · refine ⟨1, one_pos, ?_⟩
    intro B hB ε hlo _
    obtain ⟨X0, hzero⟩ := Filter.eventually_atTop.mp
      (Task768.small_saving_zero_exceptions hA hs (zero_lt_one.trans_le hB) (by linarith : 0 < ε))
    refine ⟨1, max X0 2, one_pos, le_max_right _ _, ?_⟩
    intro X H hX hlow _ _ _
    have hx : 2 ≤ X := (le_max_right _ _).trans hX
    rw [hzero X ((le_max_left _ _).trans hX) H, Nat.cast_zero, one_mul]
    exact div_nonneg ((Real.rpow_pos_of_pos (by linarith : 0 < X) _).trans hlow).le
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  · by_cases ha : A = 1
    · subst A
      refine ⟨1, one_pos, ?_⟩
      intro B hB ε hlo hhi
      obtain ⟨X0, hbound⟩ := Filter.eventually_atTop.mp
        (Task768.one_saving_exception_bound (zero_lt_one.trans_le hB) (by linarith : 0 < ε))
      refine ⟨132098, max X0 2, by norm_num, le_max_right _ _, ?_⟩
      intro X H hX hlow _ _ _
      have hx : 2 ≤ X := (le_max_right _ _).trans hX
      have hH : X ^ (1/8 : ℝ) ≤ H := (Real.rpow_le_rpow_of_exponent_le
        (by linarith : 1 ≤ X) (by linarith : (1/8 : ℝ) ≤ 1-ε)).trans hlow.le
      simpa only [Real.rpow_one] using hbound X ((le_max_left _ _).trans hX) H hH
    · apply Task768.low_H_large_eps_of_shorter_residue weighted_block_mean_square A hA
      -- P0088 page 16 leaves this shorter count unwritten for A greater than one.
      -- Split by theta2 into cited display 53 and the unwritten residue.
      exact Task768.low_H_shorter_residue_of_theta_split A
        (lt_of_le_of_ne (not_lt.mp hs) (Ne.symm ha))

/-- Page 2 display 5, support bookkeeping for page 16 display 53.
Every exception lies below X plus Y. This supplies an upstream support
comparison without importing Decomp129 or the sealed target. -/
theorem exception_count_le_window (A B ε X H : ℝ) (hX : 1 ≤ X) :
    cntIoc (fun n => InH2 n ∧
      Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H ≤
    cntIoc (fun n => InH2 n ∧
      Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n)
        X (windowY X ε) := by
  unfold cntIoc
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
  obtain ⟨_, hXn, hnH2, herr⟩ := hn
  have hYnn : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
  have hnY : (n : ℝ) < X + windowY X ε := by
    by_contra h
    have hge := not_lt.mp h
    rw [Eq33Window1117.err53_vanish_above X ε B n hYnn hge] at herr
    exact (not_lt_of_ge (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (Real.log_nonneg hX) _))) herr
  exact ⟨Nat.lt_succ_of_le (Nat.le_floor hnY.le), hXn, hnH2, herr⟩

/-- P0088 page 16 display 53, repaired assembly for the exact named large
epsilon target. CONDITIONAL ON major_arc_block, rough_block_energy and
low_H_large_eps. Above the block mean square lower bound use Chebyshev.
Below it only the strictly smaller unwritten leaf is used. Above epsilon
five sixths use empty support. No refuted Task556 leaf is used. -/
theorem large_eps_from_repaired_blocks (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → 5 / 18 < ε → X ^ (1 - ε) < H → H ≤ X →
        (cntIoc (fun n => InH2 n ∧
          Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H : ℝ) ≤
          C * H / Real.log X ^ A := by
  obtain ⟨B1, hB1, hw⟩ := count_of_window_mean_square A hA
  obtain ⟨B2, hB2, hl⟩ := low_H_large_eps A hA
  refine ⟨max B1 B2, hB1.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε
  by_cases hepshi : ε ≤ 5 / 6
  · obtain ⟨C1, X1, hC1, hX1, hw⟩ := hw B ((le_max_left _ _).trans hB) ε hε
    by_cases hepslo : 11 / 36 < ε
    · obtain ⟨C2, X2, hC2, hX2, hl⟩ := hl B ((le_max_right _ _).trans hB) ε hepslo hepshi
      refine ⟨max C1 C2, max X1 X2, hC1.trans_le (le_max_left _ _),
        hX1.trans (le_max_left _ _), ?_⟩
      intro X H hX h518 hlow hHX
      have hx1 : X1 ≤ X := (le_max_left _ _).trans hX
      have hx2 : X2 ≤ X := (le_max_right _ _).trans hX
      have hX1' : 1 < X := by linarith [hX1.trans hx1]
      have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos (Real.log_pos hX1') _
      have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos (by linarith) _
      have hYX : windowY X ε ≤ X := by
        unfold windowY
        calc X ^ (7 / 12 + ε / 2) ≤ X ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX1'.le (by linarith)
          _ = X := Real.rpow_one X
      have hlocal : ∀ J : ℝ, X ^ (1 - ε) < J → J ≤ X → J ≤ windowY X ε →
          (cntIoc (fun n => InH2 n ∧
            Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X J : ℝ) ≤
            max C1 C2 * J / Real.log X ^ A := by
        intro J hjlow hjX hjY
        have hJ : 0 ≤ J := (Real.rpow_nonneg (by linarith) _).trans hjlow.le
        by_cases hj : X ^ (7 / 18 + ε) ≤ J
        · exact (hw X J hx1 hj hjY).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ) hLA.le)
        · exact (hl X J hx2 hjlow hjX hjY (not_le.mp hj)).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hJ) hLA.le)
      by_cases hHY : H ≤ windowY X ε
      · exact hlocal H hlow hHX hHY
      · have hYH : windowY X ε ≤ H := (not_le.mp hHY).le
        have hYlow : X ^ (1 - ε) < windowY X ε := by
          unfold windowY
          exact Real.rpow_lt_rpow_of_exponent_lt hX1' (by linarith)
        have hcnt := hlocal (windowY X ε) hYlow hYX le_rfl
        exact (Nat.cast_le.mpr (exception_count_le_window A B ε X H hX1'.le)).trans
          (hcnt.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hYH (hC1.trans_le (le_max_left _ _)).le) hLA.le))
    · refine ⟨C1, X1, hC1, hX1, ?_⟩
      intro X H hX h518 hlow hHX
      have hX1' : 1 < X := by linarith [hX1.trans hX]
      have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos (by linarith) _
      have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos (Real.log_pos hX1') _
      have hYlo : X ^ (7 / 18 + ε) ≤ windowY X ε := by
        unfold windowY
        exact Real.rpow_le_rpow_of_exponent_le hX1'.le (by linarith)
      have hHlo : X ^ (7 / 18 + ε) ≤ H := by
        by_contra h
        exact hepslo (low_H_epsilon hX1' hlow (not_le.mp h))
      by_cases hHY : H ≤ windowY X ε
      · exact hw X H hX hHlo hHY
      · have hYH : windowY X ε ≤ H := (not_le.mp hHY).le
        have hcnt := hw X (windowY X ε) hX hYlo le_rfl
        exact (Nat.cast_le.mpr (exception_count_le_window A B ε X H hX1'.le)).trans
          (hcnt.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hYH hC1.le) hLA.le))
  · have heps := not_le.mp hepshi
    obtain ⟨X0, hz⟩ := Filter.eventually_atTop.mp (block_eq53_very_large_eps A B ε heps)
    refine ⟨1, max 2 X0, one_pos, le_max_left _ _, ?_⟩
    intro X H hX _ hlow hHX
    have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
    have hH : 0 ≤ H := (Real.rpow_nonneg (by linarith) _).trans hlow.le
    rw [hz X ((le_max_right _ _).trans hX) H hH hHX, Nat.cast_zero]
    exact div_nonneg (by linarith) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)

end LeanLab.KumchevLiu2007.Task628

#print axioms LeanLab.KumchevLiu2007.Task628.block_windowPairs_empty_below
#print axioms LeanLab.KumchevLiu2007.Task628.block_err53_vanish_below
#print axioms LeanLab.KumchevLiu2007.Task628.block_eventually_large_window
#print axioms LeanLab.KumchevLiu2007.Task628.block_eq53_very_large_eps
#print axioms LeanLab.KumchevLiu2007.Task628.count_of_window_mean_square
#print axioms LeanLab.KumchevLiu2007.Task628.low_H_epsilon
#print axioms LeanLab.KumchevLiu2007.Task628.low_H_large_eps
#print axioms LeanLab.KumchevLiu2007.Task628.exception_count_le_window
#print axioms LeanLab.KumchevLiu2007.Task628.large_eps_from_repaired_blocks

namespace LeanLab.KumchevLiu2007.Task711

open Real Filter Task556a
open scoped Topology

/-- P0088 page 16 display 53, a derived parameter test for the unwritten
leaf. The single power H equal to X to twenty five thirty sixths belongs
to the low H domain for every permitted epsilon and every X above one. -/
theorem low_H_power_witness (X ε : ℝ) (hX : 1 < X) (hε : 11 / 36 < ε) :
    X ^ (1 - ε) < X ^ (25 / 36 : ℝ) ∧
      X ^ (25 / 36 : ℝ) ≤ X ∧
      X ^ (25 / 36 : ℝ) ≤ Task556a.windowY X ε ∧
      X ^ (25 / 36 : ℝ) < X ^ (7 / 18 + ε) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt hX (by linarith)
  · calc X ^ (25 / 36 : ℝ) ≤ X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX.le (by norm_num)
         _ = X := Real.rpow_one X
  · unfold Task556a.windowY
    exact Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)
  · exact Real.rpow_lt_rpow_of_exponent_lt hX (by linarith)

/-- P0088 page 16 display 53, a derived obstruction to enlargement.
On the low H power witness, enlargement to X to seven eighteenths plus
epsilon loses more than every fixed logarithmic power. This is a scalar
route obstruction and does not refute the exceptional count statement. -/
theorem low_H_enlargement_loss (ε K C : ℝ) (hε : 11 / 36 < ε) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop,
      C * X ^ (25 / 36 : ℝ) * Real.log X ^ K < X ^ (7 / 18 + ε) := by
  have hd : 0 < ε - 11 / 36 := by linarith
  have ht := (isLittleO_log_rpow_rpow_atTop K hd).bound
    (show 0 < 1 / (2 * C) by positivity)
  filter_upwards [ht, eventually_gt_atTop (1 : ℝ)] with X hb hX
  have hXp : 0 < X := by linarith
  have hLp : 0 < Real.log X := Real.log_pos hX
  have hb' : Real.log X ^ K ≤ 1 / (2 * C) * X ^ (ε - 11 / 36) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hLp.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hXp.le _)] using hb
  have hp : 0 < X ^ (ε - 11 / 36) := Real.rpow_pos_of_pos hXp _
  have hc : C * Real.log X ^ K < X ^ (ε - 11 / 36) := by
    have hm := mul_le_mul_of_nonneg_left hb' hC.le
    have he : C * (1 / (2 * C) * X ^ (ε - 11 / 36)) =
        X ^ (ε - 11 / 36) / 2 := by field_simp
    rw [he] at hm
    linarith
  calc C * X ^ (25 / 36 : ℝ) * Real.log X ^ K =
      X ^ (25 / 36 : ℝ) * (C * Real.log X ^ K) := by ring
    _ < X ^ (25 / 36 : ℝ) * X ^ (ε - 11 / 36) :=
      mul_lt_mul_of_pos_left hc (Real.rpow_pos_of_pos hXp _)
    _ = X ^ (7 / 18 + ε) := by
      rw [← Real.rpow_add hXp]
      congr 1
      ring

/-- P0088 page 16 display 53, a derived obstruction to a trivial count
proof. Even on the exact low H domain, H plus one cannot be bounded by
C H over log X to A for a fixed positive A and all large X. This does not
assert a lower bound for the actual exceptional count. -/
theorem low_H_trivial_count_obstruction (A ε : ℝ) (hA : 0 < A) (hε : 11 / 36 < ε) :
    ¬ ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
      H < X ^ (7 / 18 + ε) → H + 1 ≤ C * H / Real.log X ^ A := by
  rintro ⟨C, X0, hC, hX0, h⟩
  have ht : ∀ᶠ X : ℝ in atTop, C + 1 ≤ Real.log X ^ A :=
    ((tendsto_rpow_atTop hA).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (C + 1))
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp ht
  let X := max (max X0 X1) 2
  have hx0 : X0 ≤ X := (le_max_left _ _).trans (le_max_left _ _)
  have hx1 : X1 ≤ X := (le_max_right _ _).trans (le_max_left _ _)
  have hx2 : 2 ≤ X := le_max_right _ _
  have hX : 1 < X := by linarith
  obtain ⟨hlo, hhi, hY, hmean⟩ := low_H_power_witness X ε hX hε
  have hc := h X (X ^ (25 / 36 : ℝ)) hx0 hlo hhi hY hmean
  have hL := hX1 X hx1
  have hLp : 0 < Real.log X ^ A :=
    Real.rpow_pos_of_pos (Real.log_pos hX) _
  have hHp : 0 < X ^ (25 / 36 : ℝ) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hlt : C * X ^ (25 / 36 : ℝ) / Real.log X ^ A < X ^ (25 / 36 : ℝ) := by
    apply (div_lt_iff₀ hLp).mpr
    nlinarith
  linarith

end LeanLab.KumchevLiu2007.Task711

#print axioms LeanLab.KumchevLiu2007.Task711.low_H_power_witness

#print axioms LeanLab.KumchevLiu2007.Task711.low_H_enlargement_loss

#print axioms LeanLab.KumchevLiu2007.Task711.low_H_trivial_count_obstruction
