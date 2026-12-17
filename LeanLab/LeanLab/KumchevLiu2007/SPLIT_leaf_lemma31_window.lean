/-
Split of `Eq33RouteD.SplitB.leaf_lemma31_window` into a single dyadic block
estimate, the dyadic partition identity for the coefficient, and the dyadic
block count. The assembly recombines the blocks by Cauchy.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_case1_small_D
import LeanLab.KumchevLiu2007.TypeOneWeightedBlocks788

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SplitB

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: the single dyadic block estimate, one estimate, obtained by fixing
the block scale R and applying the short quadratic mean square bound to a
coefficient supported on that one block, with the logarithmic saving A + 2. -/
theorem leaf_lemma31_block_bound (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 11 / 36 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ R : ℝ, 1 ≤ R →
        R * Real.log X ^ B ≤ 2 * windowY X ε ^ (1 / 4 : ℝ) →
        ∀ c : ℕ → ℂ, (∀ r : ℕ, ‖c r‖ ≤ (r.divisors.card : ℝ)) →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ r ∈ m.divisors.filter
                (fun r : ℕ => R ≤ (r : ℝ) ∧ (r : ℝ) < 2 * R), c r) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ (A + 2) := by
  obtain ⟨B0, C, hB0, hC, h⟩ :=
    BlockSplit628.type_one_weighted_square_blocks (A + 2) (by linarith)
  refine ⟨B0, hB0, fun B hB ε hε hεhi => ?_⟩
  obtain ⟨X0, hX0, hWin⟩ := h B hB ε hε (by linarith)
  refine ⟨C, max X0 (Real.exp 1), hC, hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hHlo hHhi α q a hcop hqlo hqhi hclose R hR hcap c hc
  have hX' : X0 ≤ X := (le_max_left _ _).trans hX
  have hX2 : 2 ≤ X := hX0.trans hX'
  have hX0' : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hX0').2 ((le_max_right _ _).trans hX)
  have hP1 : 1 ≤ Real.log X ^ B :=
    Real.one_le_rpow hL1 (hB0.le.trans hB)
  have hPneg : (Real.log X ^ B) ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have hlo := (mul_le_of_le_one_right (Real.rpow_nonneg hX0'.le _) hPneg).trans hHlo
  have hhi : H ≤ X := hHhi.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
        (show 1 - ε ≤ 1 by linarith))
  simpa only [BlockSplit628.quadraticEnergy, BlockSplit628.cofactorTypeIWeight] using
    hWin X H hX' hlo hhi α q a hcop hqlo hqhi hclose R hR hcap c (fun n _ => hc n)

/-- LEAF: the dyadic partition identity, rewriting the divisor sum of the
coefficient as the sum over dyadic blocks below 2^J. -/
theorem leaf_lemma31_dyadic_partition {U : ℝ} {J : ℕ} (hU : U ≤ (2 : ℝ) ^ J)
    (b : ℕ → ℂ) (hb : ∀ r : ℕ, b r ≠ 0 → 1 ≤ r ∧ (r : ℝ) < U) (m : ℕ) :
    ∑ r ∈ m.divisors, b r =
      ∑ j ∈ Finset.range J,
        ∑ r ∈ m.divisors.filter
          (fun r : ℕ => (2 : ℝ) ^ j ≤ (r : ℝ) ∧ (r : ℝ) < 2 * (2 : ℝ) ^ j), b r := by
  let S := m.divisors.filter (fun r => b r ≠ 0)
  have hS (r : ℕ) (hr : r ∈ S) : r ≠ 0 ∧ r < 2 ^ J := by
    obtain ⟨hpos, hlt⟩ := hb r (Finset.mem_filter.mp hr).2
    exact ⟨by omega, by exact_mod_cast hlt.trans_le hU⟩
  calc
    _ = ∑ r ∈ S, b r := (Finset.sum_filter_ne_zero (f := b) _).symm
    _ = _ := (Eq33RouteD.dyadic_partition S J b hS).trans (by
      apply Finset.sum_congr rfl
      intro j _
      rw [show S.filter (fun r : ℕ => (2 : ℝ) ^ j ≤ (r : ℝ) ∧
          (r : ℝ) < 2 * (2 : ℝ) ^ j) =
          (m.divisors.filter (fun r : ℕ => (2 : ℝ) ^ j ≤ (r : ℝ) ∧
          (r : ℝ) < 2 * (2 : ℝ) ^ j)).filter (fun r => b r ≠ 0) by
        simp only [S, Finset.filter_filter, and_comm]]
      exact Finset.sum_filter_ne_zero (f := b) _)

/-- LEAF: the dyadic block count estimate, bounding the number of blocks J
covering all coefficients by a constant times the logarithm, with the exact
scale comparison for each block index. -/
theorem leaf_lemma31_dyadic_count (X ε B : ℝ) (hX : 0 < X)
    (hLX : 4 ≤ Real.log X) (hε : 0 < ε) (hεhi : ε ≤ 11 / 36) (hB : 0 < B) :
    ∃ J : ℕ,
      (2 * windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-1 : ℤ) ≤
        (2 : ℝ) ^ J) ∧
      (∀ j : ℕ, j < J →
        (1 : ℝ) ≤ (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ j ≤ 2 * windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-1 : ℤ)) ∧
      (J : ℝ) ^ 2 ≤ 4 * (Real.log X) ^ 2 := by
  let L := Real.log X
  let P := L ^ B
  let U := 2 * windowY X ε ^ (1 / 4 : ℝ) * P ^ (-1 : ℤ)
  change ∃ J : ℕ, U ≤ (2 : ℝ) ^ J ∧
    (∀ j : ℕ, j < J → (1 : ℝ) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ U) ∧
      (J : ℝ) ^ 2 ≤ 4 * L ^ 2
  have hX1 : 1 ≤ X := by
    by_contra! h
    linarith [Real.log_neg hX h]
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith) hB.le
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hUcap : U ≤ 2 * X ^ (1 / 4 : ℝ) := by
    have hY : windowY X ε ≤ X := by
      unfold windowY
      calc
        _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = _ := Real.rpow_one _
    have hinv : P ^ (-1 : ℤ) ≤ 1 := by
      rw [zpow_neg, zpow_one, ← one_div]
      exact (div_le_one hP0).mpr hP
    calc
      U ≤ 2 * windowY X ε ^ (1 / 4 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (Real.rpow_nonneg hX.le _) _))
      _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Real.rpow_nonneg hX.le _) hY (by norm_num)) (by norm_num)
  rcases le_or_gt U 1 with hU | hU
  · refine ⟨0, by simpa using hU, fun j hj => (Nat.not_lt_zero j hj).elim, ?_⟩
    simpa using (show 0 ≤ 4 * L ^ 2 by positivity)
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hUlog : 0 ≤ Real.logb 2 U := Real.logb_nonneg (by norm_num) hU.le
  have hUeq : (2 : ℝ) ^ Real.logb 2 U = U := Real.rpow_logb (by norm_num) (by norm_num) hU0
  let J := ⌈Real.logb 2 U⌉₊
  have hJL : (J : ℝ) ≤ 2 * L := by
    have hl := Real.log_le_log hU0 hUcap
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX _).ne', Real.log_rpow hX] at hl
    have hb : Real.logb 2 U ≤ 1 + L / 2 := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      change Real.log U ≤ (1 + Real.log X / 2) * Real.log 2
      nlinarith [mul_nonneg (show 0 ≤ Real.log X by linarith)
        (show 0 ≤ Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])]
    have hj := Nat.ceil_lt_add_one hUlog
    linarith
  refine ⟨J, ?_, ?_, ?_⟩
  · rw [← hUeq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  · intro j hj
    refine ⟨one_le_pow₀ (by norm_num), ?_⟩
    rw [← Real.rpow_natCast, ← hUeq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.lt_ceil.mp hj).le
  · calc
      _ ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJL 2
      _ = _ := by ring

/-- Assembly: the exact statement of `leaf_lemma31_window`, combining the
single block estimate, the dyadic partition identity, and the block count by
the Cauchy inequality over the dyadic blocks. -/
theorem leaf_lemma31_window_split (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ b : ℕ → ℂ, (∀ r : ℕ, ‖b r‖ ≤ (r.divisors.card : ℝ)) →
        (∀ r : ℕ, b r ≠ 0 → 1 ≤ r ∧
          (r : ℝ) < 2 * windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-1 : ℤ)) →
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ r ∈ m.divisors, b r) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨Bblock, hBblock, hblock⟩ := leaf_lemma31_block_bound A hA
  refine ⟨max Bblock 1, lt_max_of_lt_left hBblock, fun B hB ε hε => ?_⟩
  have hBblock_le : Bblock ≤ B := (le_max_left _ _).trans hB
  have hB1 : (1 : ℝ) ≤ B := (le_max_right _ _).trans hB
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  by_cases hεhi : ε ≤ 11 / 36
  · obtain ⟨C, X0, hC, hX0, hbound⟩ := hblock B hBblock_le ε hε hεhi
    refine ⟨4 * C, max X0 (Real.exp 4), by positivity, ?_, ?_⟩
    · have hexp : (2 : ℝ) ≤ Real.exp 4 := by
        have := Real.add_one_le_exp (4 : ℝ)
        linarith
      exact hX0.trans (le_max_left _ _)
    intro X H hX hlo hhi α q a hcop hqP hqQ hclose b hb hbs
    have hX0le : X0 ≤ X := (le_max_left _ _).trans hX
    have hXexp : Real.exp 4 ≤ X := (le_max_right _ _).trans hX
    have hXpos : 0 < X := (Real.exp_pos 4).trans_le hXexp
    have hL4 : 4 ≤ Real.log X := (Real.le_log_iff_exp_le hXpos).2 hXexp
    have hL0 : 0 < Real.log X := by linarith
    have hP0 : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL0 B
    let U : ℝ := 2 * windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-1 : ℤ)
    obtain ⟨J, hUle, hJblocks, hJsq⟩ :=
      leaf_lemma31_dyadic_count X ε B hXpos hL4 hε hεhi hBpos
    have hblockj : ∀ j ∈ Finset.range J,
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ r ∈ m.divisors.filter
                (fun r : ℕ => (2 : ℝ) ^ j ≤ (r : ℝ) ∧ (r : ℝ) < 2 * (2 : ℝ) ^ j), b r) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ (A + 2) := by
      intro j hj
      obtain ⟨hR1, hRU⟩ := hJblocks j (Finset.mem_range.mp hj)
      have hRcap : (2 : ℝ) ^ j * Real.log X ^ B ≤ 2 * windowY X ε ^ (1 / 4 : ℝ) := by
        calc
          (2 : ℝ) ^ j * Real.log X ^ B
              ≤ (2 * windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-1 : ℤ)) *
                  Real.log X ^ B := mul_le_mul_of_nonneg_right hRU hP0.le
          _ = 2 * windowY X ε ^ (1 / 4 : ℝ) := by
              rw [zpow_neg_one]
              field_simp
      exact hbound X H hX0le hlo hhi α q a hcop hqP hqQ hclose
        ((2 : ℝ) ^ j) hR1 hRcap b hb
    let f : ℕ → ℂ := fun m => fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
    let w : ℕ → ℕ → ℂ := fun j m =>
      ∑ r ∈ m.divisors.filter
        (fun r : ℕ => (2 : ℝ) ^ j ≤ (r : ℝ) ∧ (r : ℝ) < 2 * (2 : ℝ) ^ j), b r
    have hmean := dyadic_mean_square_le (squareWindow (windowY X ε)) J w f H
      (windowY X ε / 4) (windowY X ε)
      (C * H ^ 2 / Real.log X ^ (A + 2))
      (by
        have hY0 : 0 < windowY X ε := by
          dsimp [windowY]
          exact Real.rpow_pos_of_pos hXpos _
        linarith)
      (fun j hj => by
        simpa only [w, f] using hblockj j hj)
    have hpart (m : ℕ) : (∑ r ∈ m.divisors, b r) = ∑ j ∈ Finset.range J, w j m := by
      dsimp [w]
      exact leaf_lemma31_dyadic_partition hUle b (by simpa only [U] using hbs) m
    have hEq : (∫ t in windowY X ε / 4..windowY X ε,
        ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ r ∈ m.divisors, b r) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
        (∫ t in windowY X ε / 4..windowY X ε,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ j ∈ Finset.range J, w j m) * f m‖ ^ 2) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      refine congrArg (fun s : ℂ => ‖s‖ ^ 2) (Finset.sum_congr rfl fun m _ => ?_)
      rw [hpart m]
    refine (le_of_eq hEq).trans (hmean.trans ?_)
    have hE : 0 ≤ C * H ^ 2 / Real.log X ^ (A + 2) := by
      have : 0 < Real.log X ^ (A + 2) := Real.rpow_pos_of_pos hL0 _
      positivity
    calc (J : ℝ) ^ 2 * (C * H ^ 2 / Real.log X ^ (A + 2))
        ≤ (4 * (Real.log X) ^ 2) * (C * H ^ 2 / Real.log X ^ (A + 2)) :=
          mul_le_mul_of_nonneg_right hJsq hE
      _ = (4 * C) * H ^ 2 / Real.log X ^ A := by
          have hAadd : Real.log X ^ (A + 2) = Real.log X ^ A * (Real.log X) ^ 2 := by
            rw [show A + 2 = A + (2 : ℝ) by norm_num]
            rw [Real.rpow_add hL0 A 2, Real.rpow_two]
          rw [hAadd]
          have hLA : Real.log X ^ A ≠ 0 := (Real.rpow_pos_of_pos hL0 A).ne'
          have hL2 : (Real.log X) ^ 2 ≠ 0 := pow_ne_zero 2 hL0.ne'
          field_simp
  · refine ⟨1, 2, by norm_num, le_rfl, ?_⟩
    intro X H hX hlo hhi
    exfalso
    have hX1 : 1 < X := by linarith
    have he := (Real.rpow_le_rpow_left_iff hX1).mp (hlo.trans hhi)
    exact hεhi (by linarith)

end LeanLab.KumchevLiu2007.Eq33RouteD.SplitB
