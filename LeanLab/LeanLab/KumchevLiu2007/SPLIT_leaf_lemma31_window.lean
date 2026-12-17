/-
Split of `Eq33RouteD.SplitB.leaf_lemma31_window` into a single dyadic block
estimate, the dyadic partition identity for the coefficient, and the dyadic
block count. The assembly recombines the blocks by Cauchy.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneWeightedWindow857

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
  obtain ⟨B₀, C, hB₀, hC, hEnergy⟩ :=
    BlockSplit628.type_one_weighted_square_blocks (A + 2) (by positivity)
  refine ⟨B₀, hB₀, fun B hB ε hε hε' => ?_⟩
  obtain ⟨X₀, hX₀, h⟩ := hEnergy B hB ε hε (by linarith)
  refine ⟨C, max 3 X₀, hC, by linarith [le_max_left (3 : ℝ) X₀], ?_⟩
  intro X H hX hlo hhi α q a hcop hqlo hqhi hnear R hR hRcap c hc
  have hX3 := (le_max_left (3 : ℝ) X₀).trans hX
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL1 : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hXpos).mpr (Real.exp_one_lt_three.le.trans hX3)
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 (hB₀.le.trans hB)
  have hlo' : X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H :=
    (mul_le_of_le_one_right (Real.rpow_nonneg hXpos.le _)
      (zpow_le_one_of_nonpos₀ hP1 (by norm_num))).trans hlo
  have hhi' : H ≤ X := hhi.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (show 1 - ε ≤ 1 by linarith))
  exact h X H ((le_max_right _ _).trans hX) hlo' hhi' α q a hcop hqlo hqhi hnear R hR hRcap
    c (fun r _ => hc r)

/-- LEAF: the dyadic partition identity, rewriting the divisor sum of the
coefficient as the sum over dyadic blocks below 2^J. -/
theorem leaf_lemma31_dyadic_partition {U : ℝ} {J : ℕ} (hU : U ≤ (2 : ℝ) ^ J)
    (b : ℕ → ℂ) (hb : ∀ r : ℕ, b r ≠ 0 → 1 ≤ r ∧ (r : ℝ) < U) (m : ℕ) :
    ∑ r ∈ m.divisors, b r =
      ∑ j ∈ Finset.range J,
        ∑ r ∈ m.divisors.filter
          (fun r : ℕ => (2 : ℝ) ^ j ≤ (r : ℝ) ∧ (r : ℝ) < 2 * (2 : ℝ) ^ j), b r := by
  let T := m.divisors.filter (fun r => b r ≠ 0)
  have hT : ∀ r ∈ T, r ≠ 0 ∧ r < 2 ^ J := by
    intro r hr
    have ⟨hr₁, hr₂⟩ := hb r (Finset.mem_filter.mp hr).2
    exact ⟨by omega, by exact_mod_cast hr₂.trans_le hU⟩
  calc
    _ = ∑ r ∈ T, b r := by
      simp only [T, Finset.sum_filter]
      exact Finset.sum_congr rfl fun r _ => by by_cases h : b r = 0 <;> simp [h]
    _ = ∑ j ∈ Finset.range J,
        ∑ r ∈ T.filter (fun r : ℕ => (2 : ℝ) ^ j ≤ (r : ℝ) ∧ (r : ℝ) < 2 * 2 ^ j), b r :=
      dyadic_partition T J b hT
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [T, Finset.filter_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun r _ => by by_cases h : b r = 0 <;> simp [h]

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
  let U := 2 * windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-1 : ℤ)
  change ∃ J : ℕ, U ≤ (2 : ℝ) ^ J ∧
    (∀ j : ℕ, j < J → (1 : ℝ) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ U) ∧
    (J : ℝ) ^ 2 ≤ 4 * Real.log X ^ 2
  by_cases hU : U ≤ 1
  · refine ⟨0, by simpa using hU, fun j hj => (Nat.not_lt_zero j hj).elim, ?_⟩
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (Real.log X))
  have hU1 : 1 < U := lt_of_not_ge hU
  have hX1 : 1 < X := (Real.log_pos_iff hX.le).mp (by linarith)
  have hYX : windowY X ε ≤ X := by
    simpa only [windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1.le (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hY : 0 ≤ windowY X ε := Real.rpow_nonneg hX.le _
  have hP : 1 ≤ Real.log X ^ B := Real.one_le_rpow (by linarith) hB.le
  have hPinv : (Real.log X ^ B) ^ (-1 : ℤ) ≤ 1 :=
    zpow_le_one_of_nonpos₀ hP (by norm_num)
  have hUpper : U ≤ 2 * X ^ (1 / 4 : ℝ) := by
    calc
      U ≤ 2 * windowY X ε ^ (1 / 4 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hPinv (by positivity)
      _ ≤ 2 * X ^ (1 / 4 : ℝ) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hY hYX (by norm_num)) (by norm_num)
  let J := ⌈Real.logb 2 U⌉₊
  have hEq : (2 : ℝ) ^ Real.logb 2 U = U :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  refine ⟨J, ?_, ?_, ?_⟩
  · rw [← hEq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  · intro j hj
    refine ⟨one_le_pow₀ (by norm_num), ?_⟩
    rw [← hEq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.lt_ceil.mp hj).le
  · have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLogU := Real.log_le_log (by linarith : 0 < U) hUpper
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hX _).ne', Real.log_rpow hX] at hLogU
    have hlogb : Real.logb 2 U ≤ 1 + Real.log X / 2 := by
      rw [Real.logb, div_le_iff₀ hLog2]
      have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by
        linarith [Real.log_two_gt_d9]) (show 0 ≤ Real.log X / 2 by linarith)
      nlinarith only [hLogU, h]
    have hJ := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hU1.le)
    have hJL : (J : ℝ) ≤ 2 * Real.log X := by dsimp only [J]; linarith
    simpa only [mul_pow, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
      pow_le_pow_left₀ (Nat.cast_nonneg J) hJL 2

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
