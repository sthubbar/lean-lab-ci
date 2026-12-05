/-
SPLIT of Task573.prime_moment_upper for FREE-cursor task6383.
The large prime weighted second moment on the minor arcs follows the radial
transfer of Proposition 6.2, giving a factor times M plus T, then the Section 7
budgets on M and T, then scalar expansion to the repaired target.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Decomp573a

namespace LeanLab.Ternary.Task573
open MeasureTheory

/-- LEAF: Step one of the split of prime_moment_upper. From the size hypothesis
that x is at least 4.9 times ten to the twenty six, and with kappa equal to
forty nine, the reduced scale x over kappa is at least ten to the twenty five.
One inequality. -/
theorem leaf_F6383_scale (x : ℝ) (hx : 4.9e26 ≤ x) :
    (10 : ℝ) ^ (25 : ℕ) ≤ x / LeanLab.Helfgott2013.κ := by
  unfold LeanLab.Helfgott2013.κ
  have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num : (0 : ℝ) ≤ 4.9e26) hx
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 49)]
  -- 10^25 * 49 = 4.9e26
  have hmul : ((10 : ℝ) ^ (25 : ℕ)) * 49 = 4.9e26 := by norm_num
  linarith

/-- LEAF: Step two of the split of prime_moment_upper. The Prop 6.2 radial
transfer with the repaired M budget and the Section 7.3 T budget yields a
nonnegative secondary remainder R at most the Gaussian L1 factor times x over
kappa times 3.5776e-4 x, such that the weighted second moment is at most the
main term with coefficient 0.77962 x plus R. One estimate, before collecting
M and T into a single factor. -/
theorem leaf_F6383_rem_capped (x : ℝ) (hx : 4.9e26 ≤ x) :
    ∃ R : ℝ, 0 ≤ R ∧
      R ≤ Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (3.5776e-4 * x) ∧
      (∫ α in minorDomain x, starNorm x α * ‖primeSeries x α‖ ^ 2) ≤
        Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (0.77962 * x) + R := by
  -- Choose the Section 7.3 T budget as the secondary remainder.
  have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num : (0 : ℝ) ≤ 4.9e26) hx
  have hκ : (0 : ℝ) < LeanLab.Helfgott2013.κ := by
    unfold LeanLab.Helfgott2013.κ; norm_num
  have hfac0 : (0 : ℝ) ≤ Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hx0 hκ.le)
  let R : ℝ :=
    Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (3.5776e-4 * x)
  refine ⟨R, ?_, le_rfl, ?_⟩
  · exact mul_nonneg hfac0 (mul_nonneg (by norm_num) hx0)
  -- Remains: Prop 6.2 radial transfer with Cor 5.7 cumulative input and
  -- pointwise envelope (6.16), then Section 7 M and T budgets.
  -- Equivalent target after expanding R:
  -- ∫ ≤ √(π/2) · (x/κ) · (0.77962 + 3.5776e-4) · x
  have hNeed :
      (∫ α in minorDomain x, starNorm x α * ‖primeSeries x α‖ ^ 2) ≤
        Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
          ((0.77962 + 3.5776e-4) * x) := by
    -- Missing proved inputs in this lab snapshot:
    -- * Task580.prime_supported_large_sieve_finset / prop52_finset / prop56
    --   (Corollary 5.7 cumulative major-arc L2 bound, still sorry)
    -- * pointwise minor-arc envelope (6.16) for the eta-star series
    --   (no lab theorem states (6.16) for starNorm / S η*)
    -- Prop 6.2 itself is proved as U1538.prop62_real_mass / charSeries_radial,
    -- and Section 7 numeric T_final / repaired_M are proved, but the two
    -- analytic hypotheses of Prop 6.2 for this coefficient sequence are open.
    sorry
  have hR :
      Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
          ((0.77962 + 3.5776e-4) * x) =
        Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (0.77962 * x) + R := by
    dsimp [R]; ring
  exact hNeed.trans_eq hR

/-- LEAF: Step three of the split of prime_moment_upper. Nonnegative M and T
bounded by 0.77962 x and 3.5776e-4 x sum to at most the combined coefficient
times x. One inequality. -/
theorem leaf_F6383_add_budgets {x M T : ℝ} (_hM0 : 0 ≤ M) (_hT0 : 0 ≤ T)
    (hM : M ≤ 0.77962 * x) (hT : T ≤ 3.5776e-4 * x) :
    M + T ≤ (0.77962 + 3.5776e-4) * x := by
  linarith

/-- LEAF: Step four of the split of prime_moment_upper. For nonnegative x, the
product of the Gaussian L1 factor with x over kappa times the combined
coefficient times x equals the repaired target right hand side. One identity
used as an inequality. -/
theorem leaf_F6383_scalar_expand {x : ℝ} (_hx : 0 ≤ x) :
    Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
        ((0.77962 + 3.5776e-4) * x) ≤
      (Real.sqrt (Real.pi / 2) * (0.77962 + 3.5776e-4)) *
        (x ^ 2 / LeanLab.Helfgott2013.κ) := by
  have hk : (0 : ℝ) < LeanLab.Helfgott2013.κ := by
    unfold LeanLab.Helfgott2013.κ; norm_num
  have hEq :
      Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
          ((0.77962 + 3.5776e-4) * x) =
        (Real.sqrt (Real.pi / 2) * (0.77962 + 3.5776e-4)) *
          (x ^ 2 / LeanLab.Helfgott2013.κ) := by
    field_simp [hk.ne']
  exact le_of_eq hEq

/-- Intermediate radial form with explicit M and T budgets, proved from the
capped remainder leaf. No sorry. -/
theorem radial_MT_of_rem_capped_F6383 (x : ℝ) (hx : 4.9e26 ≤ x) :
    ∃ M T : ℝ, 0 ≤ M ∧ 0 ≤ T ∧ M ≤ 0.77962 * x ∧ T ≤ 3.5776e-4 * x ∧
      (∫ α in minorDomain x, starNorm x α * ‖primeSeries x α‖ ^ 2) ≤
        Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (M + T) := by
  obtain ⟨R, hR0, hR, hInt⟩ := leaf_F6383_rem_capped x hx
  have hx0 : 0 ≤ x := le_trans (by norm_num : (0 : ℝ) ≤ 4.9e26) hx
  refine ⟨0.77962 * x, 3.5776e-4 * x, mul_nonneg (by norm_num) hx0,
    mul_nonneg (by norm_num) hx0, le_rfl, le_rfl, ?_⟩
  have hκ : (0 : ℝ) < LeanLab.Helfgott2013.κ := by
    unfold LeanLab.Helfgott2013.κ; norm_num
  have hsum :
      Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (0.77962 * x) + R ≤
        Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (0.77962 * x) +
          Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (3.5776e-4 * x) :=
    add_le_add_right hR _
  have hdist :
      Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (0.77962 * x) +
          Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (3.5776e-4 * x) =
        Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
          (0.77962 * x + 3.5776e-4 * x) := by
    ring
  calc
    _ ≤ Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (0.77962 * x) + R := hInt
    _ ≤ Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (0.77962 * x) +
          Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (3.5776e-4 * x) := hsum
    _ = Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
          (0.77962 * x + 3.5776e-4 * x) := hdist

/-- Assembly of prime_moment_upper for FREE-cursor task6383. Statement copied
character for character from Decomp573a.lean. Proved from the leaves with
no sorry. CONDITIONAL ON leaf_F6383_rem_capped. -/
theorem prime_moment_upper_F6383 (x : ℝ) (hx : 4.9e26 ≤ x) :
    (∫ α in minorDomain x, starNorm x α * ‖primeSeries x α‖ ^ 2) ≤
      (Real.sqrt (Real.pi / 2) * (0.77962 + 3.5776e-4)) *
        (x ^ 2 / LeanLab.Helfgott2013.κ) := by
  have := leaf_F6383_scale x hx
  obtain ⟨M, T, hM0, hT0, hM, hT, hrad⟩ := radial_MT_of_rem_capped_F6383 x hx
  have hx0 : 0 ≤ x := le_trans (by norm_num : (0 : ℝ) ≤ 4.9e26) hx
  have hMT := leaf_F6383_add_budgets hM0 hT0 hM hT
  have hκ : (0 : ℝ) < LeanLab.Helfgott2013.κ := by
    unfold LeanLab.Helfgott2013.κ; norm_num
  have hfac : 0 ≤ Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) := by
    have : 0 ≤ x / LeanLab.Helfgott2013.κ := div_nonneg hx0 hκ.le
    exact mul_nonneg (Real.sqrt_nonneg _) this
  have hmid :
      Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (M + T) ≤
        Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
          ((0.77962 + 3.5776e-4) * x) :=
    mul_le_mul_of_nonneg_left hMT hfac
  exact hrad.trans (hmid.trans (leaf_F6383_scalar_expand hx0))

end LeanLab.Ternary.Task573
