/-
The modulus one part of the added major arcs, below the reference block
length. This file splits it into two inputs.
First input: a Cauchy bound on the modulus one mask, whose measure in one
period is at most twice P over H, against the squared integrand norm.
Second input: the square energy of the prime block Fourier coefficients on
the modulus one mask. That estimate is an open extension below the
reference length, kept OPEN.
The block count, the norm split of the integrand, and the constant
bookkeeping are proved here. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Recut968_SPLIT_P11_lowH_major

namespace LeanLab.KumchevLiu2007.Task968

open Filter MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology

open private fourier_shift_memLp_top primeSum_memLp_top
  from LeanLab.KumchevLiu2007.BlockMajorModels628

/-- LEAF: Cauchy on the modulus one mask. The arcs whose centers are
integers form a set of measure at most twice P over H in one period, so the
squared norm of the block integral is at most twice P over H times the
integral of the squared integrand norm. One inequality. -/
theorem leaf_integer_center_mask_cauchy {X Y H K P : ℝ} (hH : 0 < H) (hP : 0 < P) :
    (∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1,
        ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖) ^ 2 ≤
      2 * (P / H) *
        ∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1,
          ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖ ^ 2 := by
  sorry

/-- LEAF: Square energy on the modulus one mask, below the reference block
length. The prime block Fourier coefficients against the square residual
contribute at most a constant times H times Y over L to the 3A, with one
further saving of a factor P over the full band energy. One estimate. -/
theorem leaf_integer_center_square_energy (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := Y ^ (2 / 3 + 1 / 24 : ℝ) * P ^ (-4 : ℤ)
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) → H < K →
            ∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1,
              ‖primeSum X Y α‖ ^ 2 * ‖roughSum Y P α - S2star Y H P α‖ ^ 2 ≤
                C * H * Y / (Real.log X ^ (3 * A) * P) := by
  sorry

/-- The paper interval is exactly the natural Ioc interval when X is
nonnegative. Private helper, full proof. -/
private theorem intervalNumbers_eq_Ioc_local {X H : ℝ} (hX : 0 ≤ X) :
    intervalNumbers X H = Finset.Ioc ⌊X⌋₊ ⌊X + H⌋₊ := by
  ext n
  simp only [intervalNumbers, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  rw [Nat.lt_succ_iff, ← Nat.floor_lt hX]
  tauto

/-- Exact twin of the modulus one added band statement, assembled from the
two inputs above. Everything except the two leaf estimates is proved here:
the norm of each block integral is at most the L1 norm of the integrand, the
block count is at most twice H, and the constants combine. CONDITIONAL ON
leaf_integer_center_mask_cauchy and leaf_integer_center_square_energy. -/
theorem integer_center_band_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := Y ^ (2 / 3 + 1 / 24 : ℝ) * P ^ (-4 : ℤ)
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) → H < K →
            (∑ n ∈ intervalNumbers X H,
              ‖bandCoefficient X Y H K P (majorArcs (H / P) 1) n‖ ^ 2) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  obtain ⟨B0, hB0, hE⟩ := leaf_integer_center_square_energy A hA
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hεlo hεhi
  obtain ⟨C0, hC0, hE⟩ := hE B hB ε hεlo hεhi
  refine ⟨4 * C0, by positivity, ?_⟩
  filter_upwards [hE, Filter.eventually_ge_atTop (64 : ℝ)] with X hE hX64
  intro Y P K H hHlo hHX hHY hdisc hHK
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < X)]
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hH1 : 1 ≤ H := by
    have h1 : (1 : ℝ) ≤ X ^ (1 - ε) := Real.one_le_rpow hX1 (by linarith)
    linarith [hHlo]
  have hHpos : 0 < H := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hLpos _
  have hEmeas : MeasurableSet
      ((Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1) :=
    (measurableSet_Ioc.inter
      ((measurableSet_majorArcs _ _).diff (measurableSet_majorArcs _ _))).inter
      (measurableSet_majorArcs _ _)
  have hnorm : ∀ n : ℕ, ‖bandCoefficient X Y H K P (majorArcs (H / P) 1) n‖ ≤
      ∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1,
        ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖ := by
    intro n
    unfold bandCoefficient
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun hEmeas (fun α _ => ?_)
    simp only [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
  have hterm : ∀ n : ℕ, ‖bandCoefficient X Y H K P (majorArcs (H / P) 1) n‖ ^ 2 ≤
      (∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1,
        ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖) ^ 2 :=
    fun n => pow_le_pow_left₀ (norm_nonneg _) (hnorm n) 2
  have hCS := leaf_integer_center_mask_cauchy (X := X) (Y := Y) (H := H) (K := K) (P := P)
    hHpos hP
  have hI0 : 0 ≤ ∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩
        majorArcs (H / P) 1,
        ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖ ^ 2 :=
    setIntegral_nonneg hEmeas (fun α _ => sq_nonneg _)
  have hEu := hE H hHlo hHX hHY hdisc hHK
  have hcongr : ∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩
        majorArcs (H / P) 1,
        ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖ ^ 2
      = ∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩
        majorArcs (H / P) 1,
        ‖primeSum X Y α‖ ^ 2 * ‖roughSum Y P α - S2star Y H P α‖ ^ 2 := by
    refine setIntegral_congr_fun hEmeas (fun α _ => ?_)
    rw [norm_mul, mul_pow]
  calc (∑ n ∈ intervalNumbers X H,
        ‖bandCoefficient X Y H K P (majorArcs (H / P) 1) n‖ ^ 2)
      ≤ ∑ n ∈ intervalNumbers X H,
          2 * (P / H) *
            ∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1,
              ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro n _
        exact (hterm n).trans hCS
    _ = ((intervalNumbers X H).card : ℝ) *
          (2 * (P / H) *
            ∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1,
              ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖ ^ 2) := by
        simp
    _ ≤ (2 * H) *
          (2 * (P / H) *
            ∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1,
              ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖ ^ 2) := by
        have hcard : ((intervalNumbers X H).card : ℝ) ≤ 2 * H := by
          rw [intervalNumbers_eq_Ioc_local hX0]
          exact Task506aTask271a.interval_card_le hX0 hH1
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) hI0)
    _ = 4 * P *
          ∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1,
            ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖ ^ 2 := by
        have hHH : H ≠ 0 := ne_of_gt hHpos
        field_simp [hHH]
        ring
    _ = 4 * P *
          ∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1,
            ‖primeSum X Y α‖ ^ 2 * ‖roughSum Y P α - S2star Y H P α‖ ^ 2 := by
        rw [hcongr]
    _ ≤ 4 * P * (C0 * H * Y / (Real.log X ^ (3 * A) * P)) :=
        mul_le_mul_of_nonneg_left hEu (by positivity)
    _ = 4 * C0 * H * Y / Real.log X ^ (3 * A) := by
        rw [← mul_div_assoc, show (4:ℝ) * P * (C0 * H * Y) = 4 * C0 * H * Y * P from by ring,
          mul_div_mul_right _ _ hP.ne']

end LeanLab.KumchevLiu2007.Task968
