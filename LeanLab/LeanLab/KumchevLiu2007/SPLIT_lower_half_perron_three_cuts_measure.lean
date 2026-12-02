/-
Kumchev and Liu 2007, arXiv 0801.0130.
The finite cell identity follows PerronSquareWindow628.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_perron_three_cuts_finite

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators Classical

/-- P0088 page 12 Case 3. The integral on a finite measurable partition
is the sum of the cell values weighted by their measures. -/
private theorem integral_perron_cells {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {cell : Ω → ℕ} (hc : Measurable cell)
    (J : Finset ℕ) (hJ : ∀ t, cell t ∈ J) (f : ℕ → ℝ) :
    (∫ t, f (cell t) ∂μ) = ∑ i ∈ J, μ.real (cell ⁻¹' {i}) * f i := by
  have hI (i : ℕ) : MeasurableSet (cell ⁻¹' {i}) := hc (measurableSet_singleton i)
  have h : (fun t => f (cell t)) =
      fun t => ∑ i ∈ J, (cell ⁻¹' {i}).indicator (fun _ : Ω => f i) t := by
    funext t
    rw [Finset.sum_eq_single_of_mem (cell t) (hJ t)]
    · simp
    · intro i _ hi
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hi) _
  rw [h, integral_finsetSum _ (fun i _ => (integrable_const (f i)).indicator (hI i))]
  exact Finset.sum_congr rfl (fun i _ => by rw [integral_indicator_const _ (hI i), smul_eq_mul])

/-- P0088 page 12 Case 3. The uniform estimate for three cuts transfers
to an integral when the array is constant on finitely many measurable
cells. The coefficient choices stay fixed over the original interval. -/
theorem perron_three_cuts_measure {Ω : Type*} [MeasurableSpace Ω] :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 2 ≤ U → ∀ (μ : Measure Ω) [IsFiniteMeasure μ],
      μ.real Set.univ ≤ U → ∀ (cell : Ω → ℕ) (J : Finset ℕ),
      Measurable cell → (∀ t, cell t ∈ J) →
      ∀ (S R : Finset ℕ) (lo hi : Fin 3 → ℝ) (u v : Fin 3 → ℕ → ℝ)
        (F : ℕ → ℕ → ℕ → ℂ) (E : ℝ),
      (∀ j ∈ J, (∑ m ∈ S, ∑ n ∈ R, ‖F j m n‖) ≤ U ^ (3 : ℕ)) →
      (∀ k, lo k < hi k ∧ (hi k - lo k) / 2 ≤ U) →
      (∀ k, ∀ m ∈ S, ∀ n ∈ R,
        1 / U ≤ |u k m + v k n - lo k| ∧ 1 / U ≤ |u k m + v k n - hi k|) →
      (∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
        (∫ t, ‖∑ m ∈ S, ∑ n ∈ R, a m * b n * F (cell t) m n‖ ^ 2 ∂μ) ≤ E) →
      (∫ t, ‖∑ m ∈ S, ∑ n ∈ R,
        if ∀ k : Fin 3, lo k < u k m + v k n ∧ u k m + v k n < hi k
        then F (cell t) m n else 0‖ ^ 2 ∂μ) ≤ C * Real.log U ^ (6 : ℕ) * E + C := by
  obtain ⟨C, hC, hCut⟩ := perron_three_cuts_finite
  refine ⟨C, hC, ?_⟩
  intro U hU μ hFinite hμ cell J hc hJ S R lo hi u v F E hF hEnds hGap hB
  let w (i : ℕ) := μ.real (cell ⁻¹' {i})
  have hw : (∑ i ∈ J, w i) = μ.real Set.univ := by
    have he := integral_perron_cells μ hc J hJ (fun _ => 1)
    simpa only [w, mul_one, integral_const, smul_eq_mul] using he.symm
  have hBound (a b : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
      (∑ i ∈ J, w i * ‖∑ m ∈ S, ∑ n ∈ R, a m * b n * F i m n‖ ^ 2) ≤ E := by
    rw [← integral_perron_cells μ hc J hJ
      (fun i => ‖∑ m ∈ S, ∑ n ∈ R, a m * b n * F i m n‖ ^ 2)]
    exact hB a b ha hb
  rw [integral_perron_cells μ hc J hJ (fun i => ‖∑ m ∈ S, ∑ n ∈ R,
    if ∀ k : Fin 3, lo k < u k m + v k n ∧ u k m + v k n < hi k
    then F i m n else 0‖ ^ 2)]
  exact hCut U hU S R J lo hi u v w F E (fun _ _ => ENNReal.toReal_nonneg)
    (hw.trans_le hμ) hF hEnds hGap hBound

#print axioms integral_perron_cells

end LeanLab.KumchevLiu2007.BlockSplit628
