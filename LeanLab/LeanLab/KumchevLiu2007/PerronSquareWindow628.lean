/-
The real square window in Case 3 on page 12 of P0088.
The arithmetic windows give a finite measurable partition.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PerronUniform628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Finset MeasureTheory
open LeanLab.KumchevLiu2007.Lemma33Perron1122

/-- Page 12 Case 3. Sum the contribution of a finite measurable partition
using the measure of each cell. -/
private theorem integral_finite_cells {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {cell : Ω → ℕ} (hc : Measurable cell)
    (S : Finset ℕ) (hS : ∀ t, cell t ∈ S) (v : ℕ → ℝ) :
    (∫ t, v (cell t) ∂μ) = ∑ i ∈ S, μ.real (cell ⁻¹' {i}) * v i := by
  classical
  have hI (i : ℕ) : MeasurableSet (cell ⁻¹' {i}) := hc (measurableSet_singleton i)
  have he : (fun t => v (cell t)) =
      fun t => ∑ i ∈ S, (cell ⁻¹' {i}).indicator (fun _ : Ω => v i) t := by
    funext t
    rw [Finset.sum_eq_single_of_mem (cell t) (hS t)]
    · simp
    · intro i _ hi
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hi) _
  rw [he, integral_finsetSum _ (fun i _ => (integrable_const (v i)).indicator (hI i))]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [integral_indicator_const _ (hI i), smul_eq_mul])

/-- Page 12 Case 3. Apply the finite weighted Perron bound with the
measures of the cells as weights. -/
theorem perron_measure_cells {Ω : Type*} [MeasurableSpace Ω] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure Ω) [IsFiniteMeasure μ]
    (cell : Ω → ℕ) (S : Finset ℕ),
    Measurable cell → (∀ t, cell t ∈ S) →
    ∀ (X : ℝ) (M K : ℕ) (a b : ℕ → ℂ) (F : ℕ → ℕ → ℂ),
    0 < X → (∀ i n, ‖F i n‖ ≤ X) → 2 ≤ M → 2 ≤ K →
    (∀ m, ‖a m‖ ≤ 1) → (∀ k, ‖b k‖ ≤ 1) →
    ∃ a' b' : ℕ → ℂ, (∀ m, ‖a' m‖ ≤ ‖a m‖) ∧ (∀ k, ‖b' k‖ ≤ ‖b k‖) ∧
      (∫ t, ‖bilinB a b (F (cell t)) M K‖ ^ 2 ∂μ) ≤
        (C * Real.log (2 * M * K * X)) ^ 2 *
          (∫ t, ‖bilinFull a' b' (F (cell t)) M K‖ ^ 2 ∂μ) +
        μ.real Set.univ * ((X * M * K)⁻¹) ^ 2 := by
  obtain ⟨C, hC, hperron⟩ := lemma33_mean_square_clean
  refine ⟨C, hC, ?_⟩
  intro μ hμ cell S hc hS X M K a b F hX hF hM hK ha hb
  let w (i : ℕ) := μ.real (cell ⁻¹' {i})
  obtain ⟨a', b', ha', hb', h⟩ := hperron X M K a b S w F hX hF hM hK ha hb
    (fun _ => ENNReal.toReal_nonneg)
  refine ⟨a', b', ha', hb', ?_⟩
  have hw : (∑ i ∈ S, w i) = μ.real Set.univ := by
    have he := integral_finite_cells μ hc S hS (fun _ => 1)
    simpa [w, integral_const, smul_eq_mul] using he.symm
  rw [integral_finite_cells μ hc S hS (fun i => ‖bilinB a b (F i) M K‖ ^ 2),
    integral_finite_cells μ hc S hS (fun i => ‖bilinFull a' b' (F i) M K‖ ^ 2), ← hw]
  exact h

/-- Page 12 Case 3. The order condition can be removed with the same
coefficients for the whole real square window. -/
theorem lemma33_order_square_window :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y X : ℝ) (M K : ℕ) (a b G : ℕ → ℂ),
    0 ≤ x → 0 ≤ y → 0 < X → (∀ n, ‖G n‖ ≤ X) → 2 ≤ M → 2 ≤ K →
    (∀ m, ‖a m‖ ≤ 1) → (∀ k, ‖b k‖ ≤ 1) →
    let F := fun (t : ℝ) (n : ℕ) => if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
      then G n else 0
    ∃ a' b' : ℕ → ℂ, (∀ m, ‖a' m‖ ≤ ‖a m‖) ∧ (∀ k, ‖b' k‖ ≤ ‖b k‖) ∧
      (∫ t in Set.Icc x (2 * x), ‖bilinB a b (F t) M K‖ ^ 2) ≤
        (C * Real.log (2 * M * K * X)) ^ 2 *
          (∫ t in Set.Icc x (2 * x), ‖bilinFull a' b' (F t) M K‖ ^ 2) +
          x * ((X * M * K)⁻¹) ^ 2 := by
  classical
  obtain ⟨C, hC, hP⟩ := perron_measure_cells (Ω := ℝ)
  refine ⟨C, hC, ?_⟩
  intro x y X M K a b G hx hy hX hG hM hK ha hb
  dsimp only
  let I := Set.Icc x (2 * x)
  let μ := (volume : Measure ℝ).restrict I
  have hVol : (volume : Measure ℝ) I = ENNReal.ofReal x := by
    dsimp [I]
    rw [Real.volume_Icc, show 2 * x - x = x by ring]
  let hFinite : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (hVol.symm ▸ ENNReal.ofReal_ne_top)
  let P := fun t : ℝ => (⌊t⌋₊, ⌊t + y⌋₊)
  let cell := fun t : ℝ => if t ∈ I then Nat.pair (P t).1 (P t).2 else 0
  let S := insert 0 (((Finset.Iic ⌊2 * x⌋₊) ×ˢ (Finset.Iic ⌊2 * x + y⌋₊)).image
    (fun p : ℕ × ℕ => Nat.pair p.1 p.2))
  have hPmeas : Measurable P :=
    Nat.measurable_floor.prodMk (Nat.measurable_floor.comp (measurable_id.add_const y))
  have hc : Measurable cell :=
    Measurable.ite measurableSet_Icc ((measurable_of_countable
      (fun p : ℕ × ℕ => Nat.pair p.1 p.2)).comp hPmeas) measurable_const
  have hS (t : ℝ) : cell t ∈ S := by
    by_cases ht : t ∈ I
    · simp only [cell, ht, ite_true, S, Finset.mem_insert, Finset.mem_image]
      right
      refine ⟨P t, Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr
        (Nat.floor_le_floor ht.2), Finset.mem_Iic.mpr (Nat.floor_le_floor (by linarith [ht.2]))⟩, rfl⟩
    · simp [cell, ht, S]
  let Fs := fun (i n : ℕ) => if (Nat.unpair i).1 < n ^ 2 ∧ n ^ 2 ≤ (Nat.unpair i).2
    then G n else 0
  have hFs (i n : ℕ) : ‖Fs i n‖ ≤ X := by
    dsimp [Fs]
    split
    · exact hG n
    · simpa using hX.le
  obtain ⟨a', b', ha', hb', h⟩ := @hP μ hFinite cell S hc hS X M K a b Fs hX hFs hM hK ha hb
  have hEq (t : ℝ) (ht : t ∈ I) :
      Fs (cell t) = (fun (n : ℕ) => if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
        then G n else 0) := by
    funext n
    simp only [Fs, cell, ht, ite_true, Nat.unpair_pair, P]
    have ht0 : 0 ≤ t := hx.trans ht.1
    have hty : 0 ≤ t + y := add_nonneg ht0 hy
    have hLeft : ⌊t⌋₊ < n ^ 2 ↔ t < (n : ℝ) ^ 2 := by
      have he : ((n ^ (2 : ℕ) : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℕ) := Nat.cast_pow n 2
      exact (Nat.floor_lt (n := n ^ 2) ht0).trans (by rw [he])
    have hRight : n ^ 2 ≤ ⌊t + y⌋₊ ↔ (n : ℝ) ^ 2 ≤ t + y := by
      constructor
      · intro hle
        have hr : ((n ^ 2 : ℕ) : ℝ) ≤ ⌊t + y⌋₊ := Nat.cast_le.mpr hle
        simpa only [Nat.cast_pow] using hr.trans (Nat.floor_le hty)
      · intro hle
        exact Nat.le_floor (by simpa only [Nat.cast_pow] using hle)
    simp only [hLeft, hRight]
  have hl : (∫ t, ‖bilinB a b (Fs (cell t)) M K‖ ^ 2 ∂μ) =
      (∫ t in I, ‖bilinB a b (fun (n : ℕ) => if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
        then G n else 0) M K‖ ^ 2) :=
    setIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [hEq t ht])
  have hr : (∫ t, ‖bilinFull a' b' (Fs (cell t)) M K‖ ^ 2 ∂μ) =
      (∫ t in I, ‖bilinFull a' b' (fun (n : ℕ) => if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
        then G n else 0) M K‖ ^ 2) :=
    setIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [hEq t ht])
  have hμ : μ.real Set.univ = x := by
    change (((volume : Measure ℝ).restrict I) Set.univ).toReal = x
    rw [Measure.restrict_apply_univ, hVol, ENNReal.toReal_ofReal hx]
  rw [hl, hr, hμ] at h
  exact ⟨a', b', ha', hb', h⟩

#print axioms integral_finite_cells

end LeanLab.KumchevLiu2007.BlockSplit628

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.perron_measure_cells
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.lemma33_order_square_window
