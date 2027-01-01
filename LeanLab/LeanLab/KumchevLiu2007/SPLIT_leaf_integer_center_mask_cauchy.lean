/-
Split of `leaf_integer_center_mask_cauchy` in the sibling file
`SPLIT_integer_center_band`. The modulus one mask at integer centers has
measure at most twice P over H in one period, the product integrand is
essentially bounded, and Cauchy-Schwarz bounds the squared integral by the
mask measure times the squared norm integral. The sealed statement stays
unchanged. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_integer_center_band

namespace LeanLab.KumchevLiu2007.Task968

open Filter MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology

open private fourier_shift_memLp_top primeSum_memLp_top
  from LeanLab.KumchevLiu2007.BlockMajorModels628

/-- LEAF: measure of the modulus one mask at integer centers. In one period
the set majorArcs (H / P) 1 consists of arcs centered at integers with
radius P / H, so its measure is at most twice P / H. One estimate. -/
theorem leaf_integer_center_mask_measure_le {H P : ℝ} (hH : 0 < H) (hP : 0 < P) :
    volume.real (Set.Ioc (0 : ℝ) 1 ∩ majorArcs (H / P) 1) ≤ 2 * (P / H) := by
  sorry

/-- LEAF: boundedness of the product integrand. The prime sum, the rough sum
and the square model are finite trigonometric polynomials, hence essentially
bounded, so the norm of their product is in L infinity. One estimate. -/
theorem leaf_integer_center_integrand_memLp (X Y H P : ℝ) :
    MemLp (fun α : ℝ =>
      ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖) ⊤ volume := by
  sorry

/-- LEAF: Cauchy-Schwarz for a nonnegative essentially bounded function on a
finite measure set. The squared integral is at most the measure of the set
times the integral of the square. One inequality. -/
theorem leaf_integer_center_cauchy_schwarz {s : Set ℝ} (hs : MeasurableSet s)
    (hsf : volume s < ⊤) {g : ℝ → ℝ} (hg0 : ∀ α, 0 ≤ g α)
    (hg : MemLp g ⊤ volume) :
    (∫ α in s, g α) ^ 2 ≤ volume.real s * ∫ α in s, g α ^ 2 := by
  sorry

/-- Assembly from the three leaves. Restrict the mask measure bound to the
added band, insert it into Cauchy-Schwarz for the nonnegative integrand, and
keep the nonnegative squared integral on the right. -/
theorem leaf_integer_center_mask_cauchy_split {X Y H K P : ℝ} (hH : 0 < H) (hP : 0 < P) :
    (∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1,
        ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖) ^ 2 ≤
      2 * (P / H) *
        ∫ α in (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1,
          ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖ ^ 2 := by
  let s : Set ℝ :=
    (Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs K P)) ∩ majorArcs (H / P) 1
  let g : ℝ → ℝ := fun α =>
    ‖primeSum X Y α * (roughSum Y P α - S2star Y H P α)‖
  have hs : MeasurableSet s :=
    (measurableSet_Ioc.inter
      ((measurableSet_majorArcs _ _).diff (measurableSet_majorArcs _ _))).inter
      (measurableSet_majorArcs _ _)
  have hIoc_fin : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hsf : volume s < ⊤ :=
    lt_of_le_of_lt (measure_mono (fun α hα => hα.1.1)) hIoc_fin
  have hbig_fin : volume (Set.Ioc (0 : ℝ) 1 ∩ majorArcs (H / P) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) hIoc_fin
  have hsub : s ⊆ Set.Ioc (0 : ℝ) 1 ∩ majorArcs (H / P) 1 :=
    fun α hα => ⟨hα.1.1, hα.2⟩
  have hvol : volume.real s ≤ 2 * (P / H) :=
    (measureReal_mono hsub (ne_of_lt hbig_fin)).trans
      (leaf_integer_center_mask_measure_le hH hP)
  have hg0 : ∀ α, 0 ≤ g α := fun α => norm_nonneg _
  have hmem : MemLp g ⊤ volume := leaf_integer_center_integrand_memLp X Y H P
  have hcs := leaf_integer_center_cauchy_schwarz hs hsf hg0 hmem
  have hint0 : 0 ≤ ∫ α in s, g α ^ 2 :=
    setIntegral_nonneg hs (fun α _ => sq_nonneg (g α))
  have hweight : volume.real s * ∫ α in s, g α ^ 2 ≤
      (2 * (P / H)) * ∫ α in s, g α ^ 2 :=
    mul_le_mul_of_nonneg_right hvol hint0
  calc
    (∫ α in s, g α) ^ 2 ≤ volume.real s * ∫ α in s, g α ^ 2 := hcs
    _ ≤ (2 * (P / H)) * ∫ α in s, g α ^ 2 := hweight
    _ = 2 * (P / H) *
        ∫ α in s, g α ^ 2 := by ring

end LeanLab.KumchevLiu2007.Task968
