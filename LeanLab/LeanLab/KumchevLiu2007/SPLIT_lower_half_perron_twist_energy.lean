/-
Kumchev and Liu 2007, arXiv 0801.0130.
The variance proof follows the earlier PerronUniform628 argument.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_perron_log_window

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators

/-- Page 10 Lemma 3.3, the Cauchy bound for the Perron mass. Use the
nonnegative integral of the square about the weighted mean. -/
private theorem twist_weighted_cauchy {a b : ℝ} (hab : a ≤ b) (d g : ℝ → ℝ)
    (hd : Continuous d) (hg : Continuous g) (hd0 : ∀ t, 0 ≤ d t)
    (hD : 0 < ∫ t in a..b, d t) :
    (∫ t in a..b, d t * g t) ^ 2 ≤ (∫ t in a..b, d t) * (∫ t in a..b, d t * g t ^ 2) := by
  let D := ∫ t in a..b, d t
  let A := ∫ t in a..b, d t * g t
  let B := ∫ t in a..b, d t * g t ^ 2
  let z := A / D
  have h := intervalIntegral.integral_nonneg (μ := volume) hab (fun t _ => mul_nonneg (hd0 t) (sq_nonneg (g t - z)))
  have he (t : ℝ) : d t * (g t - z) ^ 2 = d t * g t ^ 2 - (2 * z) * (d t * g t) + z ^ 2 * d t := by ring
  simp_rw [he] at h
  have h1 := (hd.mul (hg.pow 2)).intervalIntegrable (μ := volume) a b
  have h2 := ((hd.mul hg).const_mul (2 * z)).intervalIntegrable (μ := volume) a b
  have h3 := (hd.const_mul (z ^ 2)).intervalIntegrable (μ := volume) a b
  change IntervalIntegrable (fun t => d t * g t ^ 2) volume a b at h1
  change IntervalIntegrable (fun t => (2 * z) * (d t * g t)) volume a b at h2
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  change 0 ≤ B - 2 * z * A + z ^ 2 * D at h
  have hscaled := mul_nonneg hD.le h
  change 0 ≤ D * (B - 2 * z * A + z ^ 2 * D) at hscaled
  have hDe : D ≠ 0 := ne_of_gt hD
  have hmain : D * (B - 2 * z * A + z ^ 2 * D) = D * B - A ^ 2 := by
    dsimp only [z]
    field_simp [hDe]
    ring
  rw [hmain] at hscaled
  exact sub_nonneg.mp hscaled

/-- P0088 page 10 Lemma 3.3 and page 12 Case 3. The squared Perron
mass is the cost of a single average over twists. Use one uniform
energy bound for the finite family and sum its weights before
integrating in the twist variable. -/
theorem perron_twist_energy_le {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {a b : ℝ} (hab : a ≤ b)
    (d : ℝ → ℝ) (hd : Continuous d) (hd0 : ∀ t, 0 ≤ d t)
    (hD : 0 < ∫ t in a..b, d t) (k : ℝ → ℂ) (hk : Measurable k)
    (hkd : ∀ t, ‖k t‖ ≤ d t) (G : ι → ℝ → ℂ) (hG : ∀ i ∈ S, Continuous (G i))
    (E : ℝ) (hE : ∀ t ∈ Set.Icc a b, ∑ i ∈ S, w i * ‖G i t‖ ^ 2 ≤ E) :
    (∑ i ∈ S, w i * ‖∫ t in a..b, k t * G i t‖ ^ 2) ≤
      (∫ t in a..b, d t) ^ 2 * E := by
  let D := ∫ t in a..b, d t
  have hSingle (i : ι) (hi : i ∈ S) :
      ‖∫ t in a..b, k t * G i t‖ ^ 2 ≤ D * (∫ t in a..b, d t * ‖G i t‖ ^ 2) := by
    have hInt1 : IntervalIntegrable (fun t => d t * ‖G i t‖) volume a b :=
      (hd.mul (hG i hi).norm).intervalIntegrable a b
    have hIntk : IntervalIntegrable (fun t => k t * G i t) volume a b :=
      hInt1.mono_fun' (hk.mul (hG i hi).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun t => by
          change ‖k t * G i t‖ ≤ d t * ‖G i t‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hkd t) (norm_nonneg _)))
    have hNorm : ‖∫ t in a..b, k t * G i t‖ ≤ ∫ t in a..b, d t * ‖G i t‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
      refine intervalIntegral.integral_mono_on hab hIntk.norm hInt1 (fun t _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hkd t) (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans
      (twist_weighted_cauchy hab d (fun t => ‖G i t‖) hd (hG i hi).norm hd0 hD)
  have hInt (i : ι) (hi : i ∈ S) :
      IntervalIntegrable (fun t => w i * (d t * ‖G i t‖ ^ 2)) volume a b :=
    (hd.mul ((hG i hi).norm.pow 2)).const_mul (w i) |>.intervalIntegrable a b
  have hIntSum : IntervalIntegrable
      (fun t => ∑ i ∈ S, w i * (d t * ‖G i t‖ ^ 2)) volume a b := by
    convert IntervalIntegrable.sum S hInt using 1
    ext t
    exact (Finset.sum_apply t S (fun i t => w i * (d t * ‖G i t‖ ^ 2))).symm
  have hTwist : (∑ i ∈ S, w i * ∫ t in a..b, d t * ‖G i t‖ ^ 2) ≤ D * E := by
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum hInt]
    calc
      _ ≤ ∫ t in a..b, d t * E := by
        have hz : Continuous (fun t => d t * E) := hd.mul continuous_const
        refine intervalIntegral.integral_mono_on hab hIntSum
          (hz.intervalIntegrable a b) (fun t ht => ?_)
        have he : (∑ i ∈ S, w i * (d t * ‖G i t‖ ^ 2)) =
            d t * ∑ i ∈ S, w i * ‖G i t‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        exact he.trans_le (mul_le_mul_of_nonneg_left (hE t ht) (hd0 t))
      _ = _ := by rw [intervalIntegral.integral_mul_const]
  calc
    _ ≤ ∑ i ∈ S, w i * (D * ∫ t in a..b, d t * ‖G i t‖ ^ 2) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hSingle i hi) (hw i hi))
    _ = D * ∑ i ∈ S, w i * ∫ t in a..b, d t * ‖G i t‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ D * (D * E) := mul_le_mul_of_nonneg_left hTwist hD.le
    _ = _ := by dsimp [D]; ring

#print axioms twist_weighted_cauchy

end LeanLab.KumchevLiu2007.BlockSplit628
