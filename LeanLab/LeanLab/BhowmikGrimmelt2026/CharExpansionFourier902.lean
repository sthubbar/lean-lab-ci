/-
The finite Fourier step preceding display 7.10 on P0029 page 27.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Convolution

namespace LeanLab.BhowmikGrimmelt2026

open MeasureTheory ArithmeticFunction

/-- The weighted smoothed Goldbach integral extracts the discrete Ramanujan
weight at the sum of the two indices minus the target. This is the Fourier
coefficient computation preceding the character expansion in display 7.10. -/
theorem smoothed_integral_eq_bR_convolution902 (ϕ G : ℝ → ℝ) (N : ℕ)
    (R : ℝ) (T : ℕ → ℝ) (hG : Function.support G ⊆ Set.Icc (-2) 2)
    (hT : ∀ q ∈ Finset.Icc 1 ⌊R⌋₊, 0 < T q) :
    (∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * bRhat G R T α * ee (-(N * α))) =
      ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ((vonMangoldt n * ϕ (n / N) * (vonMangoldt k * ϕ (k / N)) : ℝ) : ℂ) *
          bR G R T ((n : ℤ) + k - N) := by
  classical
  let K : Finset ℤ := (Finset.Icc 1 ⌊R⌋₊).biUnion
    (fun q => Finset.Icc ⌈-2 * T q⌉ ⌊2 * T q⌋)
  have hb (m : ℤ) (hm : m ∉ K) : bR G R T m = 0 := by
    unfold bR
    apply Finset.sum_eq_zero
    intro q hq
    have hm' : m ∉ Finset.Icc ⌈-2 * T q⌉ ⌊2 * T q⌋ := fun hm' =>
      hm (Finset.mem_biUnion.mpr ⟨q, hq, hm'⟩)
    rw [GT_int_eq_zero hG (hT q hq) m hm']
    simp
  have hfinite (α : ℝ) :
      bRhat G R T α = ∑ m ∈ K, bR G R T m * ee (-(α * m)) := by
    unfold bRhat
    exact tsum_eq_sum (fun m hm => by simp [hb m hm])
  have hcoeff (j : ℤ) :
      (∫ α in (0 : ℝ)..1, bRhat G R T α * ee ((j : ℝ) * α)) = bR G R T j := by
    have hsplit (α : ℝ) :
        bRhat G R T α * ee ((j : ℝ) * α) =
          ∑ m ∈ K, bR G R T m * ee (((j - m : ℤ) : ℝ) * α) := by
      rw [hfinite, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      rw [mul_assoc, ee_mul]
      congr 2
      push_cast
      ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_finsetSum (s := K)
      (f := fun m α => bR G R T m * ee (((j - m : ℤ) : ℝ) * α))
      (fun m _ => (continuous_const.mul (ee_contDiff.continuous.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 1)]
    simp_rw [intervalIntegral.integral_const_mul, integral_ee_int, sub_eq_zero, mul_ite,
      mul_one, mul_zero]
    by_cases hj : j ∈ K
    · simp [hj]
    · simp [hj, hb j hj]
  let w : ℕ → ℂ := fun n => ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ)
  let F : ℕ → ℕ → ℝ → ℂ := fun n k α =>
    (w n * w k) * (bRhat G R T α * ee ((((n : ℤ) + k - N : ℤ) : ℝ) * α))
  have hExpand (α : ℝ) :
      Sphi ϕ N α ^ 2 * bRhat G R T α * ee (-(N * α)) =
        ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), F n k α := by
    simp only [Sphi, pow_two]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro k _
    unfold F w
    calc
      _ = (((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) *
            ((vonMangoldt k * ϕ (k / N) : ℝ) : ℂ)) *
          (bRhat G R T α * ((ee (α * n) * ee (α * k)) * ee (-(N * α)))) := by ring
      _ = _ := by
        rw [ee_mul, ee_mul]
        congr 4
        push_cast
        ring
  have hcont : Continuous (bRhat G R T) := by
    rw [show bRhat G R T = fun α => ∑ m ∈ K, bR G R T m * ee (-(α * m)) from
      funext hfinite]
    exact continuous_finsetSum _ (fun m _ => continuous_const.mul
      (ee_contDiff.continuous.comp (continuous_id.mul continuous_const).neg))
  have hF (n k : ℕ) : IntervalIntegrable (F n k) volume 0 1 :=
    (continuous_const.mul (hcont.mul (ee_contDiff.continuous.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  simp_rw [hExpand]
  rw [intervalIntegral.integral_finsetSum (s := Finset.range (N + 1))
    (f := fun n α => ∑ k ∈ Finset.range (N + 1), F n k α) (fun n _ => by
      convert IntervalIntegrable.sum (Finset.range (N + 1)) (fun k _ => hF n k) using 1
      ext α
      simp)]
  apply Finset.sum_congr rfl
  intro n _
  rw [intervalIntegral.integral_finsetSum (s := Finset.range (N + 1))
    (f := fun k α => F n k α) (fun k _ => hF n k)]
  apply Finset.sum_congr rfl
  intro k _
  unfold F
  rw [intervalIntegral.integral_const_mul, hcoeff]
  simp [w, Complex.ofReal_mul]

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.smoothed_integral_eq_bR_convolution902
