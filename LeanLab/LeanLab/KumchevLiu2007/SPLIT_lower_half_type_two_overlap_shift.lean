/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_symmetric_shift
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_support

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Complex LeanLab.PNTPort.LargeSieve
open scoped BigOperators Classical

set_option maxHeartbeats 1500000 in
/-- Liu and Zhan 1997 page 382 after display 13, applied to P0088 page 10
Lemma 3.2. For a fixed first variable, the triangular overlap is
a diagonal term and a sum over positive shifts of the second variable.
The shifted bilinear phase is quadratic in the first variable. -/
theorem type_two_overlap_shift (x M y α : ℝ) (hx : 0 < x) (hM : 0 < M)
    (hy : 0 ≤ y) (hyx : y ≤ x) (m : ℕ) (hm : M ≤ (m : ℝ)) (b : ℕ → ℂ) :
    let K := ⌊2 * Real.sqrt x / M⌋₊
    let R := ⌊y / (M * Real.sqrt x)⌋₊
    let U := Finset.Icc 1 K
    let V := Finset.Icc 1 R
    let Q (n : ℕ) := Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * n ≤ Real.sqrt (3 * x)
    let g (n : ℕ) := if Q n then
      b n * fourier (((m * n) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) else 0
    let F (n k : ℕ) := max 0 (y - |((m * n : ℕ) : ℝ) ^ 2 - ((m * k : ℕ) : ℝ) ^ 2|) *
      (g n * (starRingEnd ℂ) (g k)).re
    let h (r n : ℕ) := if Q n ∧ Q (n + r) then
      ((max 0 (y - (m : ℝ) ^ 2 * r * (2 * (n : ℝ) + r)) : ℝ) : ℂ) *
        e (α * (m : ℝ) ^ 2 * r * (2 * (n : ℝ) + r)) else 0
    (∑ n ∈ U, ∑ k ∈ U, F n k) =
      y * (∑ n ∈ U, if Q n then ‖b n‖ ^ 2 else 0) +
        2 * ∑ r ∈ V, ∑ n ∈ U, (b (n + r) * (starRingEnd ℂ) (b n) * h r n).re := by
  dsimp only
  let K := ⌊2 * Real.sqrt x / M⌋₊
  let R := ⌊y / (M * Real.sqrt x)⌋₊
  let U := Finset.Icc 1 K
  let V := Finset.Icc 1 R
  let Q (n : ℕ) := Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * n ≤ Real.sqrt (3 * x)
  let g (n : ℕ) := if Q n then
    b n * fourier (((m * n) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) else 0
  let F (n k : ℕ) := max 0 (y - |((m * n : ℕ) : ℝ) ^ 2 - ((m * k : ℕ) : ℝ) ^ 2|) *
    (g n * (starRingEnd ℂ) (g k)).re
  let h (r n : ℕ) := if Q n ∧ Q (n + r) then
    ((max 0 (y - (m : ℝ) ^ 2 * r * (2 * (n : ℝ) + r)) : ℝ) : ℂ) *
      e (α * (m : ℝ) ^ 2 * r * (2 * (n : ℝ) + r)) else 0
  change (∑ n ∈ U, ∑ k ∈ U, F n k) =
    y * (∑ n ∈ U, if Q n then ‖b n‖ ^ 2 else 0) +
      2 * ∑ r ∈ V, ∑ n ∈ U, (b (n + r) * (starRingEnd ℂ) (b n) * h r n).re
  have hR0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hF (a b : ℕ) : F a b = F b a := by
    dsimp [F]
    rw [abs_sub_comm]
    congr 1
    simp [Complex.mul_re, mul_comm]
  have hF0 (n : ℕ) : F 0 n = 0 := by
    have hq : ¬ Q 0 := by simp [Q, hR0.not_gt]
    simp [F, g, hq]
  have hPhase (n : ℕ) :
      fourier (((m * n) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) =
        e ((((m * n : ℕ) : ℝ) ^ 2) * α) := by
    rw [Task556d.fourier_nat_eq_e, Nat.cast_pow]
  have hDiag (n : ℕ) : F n n = y * (if Q n then ‖b n‖ ^ 2 else 0) := by
    have hN (z : ℂ) : (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm]
      simpa using congrArg Complex.re (Complex.mul_conj z)
    simp only [F, sub_self, abs_zero, sub_zero, max_eq_right hy, hN]
    by_cases hq : Q n
    · simp only [g, hq, ite_true, hPhase, norm_mul, norm_e, mul_one]
    · simp [g, hq]
  have hShift (r n : ℕ) : F (n + r) n = (b (n + r) * (starRingEnd ℂ) (b n) * h r n).re := by
    by_cases hn : Q n
    · by_cases hnr : Q (n + r)
      · let ζ := (m : ℝ) ^ 2 * (r : ℝ) * (2 * (n : ℝ) + r)
        have hζ : 0 ≤ ζ := by dsimp [ζ]; positivity
        have hdiff : ((m * (n + r) : ℕ) : ℝ) ^ 2 - ((m * n : ℕ) : ℝ) ^ 2 = ζ := by
          dsimp [ζ]
          push_cast
          ring
        have hp : e ((((m * (n + r) : ℕ) : ℝ) ^ 2) * α) *
            (starRingEnd ℂ) (e ((((m * n : ℕ) : ℝ) ^ 2) * α)) = e (α * ζ) := by
          rw [← e_neg, ← e_add]
          congr 1
          rw [← hdiff]
          ring
        simp only [F, g, h, hn, hnr, and_self, ite_true, hdiff, abs_of_nonneg hζ,
          hPhase, map_mul]
        rw [show b (n + r) * e ((((m * (n + r) : ℕ) : ℝ) ^ 2) * α) *
            ((starRingEnd ℂ) (b n) * (starRingEnd ℂ) (e ((((m * n : ℕ) : ℝ) ^ 2) * α))) =
          b (n + r) * (starRingEnd ℂ) (b n) *
            (e ((((m * (n + r) : ℕ) : ℝ) ^ 2) * α) *
              (starRingEnd ℂ) (e ((((m * n : ℕ) : ℝ) ^ 2) * α))) by ring, hp]
        have hFreq : α * (m : ℝ) ^ 2 * r * (2 * (n : ℝ) + r) = α * ζ := by
          dsimp [ζ]
          ring
        rw [hFreq]
        change max 0 (y - ζ) * (b (n + r) * (starRingEnd ℂ) (b n) * e (α * ζ)).re =
          (b (n + r) * (starRingEnd ℂ) (b n) * ((max 0 (y - ζ) : ℝ) * e (α * ζ))).re
        simp [Complex.mul_re]; ring
      · simp [F, g, h, hn, hnr]
    · simp [F, g, h, hn]
  have hSupport (r n : ℕ) (hn : Q n) (hnr : Q (n + r)) :
      n + r ≤ K ∧ (0 < y - (m : ℝ) ^ 2 * r * (2 * (n : ℝ) + r) → r ≤ R) := by
    have hs₃ : Real.sqrt (3 * x) ≤ 2 * Real.sqrt x := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hx.le]
      linarith
    constructor
    · apply Nat.le_floor
      apply (le_div_iff₀ hM).2
      have hh := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (n + r))
      exact hh.trans (by rw [mul_comm]; exact hnr.2.trans hs₃)
    · intro hw
      apply Nat.le_floor
      exact (type_two_gap_bounds x y M hx hM m n r hm hn.1 hnr.2 (by linarith)).2
  have hCut (r n : ℕ) :
      (if n + r ≤ K then F (n + r) n else 0) =
        (b (n + r) * (starRingEnd ℂ) (b n) * h r n).re := by
    rw [hShift]
    split_ifs with hw
    · rfl
    · by_cases hq : Q n ∧ Q (n + r)
      · exact (hw (hSupport r n hq.1 hq.2).1).elim
      · simp [h, hq]
  have hRK : R ≤ K := by
    apply Nat.floor_mono
    have hh : y / (M * Real.sqrt x) ≤ Real.sqrt x / M := by
      apply (div_le_div_iff₀ (mul_pos hM hR0) hM).mpr
      nlinarith [mul_le_mul_of_nonneg_left hyx hM.le, Real.sq_sqrt hx.le]
    have hh₂ : Real.sqrt x / M ≤ 2 * Real.sqrt x / M :=
      div_le_div_of_nonneg_right (by linarith) hM.le
    exact hh.trans hh₂
  have hzero (r n : ℕ) (hr : R < r) : h r n = 0 := by
    by_cases hq : Q n ∧ Q (n + r)
    · have hh : y - (m : ℝ) ^ 2 * r * (2 * (n : ℝ) + r) ≤ 0 :=
        le_of_not_gt fun hp => (not_le_of_gt hr) ((hSupport r n hq.1 hq.2).2 hp)
      simp [h, hq, max_eq_left hh]
    · simp [h, hq]
  have hVsub : V ⊆ U := Finset.Icc_subset_Icc_right hRK
  have hEnlarge : (∑ r ∈ V, ∑ n ∈ U, (b (n + r) * (starRingEnd ℂ) (b n) * h r n).re) =
      ∑ r ∈ U, ∑ n ∈ U, (b (n + r) * (starRingEnd ℂ) (b n) * h r n).re := by
    refine Finset.sum_subset hVsub ?_
    intro r hr hrv
    have hlo := (Finset.mem_Icc.mp hr).1
    have hr' : R < r := by
      by_contra! hr'
      exact hrv (Finset.mem_Icc.mpr ⟨hlo, hr'⟩)
    simp [hzero r _ hr']
  rw [type_two_symmetric_shift_split K F hF hF0]
  simp_rw [hDiag, hCut, ← Finset.mul_sum]
  rw [hEnlarge]

end LeanLab.KumchevLiu2007.BlockSplit628
