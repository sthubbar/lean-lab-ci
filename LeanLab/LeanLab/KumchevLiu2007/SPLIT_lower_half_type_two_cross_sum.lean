/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_support
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_abel_gap

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped BigOperators Classical

/-- Liu and Zhan 1997 page 383, the inner sum before display 12, applied
to P0088 page 10 Lemma 3.2. The common support of two first variables
is an interval, so the inner sum obeys the monotone-weight Abel bound. -/
theorem type_two_cross_sum (x y M α : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hM : 0 < M)
    (m k r : ℕ) (hm : M ≤ (m : ℝ)) :
    let K := ⌊2 * Real.sqrt x / M⌋₊
    let Q (n : ℕ) :=
      Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x) ∧
        Real.sqrt x < ((m + k : ℕ) : ℝ) * n ∧
          ((m + k : ℕ) : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x)
    let w (n : ℕ) := max 0 (y - ((m + k : ℕ) : ℝ) ^ 2 * (r : ℝ) * (2 * (n : ℝ) + r)) *
      max 0 (y - (m : ℝ) ^ 2 * (r : ℝ) * (2 * (n : ℝ) + r))
    let θ (n : ℕ) := α * (((m + k : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) *
      (r : ℝ) * (2 * (n : ℝ) + r)
    ‖∑ n ∈ Finset.Icc 1 K, if Q n then w n • e (θ n) else 0‖ ≤
      y ^ 2 * G (10 * Real.sqrt x / M) (α * ((2 * k * r * (2 * m + k) : ℕ) : ℝ)) := by
  dsimp only
  let K := ⌊2 * Real.sqrt x / M⌋₊
  let Q (n : ℕ) :=
    Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x) ∧
      Real.sqrt x < ((m + k : ℕ) : ℝ) * n ∧
        ((m + k : ℕ) : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x)
  let w (n : ℕ) := max 0 (y - ((m + k : ℕ) : ℝ) ^ 2 * (r : ℝ) * (2 * (n : ℝ) + r)) *
    max 0 (y - (m : ℝ) ^ 2 * (r : ℝ) * (2 * (n : ℝ) + r))
  let θ (n : ℕ) := α * (((m + k : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) *
    (r : ℝ) * (2 * (n : ℝ) + r)
  obtain ⟨L, J, hJ, hSupport⟩ := type_two_common_interval x M hx hM m k r hm
  have hs₃ : Real.sqrt (3 * x) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hx.le]
    linarith
  have hFin : (Finset.Icc 1 K).filter Q = Finset.Ico L (L + J) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨_, hq⟩
      exact (hSupport n).mp hq
    · intro hn
      have hq : Q n := (hSupport n).mpr hn
      refine ⟨⟨?_, ?_⟩, hq⟩
      · by_contra! hh
        have hn0 : n = 0 := by omega
        have h := hq.1
        simp only [hn0, Nat.cast_zero, mul_zero] at h
        exact (Real.sqrt_nonneg x).not_gt h
      · apply Nat.le_floor
        apply (le_div_iff₀ hM).2
        calc
          (n : ℝ) * M ≤ (n : ℝ) * m := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
          _ ≤ (m : ℝ) * (n + r : ℕ) := by
            rw [mul_comm]
            gcongr
            exact_mod_cast (show n ≤ n + r by omega)
          _ ≤ Real.sqrt (3 * x) := hq.2.1
          _ ≤ _ := hs₃
  have hJ' : (J : ℝ) ≤ 10 * Real.sqrt x / M :=
    hJ.trans (div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg x]) hM.le)
  change ‖∑ n ∈ Finset.Icc 1 K, if Q n then w n • e (θ n) else 0‖ ≤ _
  rw [← Finset.sum_filter, hFin, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact type_two_abel_gap m k r L J y α _ hy hJ'

end LeanLab.KumchevLiu2007.BlockSplit628
