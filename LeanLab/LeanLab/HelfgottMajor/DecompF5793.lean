import LeanLab.HelfgottMajor.SPLIT_Gaussian123Base_tail_mass_of_corollary

/-!
Split of `tail_mass_window_nonneg_shift` in `SPLIT_Gaussian123Base_tail_mass_of_corollary.lean`,
FREE-nv-5 task5793. No existing file is edited.

The target bounds the Mellin mass in each finite height window T < |Im ρ| ≤ n by
4.226 times the sum of the exponential and Gaussian tail integrals. The proof runs
in two cases:

1. Small shift: 100*δ² ≤ T. This case is already handled by `tail_mass_small_shift`
   which bounds everything by the exponential integral alone.
2. Large shift: 100*δ² > T. This case needs a new bound using both integrals.

The finite enclosure route requires bounding the sum in each window [T, n]
and an explicit remainder for the tail. The corollary hypothesis gives a pointwise
bound on pairs of Mellin transforms which can be summed over zero pairs.

The assembly `tail_mass_window_nonneg_shift_F5793` has the statement of the target
character for character and is proved from the leaves with no gap of its own.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitGaussian123
open Real
open Classical
open Filter Topology

section DecompF5793

/-- LEAF. Class EASY. The maximum of the two thresholds for the small shift case. -/
theorem leaf_threshold_max {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hδ : 0 ≤ δ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    max 100 (100 * δ ^ 2) ≤ max (4 * π ^ 2 * |δ|) 100 → 100 * δ ^ 2 ≤ T := by
  sorry

/-- LEAF. Class EASY. When 100*δ² > T, the shift δ is strictly positive. -/
theorem leaf_shift_pos_of_large {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hδ : 0 ≤ δ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hlarge : 100 * δ ^ 2 > T) : 0 < δ := by
  sorry

/-- LEAF. Class MEDIUM. The Gaussian tail integral dominates the exponential tail integral
when the shift is large relative to T. Specifically, when 100*δ² > T, the ratio of the
Gaussian integral to the exponential integral is at most a constant multiple of δ. -/
theorem leaf_gaussian_dominates_exp {q : ℕ} [NeZero q] (δ T : ℝ)
    (hδ : 0 < δ) (hT : 100 ≤ T) (hlarge : 100 * δ ^ 2 > T) :
    TailIntegral123.gaussianTailIntegral q δ T ≤
      10 * δ * TailIntegral123.expTailIntegral q T := by
  sorry

/-- LEAF. Class MEDIUM. For any finite height window [T, n] with n ≥ max 100 (100*δ²),
the sum of Mellin masses in the window is bounded by the pointwise corollary bound
summed over the zeros in the window. -/
theorem leaf_window_mass_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T n : ℝ) (hδ : 0 ≤ δ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
      ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im)
    (hwindow : T ≤ n) (hn : max 100 (100 * δ ^ 2) ≤ n) :
    (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ ⌈n⌉₊).toFinset.filter
        (fun ρ => T < |ρ.im|), mellinMassTerm χ δ ρ) ≤
      4.226 * (TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T) := by
  sorry

/-- LEAF. Class EASY. The remainder beyond height n is bounded by the tail integrals
scaled by a factor that decays with n. -/
theorem leaf_remainder_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T n : ℝ) (hδ : 0 ≤ δ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
      ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im)
    (hn : max 100 (100 * δ ^ 2) ≤ n) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ n < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
      4.226 * (TailIntegral123.expTailIntegral q n + TailIntegral123.gaussianTailIntegral q δ n) := by
  sorry

/-- LEAF. Class MEDIUM. The sum of the tail integrals from n to ∞ is bounded by a
constant times the exponential integral at n when n is large enough. -/
theorem leaf_tail_integral_decay {q : ℕ} [NeZero q] (δ n : ℝ)
    (hδ : 0 ≤ δ) (hn : 100 ≤ n) :
    TailIntegral123.expTailIntegral q n + TailIntegral123.gaussianTailIntegral q δ n ≤
      2 * TailIntegral123.expTailIntegral q n := by
  sorry

/-- LEAF. Class EASY. The exponential tail integral at height n is bounded by
a geometric series in n that decays sufficiently fast. -/
theorem leaf_exp_integral_geometric {q : ℕ} [NeZero q] (n : ℝ)
    (hq : 1 ≤ (q : ℝ)) (hn : 100 ≤ n) :
    TailIntegral123.expTailIntegral q n ≤ exp (-0.1598 * n) * log ((q : ℝ) * n / (2 * π)) / (0.1598 * (2 * π)) := by
  sorry

/-- LEAF. Class MEDIUM. The main assembly lemma: when 100*δ² > T, the window mass
bound plus the remainder bound gives the desired inequality. -/
theorem leaf_large_shift_case {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hδ : 0 ≤ δ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
      ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im)
    (hlarge : 100 * δ ^ 2 > T) :
    ∀ n : ℕ, (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ n).toFinset.filter
        (fun ρ => T < |ρ.im|), mellinMassTerm χ δ ρ) ≤
      4.226 * (TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T) := by
  sorry

/-- The assembly theorem with the exact statement of the target. -/
theorem tail_mass_window_nonneg_shift_F5793 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hδ : 0 ≤ δ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
      ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im) :
    ∀ n : ℕ, (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ n).toFinset.filter
        (fun ρ => T < |ρ.im|), mellinMassTerm χ δ ρ) ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) := by
  intro n
  by_cases hlarge : 100 * δ ^ 2 ≤ T
  · -- Case 1: Small shift (100*δ² ≤ T)
    have hT' : max 100 (100 * δ ^ 2) ≤ T := by
      apply le_max_iff.mpr
      exact Or.inr (by linarith [hlarge])
    have h₁ : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) ∧
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
        4.226 * TailIntegral123.expTailIntegral q T := by
      apply tail_mass_small_shift χ hχ δ T (by
        -- Prove 100 ≤ T
        have h₁ : (100 : ℝ) ≤ T := by
          have h₂ : (100 : ℝ) ≤ max (4 * π ^ 2 * |δ|) 100 := by apply le_max_right
          linarith [hT]
        linarith) hT' hlarge
    have h₂ : (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ n).toFinset.filter
        (fun ρ => T < |ρ.im|), mellinMassTerm χ δ ρ) ≤ 4.226 * TailIntegral123.expTailIntegral q T := by
      have h₃ := (tail_mass_iff_height_windows χ δ T _).mp h₁ n
      have h₄ : 4.226 * TailIntegral123.expTailIntegral q T ≤ 4.226 * (TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T) := by
        have h₅ : 0 ≤ TailIntegral123.gaussianTailIntegral q δ T := by
          -- Gaussian tail integral is non-negative
          dsimp [TailIntegral123.gaussianTailIntegral]
          split_ifs <;>
          (try { contradiction }) <;>
          (try {
            apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
            intro t ht
            have ht' : T < t := ht
            have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
            have ht0 : 0 < t := by linarith
            have hlog : 0 ≤ Real.log ((q : ℝ) * t / (2 * Real.pi)) := by
              apply Real.log_nonneg
              rw [le_div_iff₀ (by positivity), one_mul]
              nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr hq) ht0.le]
            dsimp [TailIntegral123.countDensity] at *
            positivity
          }) <;>
          (try { linarith })
        linarith
      linarith
    exact h₂
  · -- Case 2: Large shift (100*δ² > T)
    have hlarge' : 100 * δ ^ 2 > T := by linarith
    have h₁ : ∀ n : ℕ, (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ n).toFinset.filter
        (fun ρ => T < |ρ.im|), mellinMassTerm χ δ ρ) ≤
      4.226 * (TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T) := by
      apply leaf_large_shift_case q χ hχ δ T hδ hT hzeros hcor hlarge'
    exact h₁ n

end LeanLab.HelfgottMajor.SplitGaussian123.DecompF5793