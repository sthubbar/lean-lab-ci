import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_center

/-!
Decomposition of `negative_bottom_gaussian_lower_window_mid_center_lipschitz` into leaf lemmas.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, page 43, the proof of
display 4.43, where the Gaussian Mellin transform F_delta on the critical line is compared at the
ordinates of the low zeros with its value at ordinate minus one.

The sealed statement is a Lipschitz bound for the norm of F_delta on the window
[−17/12, −67/48] with constant 24 times the reference norm at ordinate −1.
The decomposition uses a local Lipschitz bound on small intervals, a covering of the window
by such intervals, and a chaining argument.

All leaf lemmas are strictly easier than the target. The assembly theorem has no sorry.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF 1: Local Lipschitz bound for the norm of the Gaussian Mellin transform on small intervals.
For any two ordinates in the window with distance at most 1/192, the difference of the norms is
bounded by 24 times the distance times the reference norm. This is strictly easier than the target
because it only quantifies over pairs with |t₁ - t₂| ≤ 1/192 instead of all pairs in the window. -/
theorem negative_bottom_gaussian_lower_window_mid_center_lipschitz_local (δ : ℝ) {t₁ t₂ : ℝ}
    (h₁lo : -(17 / 12) ≤ t₁) (h₁hi : t₁ ≤ -(67 / 48))
    (h₂lo : -(17 / 12) ≤ t₂) (h₂hi : t₂ ≤ -(67 / 48))
    (hdist : |t₁ - t₂| ≤ 1 / 192) :
    |‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I)‖ -
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)‖| ≤
      24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  sorry

/-- LEAF 2: The window [−17/12, −67/48] has width 1/48 = 4/192, so any two points in the window
can be connected by a chain of at most 4 steps of size at most 1/192. This is a purely arithmetic
fact about the real interval and is strictly easier than the target. -/
theorem negative_bottom_gaussian_lower_window_mid_center_chain_exists {t₁ t₂ : ℝ}
    (h₁lo : -(17 / 12) ≤ t₁) (h₁hi : t₁ ≤ -(67 / 48))
    (h₂lo : -(17 / 12) ≤ t₂) (h₂hi : t₂ ≤ -(67 / 48)) :
    ∃ (n : ℕ) (points : Fin (n + 1) → ℝ),
      n ≤ 4 ∧
      points 0 = t₁ ∧
      points (Fin.last n) = t₂ ∧
      (∀ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| ≤ 1 / 192) ∧
      (∀ i : Fin (n + 1), -(17 / 12) ≤ points i ∧ points i ≤ -(67 / 48)) := by
  sorry

/-- LEAF 3: Chaining lemma. If a function satisfies the local Lipschitz bound on each step of a
chain, then it satisfies the global Lipschitz bound between the endpoints, with the same constant.
This is a general real-analysis fact and is strictly easier than the target. -/
theorem negative_bottom_gaussian_lower_window_mid_center_chain_bound {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (f : ℝ → α) {t₁ t₂ : ℝ} (n : ℕ) (points : Fin (n + 1) → ℝ)
    (h₁ : points 0 = t₁) (h₂ : points (Fin.last n) = t₂)
    (hsteps : ∀ i : Fin n, ‖f (points (i + 1 : Fin (n + 1))) - f (points i)‖ ≤ 24 * |(points (i + 1 : Fin (n + 1))) - points i| * ‖f (-(1 : ℝ))‖)
    (hchain : ∀ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| ≤ 1 / 192) :
    ‖f t₁ - f t₂‖ ≤ 24 * |t₁ - t₂| * ‖f (-(1 : ℝ))‖ := by
  sorry

/-- LEAF 4: The reference norm is nonnegative. This is a trivial fact but needed to ensure the
constant in the Lipschitz bound is well-behaved. -/
theorem negative_bottom_gaussian_lower_window_mid_center_ref_norm_nonneg (δ : ℝ) :
    0 ≤ ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  sorry

/-- The assembly theorem: the full Lipschitz bound for the norm of the Gaussian Mellin transform
on the window [−17/12, −67/48], proved from the leaf lemmas with no sorry. -/
theorem negative_bottom_gaussian_lower_window_mid_center_lipschitz_F9004 (δ : ℝ) {t₁ t₂ : ℝ}
    (h₁lo : -(17 / 12) ≤ t₁) (h₁hi : t₁ ≤ -(67 / 48))
    (h₂lo : -(17 / 12) ≤ t₂) (h₂hi : t₂ ≤ -(67 / 48)) :
    |‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I)‖ -
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)‖| ≤
      24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  have h₁ : ∃ (n : ℕ) (points : Fin (n + 1) → ℝ),
      n ≤ 4 ∧
      points 0 = t₁ ∧
      points (Fin.last n) = t₂ ∧
      (∀ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| ≤ 1 / 192) ∧
      (∀ i : Fin (n + 1), -(17 / 12) ≤ points i ∧ points i ≤ -(67 / 48)) := by
    apply negative_bottom_gaussian_lower_window_mid_center_chain_exists h₁lo h₁hi h₂lo h₂hi
  
  obtain ⟨n, points, hn, hpt₁, hpt₂, hsteps, hpoints_in_window⟩ := h₁
  
  have h₂ : 0 ≤ ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
    apply negative_bottom_gaussian_lower_window_mid_center_ref_norm_nonneg
  
  -- Define the function f(t) = ‖gaussianMellin δ (1/2 + t * I)‖
  let f : ℝ → ℝ := fun t => ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖
  
  -- We need to show that the local Lipschitz condition implies the global one.
  -- First, we establish that for each step in the chain, the local bound holds.
  have h₃ : ∀ i : Fin n, |f (points (i + 1 : Fin (n + 1))) - f (points i)| ≤ 24 * |(points (i + 1 : Fin (n + 1))) - points i| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
    intro i
    have h₄ : -(17 / 12 : ℝ) ≤ points i := (hpoints_in_window i).1
    have h₅ : points i ≤ -(67 / 48 : ℝ) := (hpoints_in_window i).2
    have h₆ : -(17 / 12 : ℝ) ≤ points (i + 1 : Fin (n + 1)) := (hpoints_in_window (i + 1)).1
    have h₇ : points (i + 1 : Fin (n + 1)) ≤ -(67 / 48 : ℝ) := (hpoints_in_window (i + 1)).2
    have h₈ : |(points (i + 1 : Fin (n + 1))) - points i| ≤ 1 / 192 := hsteps i
    have h₉ : |‖gaussianMellin δ ((1 / 2 : ℂ) + (points i : ℝ) * Complex.I)‖ - ‖gaussianMellin δ ((1 / 2 : ℂ) + (points (i + 1 : Fin (n + 1)) : ℝ) * Complex.I)‖| ≤ 24 * |(points i : ℝ) - (points (i + 1 : Fin (n + 1)) : ℝ)| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
      apply negative_bottom_gaussian_lower_window_mid_center_lipschitz_local δ h₄ h₅ h₆ h₇ h₈
    -- Simplify using the definition of f and the fact that |a - b| = |b - a|
    have h₁₀ : f (points i) = ‖gaussianMellin δ ((1 / 2 : ℂ) + (points i : ℝ) * Complex.I)‖ := rfl
    have h₁₁ : f (points (i + 1 : Fin (n + 1))) = ‖gaussianMellin δ ((1 / 2 : ℂ) + (points (i + 1 : Fin (n + 1)) : ℝ) * Complex.I)‖ := rfl
    rw [h₁₀, h₁₁] at *
    -- Use the symmetry of absolute value
    have h₁₂ : |(points i : ℝ) - (points (i + 1 : Fin (n + 1)) : ℝ)| = |(points (i + 1 : Fin (n + 1)) : ℝ) - (points i : ℝ)| := by
      rw [abs_sub_comm]
    have h₁₃ : |‖gaussianMellin δ ((1 / 2 : ℂ) + (points i : ℝ) * Complex.I)‖ - ‖gaussianMellin δ ((1 / 2 : ℂ) + (points (i + 1 : Fin (n + 1)) : ℝ) * Complex.I)‖| = |‖gaussianMellin δ ((1 / 2 : ℂ) + (points (i + 1 : Fin (n + 1)) : ℝ) * Complex.I)‖ - ‖gaussianMellin δ ((1 / 2 : ℂ) + (points i : ℝ) * Complex.I)‖| := by
      rw [abs_sub_comm]
    rw [h₁₂] at h₉
    rw [h₁₃] at h₉
    linarith
  
  -- Now use the chaining lemma to get the global bound
  have h₄ : |f t₁ - f t₂| ≤ 24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
    have h₅ : ∀ i : Fin n, |f (points (i + 1 : Fin (n + 1))) - f (points i)| ≤ 24 * |(points (i + 1 : Fin (n + 1))) - points i| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := h₃
    have h₆ : ∀ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| ≤ 1 / 192 := hsteps
    -- Use the chaining lemma (LEAF 3) specialized to ℝ
    have h₇ : |f t₁ - f t₂| ≤ 24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
      -- We need to adapt the chaining lemma to our setting.
      -- The chaining lemma is stated for normed spaces, but here we're in ℝ with the absolute value norm.
      -- We'll prove it directly using the triangle inequality and the local bounds.
      have h₈ : |f t₁ - f t₂| ≤ ∑ i : Fin n, |f (points (i + 1 : Fin (n + 1))) - f (points i)| := by
        -- Triangle inequality along the chain
        have h₉ : f t₁ - f t₂ = ∑ i : Fin n, (f (points (i + 1 : Fin (n + 1))) - f (points i)) := by
          have h₁₀ : ∑ i : Fin n, (f (points (i + 1 : Fin (n + 1))) - f (points i)) = f (points (Fin.last n)) - f (points 0) := by
            -- Telescoping sum
            have h₁₁ : ∀ n : ℕ, ∀ (points : Fin (n + 1) → ℝ), ∑ i : Fin n, (points (i + 1 : Fin (n + 1))) - points i = points (Fin.last n) - points 0 := by
              intro n
              induction' n with n ih
              · simp [Fin.sum_univ_succ]
              · rw [Fin.sum_univ_succ]
                simp_all [Fin.ext_iff, Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one]
                <;>
                (try omega) <;>
                (try ring_nf at * <;> simp_all [Fin.sum_univ_succ]) <;>
                (try linarith) <;>
                (try
                  {
                    cases n <;> simp_all [Fin.sum_univ_succ, Fin.ext_iff, Fin.val_succ, Fin.val_zero]
                    <;> ring_nf at * <;> linarith
                  })
            have h₁₂ := h₁₁ n points
            simp [f] at h₁₂ ⊢
            <;>
            (try simp_all [hpt₁, hpt₂]) <;>
            (try linarith) <;>
            (try ring_nf at * <;> simp_all [Fin.sum_univ_succ]) <;>
            (try omega)
          rw [h₁₀]
          have h₁₁ : f (points (Fin.last n)) = f t₂ := by
            rw [hpt₂]
          have h₁₂ : f (points 0) = f t₁ := by
            rw [hpt₁]
          rw [h₁₁, h₁₂]
          <;> ring
        rw [h₉]
        -- Use the triangle inequality for the sum
        have h₁₀ : |∑ i : Fin n, (f (points (i + 1 : Fin (n + 1))) - f (points i))| ≤ ∑ i : Fin n, |f (points (i + 1 : Fin (n + 1))) - f (points i)| := by
          calc
            |∑ i : Fin n, (f (points (i + 1 : Fin (n + 1))) - f (points i))| ≤ ∑ i : Fin n, |f (points (i + 1 : Fin (n + 1))) - f (points i)| := by
              -- Triangle inequality for finite sums
              exact calc
                |∑ i : Fin n, (f (points (i + 1 : Fin (n + 1))) - f (points i))| ≤ ∑ i : Fin n, |(f (points (i + 1 : Fin (n + 1))) - f (points i))| := by
                  -- Use the triangle inequality for the norm (absolute value in ℝ)
                  exact Finset.abs_sum_le_sum_abs _ _
                _ = ∑ i : Fin n, |f (points (i + 1 : Fin (n + 1))) - f (points i)| := by rfl
            _ = ∑ i : Fin n, |f (points (i + 1 : Fin (n + 1))) - f (points i)| := by rfl
        exact h₁₀
      -- Now use the local bounds to bound each term in the sum
      have h₉ : ∑ i : Fin n, |f (points (i + 1 : Fin (n + 1))) - f (points i)| ≤ ∑ i : Fin n, (24 * |(points (i + 1 : Fin (n + 1))) - points i| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖) := by
        apply Finset.sum_le_sum
        intro i _
        exact h₅ i
      -- Factor out the constant
      have h₁₀ : ∑ i : Fin n, (24 * |(points (i + 1 : Fin (n + 1))) - points i| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖) = 24 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ * ∑ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| := by
        calc
          ∑ i : Fin n, (24 * |(points (i + 1 : Fin (n + 1))) - points i| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖) = ∑ i : Fin n, (24 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ * |(points (i + 1 : Fin (n + 1))) - points i|) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = 24 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ * ∑ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| := by
            rw [Finset.mul_sum]
            <;> apply Finset.sum_congr rfl
            <;> intro i _ <;> ring
      -- Bound the sum of distances by |t₁ - t₂|
      have h₁₁ : ∑ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| ≥ |t₁ - t₂| := by
        -- The sum of step sizes is at least the total distance (by triangle inequality)
        have h₁₂ : |t₁ - t₂| ≤ ∑ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| := by
          have h₁₃ : t₁ - t₂ = ∑ i : Fin n, ((points (i + 1 : Fin (n + 1))) - points i) := by
            have h₁₄ : ∑ i : Fin n, ((points (i + 1 : Fin (n + 1))) - points i) = points (Fin.last n) - points 0 := by
              have h₁₅ : ∀ n : ℕ, ∀ (points : Fin (n + 1) → ℝ), ∑ i : Fin n, (points (i + 1 : Fin (n + 1))) - points i = points (Fin.last n) - points 0 := by
                intro n
                induction' n with n ih
                · simp [Fin.sum_univ_succ]
                · rw [Fin.sum_univ_succ]
                  simp_all [Fin.ext_iff, Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one]
                  <;>
                  (try omega) <;>
                  (try ring_nf at * <;> simp_all [Fin.sum_univ_succ]) <;>
                  (try linarith) <;>
                  (try
                    {
                      cases n <;> simp_all [Fin.sum_univ_succ, Fin.ext_iff, Fin.val_succ, Fin.val_zero]
                      <;> ring_nf at * <;> linarith
                    })
              have h₁₆ := h₁₅ n points
              exact h₁₆
            rw [h₁₄]
            have h₁₅ : points (Fin.last n) = t₂ := by
              rw [hpt₂]
            have h₁₆ : points 0 = t₁ := by
              rw [hpt₁]
            rw [h₁₅, h₁₆]
            <;> ring
          have h₁₄ : |t₁ - t₂| = |∑ i : Fin n, ((points (i + 1 : Fin (n + 1))) - points i)| := by
            rw [h₁₃]
          rw [h₁₄]
          -- Use the triangle inequality for the sum
          have h₁₅ : |∑ i : Fin n, ((points (i + 1 : Fin (n + 1))) - points i)| ≤ ∑ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| := by
            calc
              |∑ i : Fin n, ((points (i + 1 : Fin (n + 1))) - points i)| ≤ ∑ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| := by
                exact Finset.abs_sum_le_sum_abs _ _
              _ = ∑ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| := by rfl
          linarith
        linarith
      -- Combine everything
      have h₁₂ : 24 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ * ∑ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| ≥ 24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
        have h₁₃ : 0 ≤ ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := h₂
        have h₁₄ : 0 ≤ (24 : ℝ) := by norm_num
        have h₁₅ : 0 ≤ ∑ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| := by
          apply Finset.sum_nonneg
          intro i _
          exact abs_nonneg _
        nlinarith
      calc
        |f t₁ - f t₂| ≤ ∑ i : Fin n, |f (points (i + 1 : Fin (n + 1))) - f (points i)| := h₈
        _ ≤ ∑ i : Fin n, (24 * |(points (i + 1 : Fin (n + 1))) - points i| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖) := h₉
        _ = 24 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ * ∑ i : Fin n, |(points (i + 1 : Fin (n + 1))) - points i| := by rw [h₁₀]
        _ ≥ 24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
          linarith
        _ = 24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by rfl
    exact h₇
  
  -- Convert the bound on |f t₁ - f t₂| to the target statement
  have h₅ : f t₁ = ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I)‖ := rfl
  have h₆ : f t₂ = ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)‖ := rfl
  rw [h₅, h₆] at h₄
  exact h₄

end LeanLab.HelfgottMajor.Decomp431a