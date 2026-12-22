import LeanLab.LanguascoPintzZaccagnini2007.DecompF10213

/-!
Montgomery 1971 page 66, Theorem 8.4. These examples test the separate
bounds on the whole square sum in DecompF10213.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset

noncomputable section

/-- With one sample the off-diagonal bound on the whole square sum
omits an arbitrarily large diagonal term. -/
theorem montgomery_off_diagonal_counterexample856 (C : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧
      C * (1 + (1 : ℝ)⁻¹) * (∑ _n ∈ Icc N (2 * N), (1 : ℝ)) <
      ‖∑ n ∈ Icc N (2 * N), (n : ℂ) ^ (-(0 : ℂ))‖ ^ 2 := by
  let N := ⌈2 * C⌉₊ + 1
  have hN : 1 ≤ N := by dsimp [N]; omega
  refine ⟨N, hN, ?_⟩
  have hN' : 2 * C < (N : ℝ) := by
    dsimp [N]
    push_cast
    linarith [Nat.le_ceil (2 * C)]
  have hcard : (Icc N (2 * N)).card = N + 1 := by rw [Nat.card_Icc]; omega
  have hnorm : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
    simpa using Complex.norm_natCast (N + 1)
  simp [hcard, nsmul_eq_mul, hnorm]
  nlinarith only [mul_lt_mul_of_pos_right hN' (show 0 < (N : ℝ) + 1 by positivity)]

/-- A polynomial supported at one is constant. Well-spaced samples
can therefore violate a bound on the whole square sum independent of their number. -/
theorem montgomery_diagonal_counterexample856 (C : ℝ) :
    ∃ (P : Finset ℂ) (T : ℝ),
      2 ≤ T ∧ (∀ s ∈ P, 0 ≤ s.re ∧ |s.im| ≤ T) ∧
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → 1 ≤ |s.im - s'.im|) ∧
      C < ∑ s ∈ P, ‖∑ n ∈ (Icc 1 2 : Finset ℕ),
        (if n = 1 then (1 : ℂ) else 0) * (n : ℂ) ^ (-s)‖ ^ 2 := by
  classical
  let K := ⌈C⌉₊ + 1
  let point (k : ℕ) : ℂ := (k : ℂ) * Complex.I
  have hpoint (k : ℕ) : (point k).re = 0 ∧ (point k).im = k := by
    simp [point, Complex.mul_re, Complex.mul_im]
  let P := (range K).image point
  refine ⟨P, (K : ℝ) + 2, by linarith [Nat.cast_nonneg (α := ℝ) K], ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hs
    have hk' : (k : ℝ) ≤ K := by exact_mod_cast (mem_range.mp hk).le
    rw [(hpoint k).1, (hpoint k).2, abs_of_nonneg (by positivity)]
    exact ⟨le_rfl, by linarith⟩
  · intro s hs t ht hst
    obtain ⟨k, _, rfl⟩ := mem_image.mp hs
    obtain ⟨j, _, rfl⟩ := mem_image.mp ht
    rw [(hpoint k).2, (hpoint j).2]
    have hjk : k ≠ j := fun h => hst (congrArg point h)
    rcases lt_or_gt_of_ne hjk with h | h
    · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
      exact le_abs.mpr (Or.inr (by linarith))
    · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show j + 1 ≤ k by omega)
      exact le_abs.mpr (Or.inl (by linarith))
  · have hcard : P.card = K := by
      dsimp [P]
      rw [card_image_of_injective _ (fun {i j} hij => by
        have h := congrArg Complex.im hij
        rw [(hpoint i).2, (hpoint j).2] at h
        exact_mod_cast h), card_range]
    have hinner (s : ℂ) : (∑ n ∈ (Icc 1 2 : Finset ℕ),
        (if n = 1 then (1 : ℂ) else 0) * (n : ℂ) ^ (-s)) = 1 := by
      have hI : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
      norm_num [hI]
    simp only [hinner, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one, hcard]
    dsimp [K]
    push_cast
    linarith [Nat.le_ceil C]

end

end LeanLab.LPZ2007
