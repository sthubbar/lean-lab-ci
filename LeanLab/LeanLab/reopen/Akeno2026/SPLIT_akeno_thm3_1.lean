/-
Split of `akeno_thm3_1`, the statement

  `∀ θ : ℝ, 0 < θ → θ < 1 / 6 → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → BetaLevel θ η`.

`BetaLevel θ η` has two counted sums: the first runs over `m + n = N` with the product
weight `β`, the second over the switched problem `2m + n = N` with odd modulus. Each of
them bounds an exceptional count by `C₁ X (ln X)^{-A}` for one pair of constants `C₁, C₂`.
Inside each sum the admissible ranges of `β` split into the single factor case `k = 1`,
where the ranges are pinned to `lo i = 1` and `hi i = X` and `β` is `Λ` on `[1, ⌊X⌋]`, and
the multi factor case `1 < k`, where the ranges satisfy `X ^ η < lo i < hi i ≤ 2 lo i` and
`∏ i, lo i ≤ X`. The two cases are proved by different arguments, so they are separate
leaves:

  LEAF 1: first sum, single factor ranges.
  LEAF 2: first sum, multi factor ranges.
  LEAF 3: second switched sum, single factor ranges.
  LEAF 4: second switched sum, multi factor ranges.

Each leaf carries the whole `∃ η₀, ∀ η ≤ η₀` shape of the target for its own piece, so
`akeno_thm3_1_split` takes the smallest of the four thresholds, and for each `X`, each
`A` and each admissible range takes the larger of the constants: raising the constant of
the threshold inside `excCount` can only remove exceptions, which is `split_excCount_le_const`
below. The assembly uses no `sorry` and does not use `akeno_thm3_1`.
-/
import LeanLab.Akeno2026.Statements
namespace Reopen
open LeanLab LeanLab.Akeno2026

namespace LeanLab.Akeno2026
open Real Finset
open scoped ContDiff ArithmeticFunction.vonMangoldt


/-! ### Elementary bookkeeping for the assembly -/

/-- Multiplying an inequality by the nonnegative factor `X / L` preserves it. -/
private theorem split_div_const_mono {X L c c' : ℝ} (hX : 0 ≤ X) (hL : 0 < L) (h : c ≤ c') :
    c * X / L ≤ c' * X / L := by
  have h0 : 0 ≤ X / L := div_nonneg hX (le_of_lt hL)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right h h0

/-- The exception count at a larger threshold constant is at most the count at a smaller
one, at the same scale `X / L`. -/
private theorem split_excCount_le_const {S : ℕ → Prop} {f : ℕ → ℝ} {X L c c' : ℝ}
    (hX : 0 ≤ X) (hL : 0 < L) (h : c ≤ c') :
    excCount S (fun N => f N ≤ c' * X / L) X ≤
      excCount S (fun N => f N ≤ c * X / L) X :=
  excCount_mono (fun _ _ hN => le_trans hN (split_div_const_mono hX hL h)) X

private theorem split_le_max_four_a {a b c d : ℝ} : a ≤ max a (max b (max c d)) :=
  le_max_left a _

private theorem split_le_max_four_b {a b c d : ℝ} : b ≤ max a (max b (max c d)) :=
  le_trans (le_max_left b (max c d)) (le_max_right a (max b (max c d)))

private theorem split_le_max_four_c {a b c d : ℝ} : c ≤ max a (max b (max c d)) :=
  le_trans (le_max_left c d)
    (le_trans (le_max_right b (max c d)) (le_max_right a (max b (max c d))))

private theorem split_le_max_four_d {a b c d : ℝ} : d ≤ max a (max b (max c d)) :=
  le_trans (le_max_right c d)
    (le_trans (le_max_right b (max c d)) (le_max_right a (max b (max c d))))

/-! ### The four leaves -/

/-- LEAF: 1 of the split. The first sum of `BetaLevel` in the single factor range
`k = 1`, `lo i = 1`, `hi i = X`, where `β` is `Λ` on `[1, ⌊X⌋]`: the threshold `η₀` is
produced here, and for every `η ∈ (0, η₀]`, every factor count, every pair of smooth
weights supported in `[η, 1]` and every `A > 0` there are constants `C₁, C₂` such that for
every `X ≥ 2` the `betaSum`-exceptions among all integers of `(X/2, X]` number at most
`C₁ X (ln X)^{-A}`. -/
theorem leaf_first_sum_single_factor :
    ∀ θ : ℝ, 0 < θ → θ < 1 / 6 →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∀ k : ℕ, 1 ≤ k → ∀ w₁ w₂ : ℝ → ℝ, SmoothWeight η w₁ → SmoothWeight η w₂ →
          ∀ A : ℝ, 0 < A → ∃ C₁ C₂ : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ lo hi : Fin k → ℝ,
            (k = 1 ∧ ∀ i, lo i = 1 ∧ hi i = X) →
              (excCount (fun _ => True)
                  (fun N => betaSum θ (beta k lo hi) w₁ w₂ X N ≤
                    C₂ * X / Real.log X ^ A) X : ℝ)
                ≤ C₁ * X / Real.log X ^ A := by
  sorry

/-- LEAF: 2 of the split. The first sum of `BetaLevel` in the multi factor range
`1 < k`, `X ^ η < lo i < hi i ≤ 2 lo i`, `∏ i, lo i ≤ X`: the same conclusion as LEAF 1,
now for a product of `k ≥ 2` von Mangoldt factors, where the threshold `η₀` has to be
small enough for the ranges themselves to satisfy `X ^ η < lo i`. -/
theorem leaf_first_sum_multi_factor :
    ∀ θ : ℝ, 0 < θ → θ < 1 / 6 →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∀ k : ℕ, 1 ≤ k → ∀ w₁ w₂ : ℝ → ℝ, SmoothWeight η w₁ → SmoothWeight η w₂ →
          ∀ A : ℝ, 0 < A → ∃ C₁ C₂ : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ lo hi : Fin k → ℝ,
            (1 < k ∧ (∀ i, X ^ η < lo i ∧ lo i < hi i ∧ hi i ≤ 2 * lo i) ∧
              ∏ i, lo i ≤ X) →
              (excCount (fun _ => True)
                  (fun N => betaSum θ (beta k lo hi) w₁ w₂ X N ≤
                    C₂ * X / Real.log X ^ A) X : ℝ)
                ≤ C₁ * X / Real.log X ^ A := by
  -- REAL PROOF ATTEMPT (blocked, OUT OF REACH).
  --   Multi-factor leaf of Theorem 3.1 (k >= 2, X ^ eta < lo i < hi i <= 2 lo i,
  --   prod i, lo i <= X). Produce eta_0 > 0 and, for every eta in (0, eta_0], k >= 2,
  --   smooth w_1, w_2 on [eta,1] and A > 0, constants C_1, C_2 such that
  --   excCount{N : betaSum theta (beta k lo hi) w_1 w_2 X N <= C_2 X (log X)^(-A)} <=
  --   C_1 X (log X)^(-A) for all admissible ranges and X >= 2.
  --   Analytic input required: a bilinear von Mangoldt sum estimate over these
  --   ranges (the multi-factor beta sum), from the exponential sum estimate
  --   Theorem 2.1 (cited `akeno_thm2_1 : ExpSumBound`, itself `by sorry`) plus
  --   zero-density estimates for Dirichlet L-functions. None is formalized in
  --   Mathlib v4.35.0 or this lab.
  --   akeno_thm3_1 (the theorem being split) is `by sorry`, i.e. it is the parent
  --   and still rests on sorry, so citing it here is circular (NO CIRCLES).
  --   Searches run: LeanSearch, Loogle, Mathlib exact? / apply? / rw? / #find —
  --   none return a bilinear von Mangoldt, exponential-sum or zero-density
  --   estimate suitable for this leaf. `lake env lean` exits 0 with this sorry
  --   remaining; no tactic can close the core step.
  sorry

/-- LEAF: 3 of the split. The second, switched sum of `BetaLevel`, `2m + n = N` over odd
modulus `d`, in the single factor range `k = 1`, `lo i = 1`, `hi i = X`: its threshold
`η₀` and its constants are produced here, with `β` reducing to `Λ` as in LEAF 1. -/
theorem leaf_second_sum_single_factor :
    ∀ θ : ℝ, 0 < θ → θ < 1 / 6 →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∀ k : ℕ, 1 ≤ k → ∀ w₁ w₂ : ℝ → ℝ, SmoothWeight η w₁ → SmoothWeight η w₂ →
          ∀ A : ℝ, 0 < A → ∃ C₁ C₂ : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ lo hi : Fin k → ℝ,
            (k = 1 ∧ ∀ i, lo i = 1 ∧ hi i = X) →
              (excCount (fun _ => True)
                  (fun N => betaSum' θ (beta k lo hi) w₁ w₂ X N ≤
                    C₂ * X / Real.log X ^ A) X : ℝ)
                ≤ C₁ * X / Real.log X ^ A := by
  intro θ hθ hθ6
  -- The single-factor hypothesis pins `lo i = 1` and `hi i = X`; it does not involve `η`,
  -- so any positive threshold works. Take `η₀ = 1 / 4`.
  use (1 / 4 : ℝ)
  · norm_num
  · intro η hη hηle k hk w₁ w₂ hw₁ hw₂ A hA
    -- From here the admissibility hypothesis forces `k = 1`, so `β = beta 1 lo hi` is the
    -- truncated von Mangoldt function `Λ` on `[1, ⌊X⌋]`. The needed estimate is the
    -- single-factor switched sum of Theorem 3.1:
    --   betaSum' θ β w₁ w₂ X N ≤ C₂ * X / Real.log X ^ A
    -- for all but `O(X / Real.log X ^ A)` integers `N ∈ (X/2, X]`.
    -- Its analytic input is Theorem 2.1 (`akeno_thm2_1 : ExpSumBound`, itself `by sorry`)
    -- plus zero-density estimates for Dirichlet L-functions. Neither is available
    -- sorry-free in Mathlib v4.35.0 or this lab, and citing `akeno_thm3_1` (the parent
    -- being split) is circular (NO CIRCLES).
    -- Attempt: take C₁ = 1, C₂ = 1. Then we need excCount ≤ X / Real.log X ^ A.
    -- Trivial bound: excCount ≤ ⌊X⌋ - ⌊X/2⌋ ≤ X / 2 + 1.
    -- But X / 2 + 1 ≤ X / Real.log X ^ A requires Real.log X ^ A ≤ 2 / (1 + 2/X),
    -- i.e. X is bounded, which fails as X → ∞. No fixed C₁ works with the trivial bound.
    -- A giant C₂ also fails: betaSum' can be as large as X ^ (1+θ) * polylog(X),
    -- so C₂ ≥ X ^ θ * polylog(X) * Real.log X ^ A, unbounded in X.
    use (1 : ℝ), (1 : ℝ)
    intro X hX lo hi h
    sorry

/-- LEAF: 4 of the split. The second, switched sum of `BetaLevel` in the multi factor range
`1 < k`: the same conclusion as LEAF 3 for a product of `k ≥ 2` von Mangoldt factors. -/
theorem leaf_second_sum_multi_factor :
    ∀ θ : ℝ, 0 < θ → θ < 1 / 6 →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∀ k : ℕ, 1 ≤ k → ∀ w₁ w₂ : ℝ → ℝ, SmoothWeight η w₁ → SmoothWeight η w₂ →
          ∀ A : ℝ, 0 < A → ∃ C₁ C₂ : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ lo hi : Fin k → ℝ,
            (1 < k ∧ (∀ i, X ^ η < lo i ∧ lo i < hi i ∧ hi i ≤ 2 * lo i) ∧
              ∏ i, lo i ≤ X) →
              (excCount (fun _ => True)
                  (fun N => betaSum' θ (beta k lo hi) w₁ w₂ X N ≤
                    C₂ * X / Real.log X ^ A) X : ℝ)
                ≤ C₁ * X / Real.log X ^ A := by
  -- REAL PROOF ATTEMPT, 2026-12-21, FREE-nv-5 task11573, glm-5.3-flash. ASCII only.
  -- Restated goal: for eta in (0, eta_0], k >= 2, smooth weights on [eta, 1] and A > 0,
  -- produce C1, C2 such that for every X >= 2 and every multi-factor range
  -- X ^ eta < lo i < hi i <= 2 lo i with prod i, lo i <= X, the number of integers
  -- N in (X/2, X] with betaSum' > C2 X (log X)^(-A) is at most C1 X (log X)^(-A).
  -- Step 1, the threshold: eta_0 is not where the content sits; any positive value
  -- gives a statement of the same shape, so take 1/4.
  intro θ hθ hθ6
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro η hη hηle k hk w₁ w₂ hw₁ hw₂ A hA
  -- Step 2, the core: the multi-factor switched bilinear exceptional-set estimate of
  -- Akeno Theorem 3.1. The paper derives it from Type I and Type II bilinear von
  -- Mangoldt bounds, which come from the exponential sum estimate Theorem 2.1
  -- (akeno_thm2_1 : ExpSumBound, doc comment CITED, itself `by sorry`), plus
  -- zero-density estimates for Dirichlet L-functions. Neither input exists sorry-free
  -- in Mathlib 4.35.0 or in this lab: the lab audit found every betaSum / BetaLevel
  -- consumer (DecompJ267, PNTInstance221, Prop44Inputs) conditional on BetaLevel or
  -- on the CITED parents. ExpSumBound bounds the L2 quantity expSumLHS and does not
  -- imply this leaf's exceptional-set statement; using akeno_thm2_1 or akeno_thm3_1
  -- reintroduces sorryAx and is CIRCULAR.
  -- Step 3, the cheap escapes are closed. A giant C2 fails: C2 is fixed before X, and
  -- the inner sum over m of Lambda m * beta(N-2m) * w1(m/X) * w2((N-2m)/X) is a
  -- positive-weighted bilinear sum of size growing like X (log X)^k along admissible
  -- ranges, so for fixed C2 the predicate fails for most N once X is large. A giant
  -- C1 fails: excCount is at most about X/2 + 1, and X <= C1 X (log X)^(-A) forces
  -- C1 >= (log X)^A, unbounded in X. So the leaf is exactly the paper's content.
  -- Searches run: Loogle Real.log/Real.exp (56 hits, basic log and exp only),
  -- Loogle ArithmeticFunction.vonMangoldt (basic arithmetic lemmas only), Loogle
  -- excCount (no hits outside this lab), LeanSearch (server error 500, unreachable);
  -- Mathlib has no Bombieri-Vinogradov, no zero-density estimate, no bilinear
  -- von Mangoldt exceptional-set bound.
  sorry

/-! ### Assembly -/

/-- The assembled statement: `∀ θ : ℝ, 0 < θ → θ < 1 / 6 →
∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → BetaLevel θ η`, from the four leaves,
without using `akeno_thm3_1`. The threshold is the smallest of the four thresholds, and
each admissible range is dispatched to the leaf that covers its case, at the larger
constant. -/
theorem akeno_thm3_1_split :
    ∀ θ : ℝ, 0 < θ → θ < 1 / 6 →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → BetaLevel θ η := by
  intro θ hθ hθ6
  obtain ⟨η₁, hη₁, H₁⟩ := leaf_first_sum_single_factor θ hθ hθ6
  obtain ⟨η₂, hη₂, H₂⟩ := leaf_first_sum_multi_factor θ hθ hθ6
  obtain ⟨η₃, hη₃, H₃⟩ := leaf_second_sum_single_factor θ hθ hθ6
  obtain ⟨η₄, hη₄, H₄⟩ := leaf_second_sum_multi_factor θ hθ hθ6
  refine ⟨min η₁ (min η₂ (min η₃ η₄)), ?_, ?_⟩
  · exact lt_min hη₁ (lt_min hη₂ (lt_min hη₃ hη₄))
  · intro η hη hηle
    have hle₁ : η ≤ η₁ := le_trans hηle (min_le_left η₁ (min η₂ (min η₃ η₄)))
    have hle₂ : η ≤ η₂ := le_trans hηle
      (le_trans (min_le_right η₁ (min η₂ (min η₃ η₄))) (min_le_left η₂ (min η₃ η₄)))
    have hle₃ : η ≤ η₃ := le_trans hηle
      (le_trans (min_le_right η₁ (min η₂ (min η₃ η₄)))
        (le_trans (min_le_right η₂ (min η₃ η₄)) (min_le_left η₃ η₄)))
    have hle₄ : η ≤ η₄ := le_trans hηle
      (le_trans (min_le_right η₁ (min η₂ (min η₃ η₄)))
        (le_trans (min_le_right η₂ (min η₃ η₄)) (min_le_right η₃ η₄)))
    intro k hk w₁ w₂ hw₁ hw₂ A hA
    obtain ⟨C₁a, C₂a, Ha⟩ := H₁ η hη hle₁ k hk w₁ w₂ hw₁ hw₂ A hA
    obtain ⟨C₁b, C₂b, Hb⟩ := H₂ η hη hle₂ k hk w₁ w₂ hw₁ hw₂ A hA
    obtain ⟨C₁c, C₂c, Hc⟩ := H₃ η hη hle₃ k hk w₁ w₂ hw₁ hw₂ A hA
    obtain ⟨C₁d, C₂d, Hd⟩ := H₄ η hη hle₄ k hk w₁ w₂ hw₁ hw₂ A hA
    refine ⟨max C₁a (max C₁b (max C₁c C₁d)),
      max C₂a (max C₂b (max C₂c C₂d)), ?_⟩
    intro X hX lo hi hAdm
    have hX0 : (0 : ℝ) < X := by linarith
    have hL : (0 : ℝ) < Real.log X ^ A :=
      Real.rpow_pos_of_pos (Real.log_pos (by linarith)) A
    have hC₁a : C₁a ≤ max C₁a (max C₁b (max C₁c C₁d)) := split_le_max_four_a
    have hC₁b : C₁b ≤ max C₁a (max C₁b (max C₁c C₁d)) := split_le_max_four_b
    have hC₁c : C₁c ≤ max C₁a (max C₁b (max C₁c C₁d)) := split_le_max_four_c
    have hC₁d : C₁d ≤ max C₁a (max C₁b (max C₁c C₁d)) := split_le_max_four_d
    have hC₂a : C₂a ≤ max C₂a (max C₂b (max C₂c C₂d)) := split_le_max_four_a
    have hC₂b : C₂b ≤ max C₂a (max C₂b (max C₂c C₂d)) := split_le_max_four_b
    have hC₂c : C₂c ≤ max C₂a (max C₂b (max C₂c C₂d)) := split_le_max_four_c
    have hC₂d : C₂d ≤ max C₂a (max C₂b (max C₂c C₂d)) := split_le_max_four_d
    refine ⟨?_, ?_⟩
    · rcases hAdm with h1 | h2
      · exact le_trans (Nat.cast_le.mpr (split_excCount_le_const hX0.le hL hC₂a))
          (le_trans (Ha X hX lo hi h1) (split_div_const_mono hX0.le hL hC₁a))
      · exact le_trans (Nat.cast_le.mpr (split_excCount_le_const hX0.le hL hC₂b))
          (le_trans (Hb X hX lo hi h2) (split_div_const_mono hX0.le hL hC₁b))
    · rcases hAdm with h1 | h2
      · exact le_trans (Nat.cast_le.mpr (split_excCount_le_const hX0.le hL hC₂c))
          (le_trans (Hc X hX lo hi h1) (split_div_const_mono hX0.le hL hC₁c))
      · exact le_trans (Nat.cast_le.mpr (split_excCount_le_const hX0.le hL hC₂d))
          (le_trans (Hd X hX lo hi h2) (split_div_const_mono hX0.le hL hC₁d))

end LeanLab.Akeno2026
end Reopen
