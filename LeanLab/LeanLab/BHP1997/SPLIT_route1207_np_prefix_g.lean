/-
Split of `route1207_np_prefix_g` of
LeanLab.BHP1997.Route1207UpslackNonprincipalPrefix into three leaves.

The sealed statement is unchanged and is not used here. It asks, for
`0 < ε ≤ 10^(-8)` and `A > 0`, for a constant `C` such that for `x ≥ C`,
every modulus `q` with `1 ≤ q ≤ (log x)^A`, every non-principal character `χ`
modulo `q` and every `t ≤ 2 x^(11/20+ε)`, the twisted prefix sum over the
right interval of `upperG ε (x^(11/20+ε))` is at most
`C x^(11/20+ε) (log x)^(-A)`.

The split follows the Buchstab expansion of the sifted indicator `upperRough`
and the Siegel-Walfisz route named in the comments of the source file:

* Leaf 1, `leaf_route1207_g_buchstab_reindex`, is the exact reindexing
  identity. It expands `upperG` by the Buchstab step at the level
  `z = Y^c1`, writing the twisted sum over `z`-rough integers as the
  untwisted-character sum over the truncated right interval minus a double
  sum over primes `p < z` and `p`-rough cofactors `n` with `p * n` in the
  truncated right interval. The character value factors as `χ p * χ n`.
  It is an identity, strictly easier than the target estimate.

* Leaf 2, `leaf_route1207_g_full_char_sum`, bounds the character sum over the
  full truncated right interval, with no sifting weight, by `2 q`. This is
  the elementary complete-period bound for a non-principal character. It is
  strictly easier than the target: the right side is `O(q) = O((log x)^A)`,
  far below the target scale.

* Leaf 3, `leaf_route1207_g_buchstab_sieve`, is the analytic Siegel-Walfisz
  estimate for the sifted double sum over primes `p < z` and `p`-rough
  cofactors `n`. It is bounded by `C Y (log x)^(-A)` uniformly in the
  modulus, non-principal character and truncation.

The assembly `route1207_np_prefix_g_split` has the statement of the sealed
lemma verbatim. It rewrites the target sum by leaf 1, bounds the resulting
difference by the triangle inequality, applies leaf 2 to the full character
sum and leaf 3 to the sifted double sum, and absorbs the `2 q` term into
`C Y (log x)^(-A)` using the elementary growth fact that every power of
`log x` is eventually below `x^(11/20+ε)`.

Degenerate cases were checked: at `x = 0` and `x < 1` the assembly is outside
the range `x ≥ C` with `C ≥ 4`; at `t = 0` or `t < 0` the interval filters and
the box `Icc 1 ⌊t⌋₊` are empty; at `n = 0` the box excludes zero; at `p = 0`
or `p = 1` the prime hypothesis excludes the term; denominators are positive
because `p` is prime; and `Real.log x ^ (-A)` is nonnegative on `x ≥ 1`.
All three leaves remain OPEN. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1207UpslackNonprincipalPrefix

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: step 1 of the split, the exact Buchstab reindexing identity. The
twisted prefix sum over `m` in the truncated right interval of `upperG` is
rewritten using the Buchstab step for the sifted indicator `upperRough` at
level `z = (x ^ (11 / 20 + ε)) ^ upperC1 ε`: it equals the character sum over
the full truncated right interval minus a double sum over primes `p < z` and
`p`-rough cofactors `n` with `p * n` in the truncated right interval, and the
character value factors as `χ p * χ n`. This is an identity, strictly easier
than the target estimate. -/
theorem leaf_route1207_g_buchstab_reindex
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {x t : ℝ} (hx : 1 ≤ x) :
    ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)
      = ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((1 : ℝ) : ℂ) * χ (m : ZMod q) -
        ∑ p ∈ (Finset.Icc 1 ⌊(x ^ (11 / 20 + ε)) ^ upperC1 ε⌋₊).filter
              (fun p : ℕ => p.Prime ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
            χ (p : ZMod q) *
              ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter
                    (fun n : ℕ => p * n ∈
                      (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)),
                ((upperRough n (p : ℝ) : ℝ) : ℂ) * χ (n : ZMod q) := by
  sorry

/-- LEAF: step 2 of the split, the elementary non-principal character sum
bound. The sum of `χ` over any truncated right interval is at most `2 q` in
norm, since complete periods sum to zero and each partial period has at most
`q` terms of modulus at most one. This is an estimate with no sifting weight
and no logarithmic saving, strictly easier than the target. -/
theorem leaf_route1207_g_full_char_sum
    {ε : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q) (hq : 1 ≤ q) (hχ : χ ≠ 1)
    (x t : ℝ) :
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((1 : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ 2 * (q : ℝ) := by
  sorry

/-- LEAF: step 3 of the split, the analytic Siegel-Walfisz estimate for the
sifted double sum. For primes `p < z` and `p`-rough cofactors `n` with
`p * n` in the truncated right interval, the twisted double sum is at most
`C x ^ (11 / 20 + ε) (log x) ^ (-A)` uniformly in the modulus, non-principal
character and truncation. This is the Buchstab-expanded sifted indicator
estimate, strictly easier than the single-sum target. -/
theorem leaf_route1207_g_buchstab_sieve
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.Icc 1 ⌊(x ^ (11 / 20 + ε)) ^ upperC1 ε⌋₊).filter
              (fun p : ℕ => p.Prime ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
            χ (p : ZMod q) *
              ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter
                    (fun n : ℕ => p * n ∈
                      (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)),
                ((upperRough n (p : ℝ) : ℝ) : ℂ) * χ (n : ZMod q)‖
          ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- A power of `Real.log x` is eventually below `x ^ (11 / 20 + ε)`; used in
the assembly to absorb the elementary `2 q` term. -/
private lemma exists_log_pow_two_mul_le_rpow {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      Real.log x ^ (2 * A) ≤ x ^ (11 / 20 + ε) := by
  have hb : 0 < (11 : ℝ) / 20 + ε := by linarith
  have h := (isLittleO_log_rpow_rpow_atTop (2 * A) hb).bound (by norm_num : (0 : ℝ) < 1)
  rw [Filter.eventually_atTop] at h
  obtain ⟨X, hX⟩ := h
  refine ⟨max X 2, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have h1 := hX x (le_trans (le_max_left _ _) hx)
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hlogx (2 * A)),
    abs_of_pos (Real.rpow_pos_of_pos hxpos (11 / 20 + ε))] at h1
  linarith

/-- Assembly of the three leaves: the statement of `route1207_np_prefix_g`
verbatim, proved from the Buchstab reindexing identity, the elementary
non-principal character sum bound and the sifted Siegel-Walfisz estimate. -/
theorem route1207_np_prefix_g_split
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C1, _, hsieve⟩ := leaf_route1207_g_buchstab_sieve hε hε8 hA
  obtain ⟨X0, hX0⟩ := exists_log_pow_two_mul_le_rpow hε A
  refine ⟨max (max (C1 + 2) 4) X0, ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxC1 : C1 ≤ x := by
    have h1 : C1 + 2 ≤ max (C1 + 2) 4 := le_max_left _ _
    have h2 : max (C1 + 2) 4 ≤ max (max (C1 + 2) 4) X0 := le_max_left _ _
    have h3 : max (max (C1 + 2) 4) X0 ≤ x := hx
    linarith
  have hxX0 : X0 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hLnonneg : 0 ≤ Real.log x := le_of_lt hLpos
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hLnonneg (-A)
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hL2A : Real.log x ^ (2 * A) ≤ x ^ (11 / 20 + ε) := hX0 x hxX0
  rw [leaf_route1207_g_buchstab_reindex hε hε8 χ hx1]
  have hfull := leaf_route1207_g_full_char_sum (ε := ε) χ hq hχ x t
  have hsieve' := hsieve x hxC1 q hq hqx χ hχ t ht
  have hLA1 : Real.log x ^ A * Real.log x ^ (-A) = 1 := by
    rw [← Real.rpow_add hLpos, add_neg_cancel, Real.rpow_zero]
  have hstep : Real.log x ^ A ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hm := mul_le_mul_of_nonneg_right hL2A hLA
    rw [show 2 * A = A + A by ring, Real.rpow_add hLpos] at hm
    calc Real.log x ^ A
        = Real.log x ^ A * (Real.log x ^ A * Real.log x ^ (-A)) := by rw [hLA1, mul_one]
      _ = (Real.log x ^ A * Real.log x ^ A) * Real.log x ^ (-A) := by ring
      _ ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hm
  have h2q : 2 * (q : ℝ) ≤ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hq' : 2 * (q : ℝ) ≤ 2 * Real.log x ^ A := by linarith
    linarith
  have hCge : C1 + 2 ≤ max (max (C1 + 2) 4) X0 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hYL : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := mul_nonneg hY0 hLA
  calc ‖(∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((1 : ℝ) : ℂ) * χ (m : ZMod q)) -
        (∑ p ∈ (Finset.Icc 1 ⌊(x ^ (11 / 20 + ε)) ^ upperC1 ε⌋₊).filter
              (fun p : ℕ => p.Prime ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
            χ (p : ZMod q) *
              ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter
                    (fun n : ℕ => p * n ∈
                      (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)),
                ((upperRough n (p : ℝ) : ℝ) : ℂ) * χ (n : ZMod q))‖
      ≤ ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((1 : ℝ) : ℂ) * χ (m : ZMod q)‖ +
        ‖∑ p ∈ (Finset.Icc 1 ⌊(x ^ (11 / 20 + ε)) ^ upperC1 ε⌋₊).filter
              (fun p : ℕ => p.Prime ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
            χ (p : ZMod q) *
              ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter
                    (fun n : ℕ => p * n ∈
                      (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)),
                ((upperRough n (p : ℝ) : ℝ) : ℂ) * χ (n : ZMod q)‖ := norm_sub_le _ _
    _ ≤ 2 * (q : ℝ) + C1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
        add_le_add hfull hsieve'
    _ ≤ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
          C1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by linarith
    _ = (C1 + 2) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
    _ ≤ max (max (C1 + 2) 4) X0 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        calc (C1 + 2) * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
            = (C1 + 2) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
          _ ≤ max (max (C1 + 2) 4) X0 * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
              mul_le_mul_of_nonneg_right hCge hYL
          _ = max (max (C1 + 2) 4) X0 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.DecompC165d
