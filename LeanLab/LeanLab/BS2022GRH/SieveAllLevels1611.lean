/- AI wrote this Lean code for CODEX task883. Goldbach is open.
The original entry point for the fixed level sieve reduction, unit U-1611. -/
import LeanLab.BS2022GRH.SPLIT_fixedKappa_of_allLevels

namespace LeanLab.BS2022GRH.SieveAllLevels1611

/-- **The fixed endpoint reduction** uses Mertens on prime intervals and a lifted prime system. U-1611 read the hand proof line by line
and AGREES, with three repairs of U-1605: g > 0, strict D, Q below z. Hand proof:
Let p₁ > ... > p_k be the sifting primes outside Q, W_i = ∏_{j ≤ i} (1 - g(p_j))⁻¹, C = (1 + εF) log z.
1. Display (2) at u = p_i gives log p_i ≤ C/W_i, `position_of_fixed`.
2. For large M let B_i be the primes, not used in step 3, with log p' in M[C/W_i, C/W_{i-1}); nonempty as
   g(p_i) > 0. Put g'(p') = c_i/p' with c_i chosen so that ∏_{B_i}(1 - g') = 1 - g(p_i); Mertens gives
   c_i → 1. Numbers: reduction_check.py Part B.
3. Each q ∈ Q goes to a new prime q' ≥ q^M with q' ≤ q^M(1 + o(1)), g'(q') = g(q), q' < z' = exp(MC).
4. Send each n to n', the product of q' for q | n and of a subset T_i of B_i for p_i | n, T_i drawn from
   independent Bernoulli g' conditioned nonempty. Let a' be the image mass.
5. Then S' = S, X' = X, and r'(d') = c(T) r(d) for d' with image d, c(T) = ∏_i ∏_{p' ∈ T_i} g'(p')/g(p_i),
   and Σ_T c(T) ≤ κ(d) for every M, `block_kappa_le`. Exact check: reduction_check.py Part A.
6. Each prime of T_i is ≥ p_i^M, so d' ≥ d^M, `size_lift`. With D' = (D(1 - δ))^M, d' < Q'D' forces d < QD.
7. The new system satisfies `AllLevelsPremise` with ε for M large, since it is all primes of a range at
   density near 1/p'. Levels below the least new prime reduce to it, as the product is then empty.
8. `LinearSieveAllLevels` at z', D' gives the bound at s_M = log D'/log z' → s/(1+εF), and F, f, h are
   continuous there, so M → ∞, δ → 0 finishes. Strict D gives D' ≥ z', z'². -/
theorem fixedKappa_of_allLevels {εF ε C₁ C₂ : ℝ} (h : LinearSieveAllLevels ε C₁ C₂) :
    LinearSieveFixedKappa εF ε C₁ C₂ := by
  exact fixedKappa_of_allLevels_split h

#print axioms LeanLab.BS2022GRH.SieveAllLevels1611.fixedKappa_of_allLevels

end LeanLab.BS2022GRH.SieveAllLevels1611
