import LeanLab.ChenDoubleSieve.Decomp349PrimeRiemann2

/-!
Helpers drafted on the branch free-nv-glm4/task3362 for the open LEAF `prc_closed_riemann`
of `LeanLab/ChenDoubleSieve/Decomp349PrimeRiemann2.lean`, Wu 2004 arXiv 0705.1652 page 39
equation 10.5. The branch had put them inside that existing file, where a new sorry is not
allowed, so the Open Math OS repair moves them here, statements unchanged, each on a theorem
whose doc comment starts LEAF. Nothing in the tree uses them yet: main's own route to
`prc_closed_riemann` is a different decomposition, through the private `prc_pv_*` helpers
already in that file.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.PrimeRiemannCore

/-! Lower bound on lo, outer Riemann sum, G continuity, and iterated sum factorization. -/

/-- LEAF: Wu 2004 page 39 equation 10.5, the compactness step of the closed region Riemann sum: a continuous positive function on the closed interval a to b has a positive uniform lower bound delta. Class EASY. -/
theorem prc_exists_delta {a b : ℝ} {lo : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlo : ContinuousOn lo (Icc a b)) (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) :
    ∃ δ, 0 < δ ∧ ∀ t ∈ Icc a b, δ ≤ lo t := by
  sorry

/-- LEAF: Wu 2004 page 39 equation 10.5, the outer one dimensional Riemann sum of the closed region step: for H continuous on a to b, the sum over primes p of H of t p over p tends to the integral of H t over t from a to b, given the Mertens interval limit. Class HARD. -/
theorem prc_outer_riemann {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (H : ℝ → ℝ) (hH : ContinuousOn H (Icc a b))
    (hM : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' ≤ 1 →
      Tendsto (fun N : ℕ => prcMertens a' b' N) atTop (𝓝 (log b' - log a'))) :
    Tendsto (fun N : ℕ => ∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧
        log (p : ℝ) / log N ∈ Icc a b), H (log (p : ℝ) / log N) / (p : ℝ)) atTop
      (𝓝 (∫ t in a..b, H t / t)) := by
  sorry

/-- LEAF: Wu 2004 page 39 equation 10.5, the uniform continuity step of the closed region Riemann sum: G of t equal the integral of g of t and u over u over t times u from lo t to hi t is continuous on a to b. Class MEDIUM. -/
theorem prc_G_continuous {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)}) :
    ContinuousOn (fun t : ℝ => ∫ u in lo t..hi t, g (t, u) / (t * u)) (Icc a b) := by
  sorry

/-- LEAF: Wu 2004 page 39 equation 10.5, the summation rearrangement of the closed region step: the double sum over the closed region set of g of t and u over p q equals the iterated sum over p in the band and then q in the inner band. Class MEDIUM. -/
theorem prc_sum_iter {a b : ℝ} {lo hi : ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hlo : ContinuousOn lo (Icc a b)) (hhi : ContinuousOn hi (Icc a b))
    (hlo0 : ∀ t ∈ Icc a b, 0 < lo t) (hlohi : ∀ t ∈ Icc a b, lo t ≤ hi t)
    (hhi1 : ∀ t ∈ Icc a b, hi t ≤ 1)
    (hg : ContinuousOn g {x : ℝ × ℝ | x.1 ∈ Icc a b ∧ x.2 ∈ Icc (lo x.1) (hi x.1)})
    (N : ℕ) (hN : 2 ≤ N) :
    ∑ q ∈ prcClosed a b lo hi N, g (log (q.1 : ℝ) / log N, log (q.2 : ℝ) / log N) /
      ((q.1 : ℝ) * q.2)
    = ∑ p ∈ (Finset.range (N + 1)).filter
      (fun p : ℕ => p.Prime ∧ log (p : ℝ) / log N ∈ Icc a b),
      (1 / (p : ℝ)) * (∑ q ∈ (Finset.range (N + 1)).filter
        (fun q : ℕ => q.Prime ∧ log (q : ℝ) / log N ∈ Icc (lo (log (p : ℝ) / log N)) (hi (log (p : ℝ) / log N))),
        g (log (p : ℝ) / log N, log (q : ℝ) / log N) / (q : ℝ)) := by
  sorry

end LeanLab.ChenDoubleSieve.PrimeRiemannCore
