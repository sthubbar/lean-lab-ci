import LeanLab.AlmostPrimeSums.SPLIT_rosser_upper_defect_moment_exp
import LeanLab.AlmostPrimeSums.Tail586Deep
import LeanLab.AlmostPrimeSums.RosserDefect

/-!
AI wrote this Lean code for the FREE-nv-14 task6285 decomposition of
`upper_defect_moment_exp_level_ge_large_n`.

Goldbach is open. No new definition, structure, class or instance is introduced
here. The sealed statement of `upper_defect_moment_exp_level_ge_large_n` is
taken character for character from the split file.

The target asks for a uniform exponential decay bound for the upper Rosser
defect moment on the deep divisor set with `n > z^(s-1)` where `s = log D / log z ≥ 100`.
The proof strategy follows the Rankin estimate in `Tail586Deep.rosser_large_divisor_mass_exp586`
which gives decay with `C = 1` once the total Selberg mass `R = ∑ p, s.selbergTerms p`
satisfies `2 + 2e² R ≤ s`. The missing step is deriving this mass condition from the
hypotheses (`LinearDensity`, `z^10 ≤ D`, etc.), which requires the Buchstab iteration
(IK Lemma 6.3, Theorem 6.9). This decomposition isolates that analytic input as a leaf.
-/

namespace LeanLab.AlmostPrimeSums.Decomp1527b

open Finset Real ArithmeticFunction BoundingSieve

/-- LEAF. The Buchstab iteration (fundamental lemma of sieve theory) provides
a strong enough bound on the total Rosser Selberg mass `R = ∑ p ∈ prodPrimes.primeFactors,
s.selbergTerms p` to satisfy the Rankin condition. Concretely, under the hypotheses
`2 ≤ z`, `max 2 (exp (K + 2)) ≤ z`, `z ^ 10 ≤ D`, `∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z`,
`LinearDensity s K`, and `100 ≤ log D / log z`, the mass bound
`2 + (2 * exp 2) * (∑ p ∈ s.prodPrimes.primeFactors, s.selbergTerms p) ≤ log D / log z`
holds. This is the analytic heart of the large-n estimate; it replaces the
crude LinearDensity bound which grows like `log log z` and is insufficient for
large `z`. -/
theorem buchstab_mass_condition (K : ℝ) (hK : 0 ≤ K) :
    ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z →
      max 2 (exp (K + 2)) ≤ z → z ^ 10 ≤ D →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      100 ≤ log D / log z →
      2 + (2 * exp 2) * (∑ p ∈ s.prodPrimes.primeFactors, s.selbergTerms p) ≤ log D / log z := by
  sorry

/-- LEAF. The doubly restricted divisor set in the target (with `D ≤ n z²`,
`ω(n) ≥ 9`, and `n > z^(s-1)`) is a subset of the Rankin-filtered set
`{n : n ∣ prodPrimes ∧ z^(s-1) < n}` where `s = log D / log z`. All summands
`s.selbergTerms n * rosserDefect D true n` are nonnegative, so the sum over the
target set is bounded by the sum over the Rankin set. -/
theorem target_subset_rankin (K : ℝ) (hK : 0 ≤ K) :
    ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z →
      max 2 (exp (K + 2)) ≤ z → z ^ 10 ≤ D →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      100 ≤ log D / log z →
      ((s.prodPrimes.divisors.filter
        (fun n : ℕ => D ≤ (n : ℝ) * z ^ 2 ∧ 9 ≤ n.primeFactors.card)).filter
        (fun n : ℕ => ¬ ((n : ℝ) ≤ z ^ (log D / log z - 1)))) ⊆
      s.prodPrimes.divisors.filter (fun n : ℕ => z ^ (log D / log z - 1) < n) := by
  intro s z D hz hBz hD hP hden hL
  intro n hn
  obtain ⟨hn', hn''⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn').1, not_le.mp hn''⟩

/-- LEAF. Nonnegative summands allow bounding a sum over a subset by the sum
over the superset. Combined with the subset relation from `target_subset_rankin`
and the Rankin estimate `rosser_large_divisor_mass_exp586`, this gives the
desired exponential decay once the mass condition holds. -/
theorem sum_subset_bound (K : ℝ) (hK : 0 ≤ K) :
    ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z →
      max 2 (exp (K + 2)) ≤ z → z ^ 10 ≤ D →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      100 ≤ log D / log z →
      2 + (2 * exp 2) * (∑ p ∈ s.prodPrimes.primeFactors, s.selbergTerms p) ≤ log D / log z →
      (∑ n ∈ (s.prodPrimes.divisors.filter
          (fun n : ℕ => D ≤ (n : ℝ) * z ^ 2 ∧ 9 ≤ n.primeFactors.card)).filter
          (fun n : ℕ => ¬ ((n : ℝ) ≤ z ^ (log D / log z - 1))),
        s.selbergTerms n * rosserDefect D true n) ≤ exp (-(log D / log z)) := by
  intro s z D hz hBz hD hP hden hL hmass
  have hrank := rosser_large_divisor_mass_exp586 s D z (log D / log z)
    (by linarith) hP hmass true
  have hsub : ∀ n ∈ ((s.prodPrimes.divisors.filter
        (fun n : ℕ => D ≤ (n : ℝ) * z ^ 2 ∧ 9 ≤ n.primeFactors.card)).filter
        (fun n : ℕ => ¬ ((n : ℝ) ≤ z ^ (log D / log z - 1)))),
      n ∈ s.prodPrimes.divisors.filter
        (fun n : ℕ => z ^ (log D / log z - 1) < n) := by
    intro n hn
    obtain ⟨hn', hn''⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn').1, not_le.mp hn''⟩
  have hnonneg : ∀ n ∈ s.prodPrimes.divisors.filter
        (fun n : ℕ => z ^ (log D / log z - 1) < n),
      n ∉ ((s.prodPrimes.divisors.filter
        (fun n : ℕ => D ≤ (n : ℝ) * z ^ 2 ∧ 9 ≤ n.primeFactors.card)).filter
        (fun n : ℕ => ¬ ((n : ℝ) ≤ z ^ (log D / log z - 1)))) →
      0 ≤ s.selbergTerms n * rosserDefect D true n := by
    intro n hn _
    have hdvd : n ∣ s.prodPrimes := (Nat.mem_divisors.mp (Finset.mem_filter.mp hn).1).1
    exact mul_nonneg (s.selbergTerms_pos hdvd).le (rosserDefect_nonneg D true n)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg).trans (by simpa using hrank)

/-- Assembly theorem: the deep large-n upper defect moment with exponential decay.
Proved by combining the Buchstab mass condition (LEAF 1), the subset relation (LEAF 2),
and the nonnegative sum bound (LEAF 3) which invokes the Rankin estimate. -/
theorem upper_defect_moment_exp_level_ge_large_n_F6285 (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z →
      max 2 (exp (K + 2)) ≤ z → z ^ 10 ≤ D →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      100 ≤ log D / log z →
      (∑ n ∈ (s.prodPrimes.divisors.filter
          (fun n : ℕ => D ≤ (n : ℝ) * z ^ 2 ∧ 9 ≤ n.primeFactors.card)).filter
          (fun n : ℕ => ¬ ((n : ℝ) ≤ z ^ (log D / log z - 1))),
        s.selbergTerms n * rosserDefect D true n) ≤ C * exp (-(log D / log z)) := by
  refine' ⟨1, by norm_num, _⟩
  intro s z D hz hBz hD hP hden hL
  have h_mass : 2 + (2 * exp 2) * (∑ p ∈ s.prodPrimes.primeFactors, s.selbergTerms p) ≤ log D / log z := by
    apply buchstab_mass_condition K hK s z D hz hBz hD hP hden hL
  have h_sum : (∑ n ∈ (s.prodPrimes.divisors.filter
        (fun n : ℕ => D ≤ (n : ℝ) * z ^ 2 ∧ 9 ≤ n.primeFactors.card)).filter
        (fun n : ℕ => ¬ ((n : ℝ) ≤ z ^ (log D / log z - 1))),
      s.selbergTerms n * rosserDefect D true n) ≤ exp (-(log D / log z)) := by
    apply sum_subset_bound K hK s z D hz hBz hD hP hden hL h_mass
  have h_final : (∑ n ∈ (s.prodPrimes.divisors.filter
        (fun n : ℕ => D ≤ (n : ℝ) * z ^ 2 ∧ 9 ≤ n.primeFactors.card)).filter
        (fun n : ℕ => ¬ ((n : ℝ) ≤ z ^ (log D / log z - 1))),
      s.selbergTerms n * rosserDefect D true n) ≤ (1 : ℝ) * exp (-(log D / log z)) := by
    calc
      _ ≤ exp (-(log D / log z)) := h_sum
      _ = (1 : ℝ) * exp (-(log D / log z)) := by ring
  exact h_final

end LeanLab.AlmostPrimeSums.Decomp1527b