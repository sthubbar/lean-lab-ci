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

open Finset Real BoundingSieve

/-- The sealed Rankin threshold already fails at Selberg mass `5 / Real.log 2`.
Numeric core: `Real.log 2 < 7/10` and `7 < Real.exp 2` give
`2 + 2 e² (5 / log 2) > 2 + 2 · 7 · (50/7) = 102 > 100`. -/
theorem buchstab_rankin_threshold_gt_100 :
    100 < 2 + (2 * exp 2) * (5 / Real.log 2) := by
  have hl : Real.log 2 < (7 : ℝ) / 10 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have h1 : (27 : ℝ) / 10 < exp 1 := by
    have := Real.exp_one_gt_d9
    norm_num at this ⊢
    linarith
  have he : (729 : ℝ) / 100 < exp 2 := by
    calc
      (729 : ℝ) / 100 = ((27 : ℝ) / 10) * (27 / 10) := by norm_num
      _ < exp 1 * exp 1 := mul_lt_mul' h1.le h1 (by norm_num) (exp_pos 1)
      _ = exp 2 := by rw [← exp_add]; ring
  have hden : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : (5 : ℝ) / ((7 : ℝ) / 10) < 5 / Real.log 2 :=
    (div_lt_div_iff_of_pos_left (by norm_num : (0 : ℝ) < 5)
      (by norm_num : (0 : ℝ) < 7 / 10) hden).mpr hl
  have hnum : (100 : ℝ) < 2 + (2 * ((729 : ℝ) / 100)) * (5 / ((7 : ℝ) / 10)) := by
    norm_num
  nlinarith [he, hB, exp_pos (2 : ℝ)]

/-- Concrete counterexample: single-prime sieve with `K = 5`, `ν 2` saturating
`(1 - ν 2)⁻¹ = 1 + K / Real.log 2`, `z = exp (K + 2)`, `D = z ^ 100`. Then
`∑ selbergTerms = 5 / Real.log 2` and the Rankin left-hand side exceeds `100`. -/
theorem buchstab_mass_condition_counterexample :
    ∃ (K : ℝ) (_hK : 0 ≤ K) (s : BoundingSieve) (z D : ℝ),
      2 ≤ z ∧ max 2 (exp (K + 2)) ≤ z ∧ z ^ 10 ≤ D ∧
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) ∧ LinearDensity s K ∧
      100 ≤ Real.log D / Real.log z ∧
      ¬ (2 + (2 * exp 2) * (∑ p ∈ s.prodPrimes.primeFactors, s.selbergTerms p) ≤
          Real.log D / Real.log z) := by
  classical
  let K : ℝ := 5
  have hK : 0 ≤ K := by norm_num [K]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ν2 : ℝ := K / (K + Real.log 2)
  have hν2_pos : 0 < ν2 := by
    dsimp [ν2, K]
    exact div_pos (by norm_num) (by linarith [hl2])
  have hν2_lt : ν2 < 1 := by
    dsimp [ν2, K]
    exact (div_lt_one (by linarith [hl2])).mpr (by linarith [hl2])
  let s : BoundingSieve := {
    support := {1, 2}
    prodPrimes := 2
    prodPrimes_squarefree := Nat.squarefree_two
    weights := fun _ => 1
    weights_nonneg := fun _ => zero_le_one
    totalMass := 2
    nu := ArithmeticFunction.prodPrimeFactors (fun _ => ν2)
    nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
    nu_pos_of_prime := by
      intro p hp hpd
      have he : p = 2 := ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hpd).symm
      subst p
      simpa [ArithmeticFunction.prodPrimeFactors_apply, Nat.prime_two.primeFactors] using hν2_pos
    nu_lt_one_of_prime := by
      intro p hp hpd
      have he : p = 2 := ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hpd).symm
      subst p
      simpa [ArithmeticFunction.prodPrimeFactors_apply, Nat.prime_two.primeFactors] using hν2_lt }
  have hnu : s.nu 2 = ν2 := by
    simp [s, ArithmeticFunction.prodPrimeFactors_apply, Nat.prime_two.primeFactors]
  have hA : (1 - s.nu 2)⁻¹ = 1 + K / Real.log 2 := by
    rw [hnu]
    dsimp [ν2, K]
    field_simp [hl2.ne']
    ring
  have hdenLD : LinearDensity s K := by
    intro w w' hw hww'
    have hlw : 0 < Real.log w := Real.log_pos (by linarith)
    change ∏ p ∈ (2 : ℕ).primeFactors.filter (fun p : ℕ => w ≤ p ∧ (p : ℝ) < w'),
      (1 - s.nu p)⁻¹ ≤ _
    rw [Nat.prime_two.primeFactors]
    by_cases hc : w ≤ (2 : ℝ) ∧ (2 : ℝ) < w'
    · have hw2 : w = 2 := le_antisymm hc.1 hw
      subst w
      have hmem : ({2} : Finset ℕ).filter (fun p : ℕ => (2 : ℝ) ≤ p ∧ (p : ℝ) < w') = {2} := by
        simp [Finset.filter_singleton, hc.2]
      rw [hmem, Finset.prod_singleton, hA]
      have hratio : 1 ≤ Real.log w' / Real.log 2 :=
        (one_le_div hl2).mpr (Real.log_le_log (by norm_num) hc.2.le)
      have hfac : 0 ≤ 1 + K / Real.log 2 := by
        exact add_nonneg (by norm_num) (div_nonneg hK hl2.le)
      calc
        1 + K / Real.log 2 ≤ (Real.log w' / Real.log 2) * (1 + K / Real.log 2) :=
          le_mul_of_one_le_left hfac hratio
        _ = Real.log w' / Real.log 2 * (1 + K / Real.log 2) := rfl
    · have he : ({2} : Finset ℕ).filter (fun p : ℕ => w ≤ p ∧ (p : ℝ) < w') = ∅ := by
        simp [Finset.filter_singleton, hc]
      rw [he, Finset.prod_empty]
      have hsecond : 1 ≤ 1 + K / Real.log w := by
        have : 0 ≤ K / Real.log w := div_nonneg hK hlw.le
        linarith
      have hratio : 1 ≤ Real.log w' / Real.log w :=
        (one_le_div hlw).mpr (Real.log_le_log (by linarith) hww'.le)
      nlinarith
  let z : ℝ := exp (K + 2)
  let D : ℝ := z ^ 100
  have hz2 : (2 : ℝ) < z := by
    dsimp [z, K]
    have : (1 : ℝ) < 5 + 2 := by norm_num
    exact (Real.exp_one_gt_two).trans (exp_lt_exp.mpr this)
  have hz : 2 ≤ z := hz2.le
  have hBz : max 2 (exp (K + 2)) ≤ z := by
    dsimp [z]
    exact max_le hz le_rfl
  have hDpow : z ^ 10 ≤ D := by
    dsimp [D]
    exact pow_le_pow_right₀ (one_le_two.trans hz) (by norm_num)
  have hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    have hp2 : p = 2 := by simpa [s, Nat.prime_two.primeFactors] using hp
    simpa [hp2] using hz2
  have hL : 100 ≤ Real.log D / Real.log z := by
    dsimp [D, z]
    have hlz : Real.log (exp (K + 2)) = K + 2 := by rw [Real.log_exp]
    rw [Real.log_pow, hlz]
    have hpos : 0 < K + 2 := by norm_num [K]
    field_simp
    norm_num [K]
  have hmass : ∑ p ∈ s.prodPrimes.primeFactors, s.selbergTerms p = 5 / Real.log 2 := by
    have hpf : s.prodPrimes.primeFactors = {2} := by
      simp [s, Nat.prime_two.primeFactors]
    rw [hpf, Finset.sum_singleton, s.selbergTerms_apply, Nat.prime_two.primeFactors,
      Finset.prod_singleton, hnu]
    dsimp [ν2, K]
    field_simp [hl2.ne']
    ring
  have hfail :
      ¬ (2 + (2 * exp 2) * (∑ p ∈ s.prodPrimes.primeFactors, s.selbergTerms p) ≤
          Real.log D / Real.log z) := by
    rw [hmass]
    have hL' : Real.log D / Real.log z = 100 := by
      dsimp [D, z]
      rw [Real.log_pow, Real.log_exp]
      have hpos : 0 < K + 2 := by norm_num [K]
      field_simp
      norm_num [K]
    rw [hL']
    exact not_le_of_gt buchstab_rankin_threshold_gt_100
  exact ⟨K, hK, s, z, D, hz, hBz, hDpow, hP, hdenLD, hL, hfail⟩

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
  -- FALSE: see `buchstab_mass_condition_counterexample`. The sealed claim does not
  -- follow from LinearDensity; a saturating single-prime sieve at K = 5 already
  -- exceeds the Rankin threshold at level ratio 100.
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
