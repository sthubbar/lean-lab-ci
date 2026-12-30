/-
Route step S1 burst-20261127 of `leaf_upper_sieve_majorant_tapered` in
LeanLab.BHP1997.SPLIT_leaf_upper_sifted_tapered, P0069 Section 4, pages 24 to 27
and 41 to 42.

The page 41 upper construction writes the majorant of the prime indicator on the
long interval as the prime part plus the discarded regions of the seven step
Buchstab decomposition, each discarded region entering with sign minus one, so that
dropping it gives a nonnegative excess `D`. This file takes `c1 = primeWeight + D`
and splits the leaf into two LEAF pieces:
- `leaf_upper_discarded_excess`, HARD: the page 41 and 42 construction of the
  nonnegative excess `D` with a linear divisor bound, its I1 density `v` below
  0.0001 by Lemma 28 and the final density count, and display 4.1 for the tapered
  kept family, the sum of the asymptotic regions, by Theorem 4 through Lemmas 10
  and 12 to 17.
- `leaf_prime_reference_density`, MEDIUM: the I1 density of the primes themselves,
  the Siegel Walfisz estimate on I1, used on pages 24 to 27 for the main term.
PROVED below with no open step: the divisor bound for every exponent B0 at least 1,
the eventual domination of the prime indicator on I, the additivity of the I1
density, and from these the exact statements of `leaf_upper_sieve_majorant_tapered`
and of `leaf_upper_sifted_tapered`.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_upper_sifted_tapered

namespace LeanLab.BHP1997.Route1127MajorantSplit
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132 Decomp312bFeed1122
open scoped BigOperators
open Filter

/-- LEAF: P0069 pages 41 and 42, the discarded regions of the seven step Buchstab
upper construction, Lemma 17 c, Lemma 28 and the page 42 density count, with display 4.1
of page 24 for the tapered kept family by Theorem 4 and Lemmas 10, 12 to 17. Class HARD.
It gives a nonnegative excess `D` with a linear divisor bound, I1 density `v` below
0.0001, and 4.1 for the taper times the sifted family of `primeWeight + D`. -/
theorem leaf_upper_discarded_excess (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) :
    ∃ (v : ℝ) (D : ℝ → ℕ → ℝ),
      0 ≤ v ∧ v < 0.0001 ∧
      (∀ x k, 0 ≤ D x k) ∧
      (∃ C : ℝ, ∀ x k, |D x k| ≤ C * ((k.divisors.card : ℕ) : ℝ)) ∧
      ReferenceDensity v (section4SiftedFamily D) ∧
      MeanValue41 ε (fun x k => upperTaperBump ((k : ℝ) / x) *
        section4SiftedFamily (fun x k => primeWeight k + D x k) x k) := by
  exact LeanLab.BHP1997.T131DiscardedSplit1208.t131_leaf_upper_discarded_excess_of_leaves h4 ε hε hε10

/-- The sifted family is additive in the coefficient family. PROVED. -/
theorem section4SiftedFamily_add (a b : ℝ → ℕ → ℝ) (x : ℝ) (k : ℕ) :
    section4SiftedFamily (fun x k => a x k + b x k) x k =
      section4SiftedFamily a x k + section4SiftedFamily b x k := by
  unfold section4SiftedFamily
  ring

/-- The I1 average is additive. PROVED. -/
theorem referenceAverage_add (a b : ℝ → ℕ → ℝ) (x : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    referenceAverage (fun x k => a x k + b x k) x χ =
      referenceAverage a x χ + referenceAverage b x χ := by
  unfold referenceAverage
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  ring

/-- I1 densities add. PROVED. -/
theorem referenceDensity_add {u v : ℝ} {a b : ℝ → ℕ → ℝ}
    (ha : ReferenceDensity u a) (hb : ReferenceDensity v b) :
    ReferenceDensity (u + v) (fun x k => a x k + b x k) := by
  intro A hA
  obtain ⟨C₁, X₁, h₁⟩ := ha A hA
  obtain ⟨C₂, X₂, h₂⟩ := hb A hA
  refine ⟨C₁ + C₂, max X₁ X₂, fun x hx q hq hqA χ => ?_⟩
  have e1 := h₁ x (le_trans (le_max_left _ _) hx) q hq hqA χ
  have e2 := h₂ x (le_trans (le_max_right _ _) hx) q hq hqA χ
  rw [referenceAverage_add]
  have heq : referenceAverage a x χ + referenceAverage b x χ -
      Thm2.delta χ * ((u + v : ℝ) : ℂ) / (Real.log x : ℂ) =
      (referenceAverage a x χ - Thm2.delta χ * (u : ℂ) / (Real.log x : ℂ)) +
      (referenceAverage b x χ - Thm2.delta χ * (v : ℂ) / (Real.log x : ℂ)) := by
    push_cast
    ring
  rw [heq, add_mul]
  exact (norm_add_le _ _).trans (add_le_add e1 e2)

/-- The basic sifted weight lies in [0, 1]. PROVED. -/
theorem siftedWeight_mem (n z : ℕ) : 0 ≤ siftedWeight n z ∧ siftedWeight n z ≤ 1 := by
  unfold siftedWeight
  split_ifs <;> norm_num

/-- A prime at least the cutoff passes the basic sieve. PROVED. -/
theorem siftedWeight_prime {k z : ℕ} (hk : k.Prime) (hz : z ≤ k) : siftedWeight k z = 1 := by
  unfold siftedWeight
  exact if_pos (Or.inr (by rw [hk.minFac_eq]; exact hz))

/-- For large `x` the sieve cutoff exp(log^(9/10) x), rounded up, is below 3x/4. PROVED. -/
theorem eventually_cutoff_le :
    ∀ᶠ x : ℝ in atTop, (⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ : ℝ) < 3 / 4 * x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1024 : ℝ),
    eventually_ge_atTop (4 : ℝ)] with x hL hx4
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by linarith
  have h10 : (2 : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
    have : (1024 : ℝ) ^ (1 / 10 : ℝ) = 2 := by
      rw [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← this]
    exact Real.rpow_le_rpow (by norm_num) hL (by norm_num)
  have h9 : 1 ≤ L ^ (9 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hsplit : L = L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hgap : L ^ (9 / 10 : ℝ) ≤ L - 1 := by
    have : L ^ (9 / 10 : ℝ) * 2 ≤ L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left h10 (by linarith)
    linarith
  have hexp : Real.exp (L ^ (9 / 10 : ℝ)) ≤ x / 2 := by
    calc Real.exp (L ^ (9 / 10 : ℝ)) ≤ Real.exp (L - 1) := Real.exp_le_exp.mpr hgap
      _ = x / Real.exp 1 := by rw [Real.exp_sub, hLdef, Real.exp_log hx0]
      _ ≤ x / 2 := by
          apply div_le_div_of_nonneg_left hx0.le (by norm_num)
          have := Real.add_one_le_exp (1 : ℝ); linarith
  have hc := Nat.ceil_lt_add_one (Real.exp_pos (L ^ (9 / 10 : ℝ))).le
  linarith

end LeanLab.BHP1997.Route1127MajorantSplit

namespace LeanLab.BHP1997.Route1127PrimeDensity
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132 Decomp312bFeed1122
open Route1127MajorantSplit
open scoped BigOperators
open Filter

/-- LEAF: P0069 pages 24 to 27, the Siegel Walfisz estimate for the primes on the reference
interval I1 = (x - x exp(-3 log^(1/3) x), x]: for every A and every character of modulus at
most log^A x, the normalized character sum of the prime indicator over I1 is delta of the
character over log x up to log^(-A) x. Class MEDIUM, a cited classical input. -/
theorem leaf_prime_I1_siegel_walfisz :
    ReferenceDensity 1 (fun _ k => primeWeight k) := by
  exact Decomp312bFeed1122.t131_prime_density_I1

/-- On I1 the sifted prime indicator is the prime indicator for all large `x`. PROVED. -/
theorem sifted_prime_eq_on_I1 :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      section4SiftedFamily (fun _ k => primeWeight k) x k = primeWeight k := by
  filter_upwards [eventually_left_end_I1, eventually_cutoff_le,
    eventually_gt_atTop (0 : ℝ)] with x hI1 hz hx0
  intro k hk
  unfold section4SiftedFamily
  simp only []
  by_cases hkp : k.Prime
  · have hlow : x - referenceWidth x < (k : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hk).1
    have hzk : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ k := by
      have : (⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ : ℝ) ≤ k := by linarith
      exact_mod_cast this
    rw [siftedWeight_prime hkp hzk, mul_one]
  · have : primeWeight k = 0 := by unfold primeWeight; simp [hkp]
    rw [this, zero_mul]

end LeanLab.BHP1997.Route1127PrimeDensity

namespace LeanLab.BHP1997.Route1127MajorantSplit
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132 Decomp312bFeed1122
open scoped BigOperators
open Filter

/-- LEAF: P0069 pages 24 to 27, the I1 density of the primes, the Siegel Walfisz
theorem on the reference interval I1 of length x exp(-3 log^(1/3) x), with the
principal character counted by delta. Class MEDIUM, a cited classical input: the
Siegel Walfisz error x exp(-c sqrt(log x)) is below every log power saving of the
length of I1, and on I1 the weight 1 / log k differs from 1 / log x by a relative
error of size exp(-3 log^(1/3) x). -/
theorem leaf_prime_reference_density :
    ReferenceDensity 1 (section4SiftedFamily (fun _ k => primeWeight k)) := by
  exact referenceDensity_of_eventually_eq Route1127PrimeDensity.sifted_prime_eq_on_I1
    Route1127PrimeDensity.leaf_prime_I1_siegel_walfisz

/-- The exact statement of `leaf_upper_sieve_majorant_tapered`, from the two LEAF
pieces above with no other sorry. -/
theorem leaf_upper_sieve_majorant_tapered_of_leaves (h4 : Thm4.Theorem4Paper) (B0 : ℝ)
    (hB0 : 1 ≤ B0) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∃ (u1 : ℝ) (c1 : ℝ → ℕ → ℝ),
      1 ≤ u1 ∧ u1 < 1.0001 ∧
      (∃ C : ℝ, ∀ x k, |section4SiftedFamily c1 x k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ B0) ∧
      MeanValue41 ε (fun x k => upperTaperBump ((k : ℝ) / x) * section4SiftedFamily c1 x k) ∧
      ReferenceDensity u1 (section4SiftedFamily c1) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x,
        primeWeight k ≤ section4SiftedFamily c1 x k) := by
  obtain ⟨v, D, hv0, hv1, hD0, ⟨C, hC⟩, hDd, hm⟩ := leaf_upper_discarded_excess h4 ε hε hε10
  refine ⟨1 + v, fun x k => primeWeight k + D x k, by linarith, by linarith,
    ⟨1 + |C|, fun x k => ?_⟩, hm, ?_, ?_⟩
  · -- divisor bound
    have hsw := siftedWeight_mem k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊
    have hp : 0 ≤ primeWeight k ∧ primeWeight k ≤ 1 := by
      unfold primeWeight; split_ifs <;> norm_num
    have hc : 0 ≤ primeWeight k + D x k := add_nonneg hp.1 (hD0 x k)
    have habs : |section4SiftedFamily (fun x k => primeWeight k + D x k) x k| ≤
        primeWeight k + D x k := by
      unfold section4SiftedFamily
      rw [abs_mul, abs_of_nonneg hc, abs_of_nonneg hsw.1]
      calc _ ≤ (primeWeight k + D x k) * 1 := mul_le_mul_of_nonneg_left hsw.2 hc
        _ = _ := mul_one _
    by_cases hk : k = 0
    · subst hk
      have hD : D x 0 = 0 := by
        have := hC x 0
        simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero, mul_zero] at this
        exact abs_nonpos_iff.mp this
      have hp0 : primeWeight 0 = 0 := by unfold primeWeight; simp [Nat.not_prime_zero]
      rw [hD, hp0, add_zero] at habs
      have h0 : (0 : ℝ) ≤ (1 + |C|) * (((0 : ℕ).divisors.card : ℕ) : ℝ) ^ B0 := by
        apply mul_nonneg (by positivity)
        exact Real.rpow_nonneg (by positivity) _
      exact habs.trans h0
    · have hd1 : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩
      have hdB : ((k.divisors.card : ℕ) : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) ^ B0 := by
        calc ((k.divisors.card : ℕ) : ℝ) = ((k.divisors.card : ℕ) : ℝ) ^ (1 : ℝ) :=
              (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 hB0
      have hDk : D x k ≤ |C| * ((k.divisors.card : ℕ) : ℝ) :=
        (le_abs_self _).trans ((hC x k).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
      calc _ ≤ primeWeight k + D x k := habs
        _ ≤ 1 * ((k.divisors.card : ℕ) : ℝ) + |C| * ((k.divisors.card : ℕ) : ℝ) := by
            linarith [hp.2]
        _ = (1 + |C|) * ((k.divisors.card : ℕ) : ℝ) := by ring
        _ ≤ (1 + |C|) * ((k.divisors.card : ℕ) : ℝ) ^ B0 :=
            mul_le_mul_of_nonneg_left hdB (by positivity)
  · -- reference density
    have h := referenceDensity_add leaf_prime_reference_density hDd
    have hfun : (fun x k => section4SiftedFamily (fun _ k => primeWeight k) x k +
        section4SiftedFamily D x k) =
        section4SiftedFamily (fun x k => primeWeight k + D x k) := by
      funext x k
      exact (section4SiftedFamily_add _ _ x k).symm
    rw [hfun] at h
    exact h
  · -- domination
    filter_upwards [eventually_left_end_I ε hε10, eventually_cutoff_le,
      eventually_gt_atTop (0 : ℝ)] with x hI hz hx0
    intro k hk
    have hsw := siftedWeight_mem k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊
    unfold section4SiftedFamily
    by_cases hkp : k.Prime
    · have hlow : x - 2 * x ^ (11 / 20 + ε) < (k : ℝ) := by
        unfold leftInterval at hk
        exact Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hk).1
      have hzk : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ k := by
        have : (⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ : ℝ) ≤ k := by linarith
        exact_mod_cast this
      rw [siftedWeight_prime hkp hzk, mul_one]
      have : primeWeight k = 1 := by unfold primeWeight; simp [hkp]
      linarith [hD0 x k]
    · have : primeWeight k = 0 := by unfold primeWeight; simp [hkp]
      rw [this]
      exact mul_nonneg (by linarith [hD0 x k]) hsw.1

/-- The exact statement of `leaf_upper_sifted_tapered`, CONDITIONAL ON the two LEAF
pieces above, through `leaf_upper_sieve_majorant_tapered_of_leaves` and the proved taper
facts of SPLIT_leaf_upper_sifted_tapered. -/
theorem leaf_upper_sifted_tapered_of_leaves (h4 : Thm4.Theorem4Paper) (B0 : ℝ)
    (hB0 : 1 ≤ B0) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∃ (u1 : ℝ) (c1 b : ℝ → ℕ → ℝ),
      1 ≤ u1 ∧ u1 < 1.0001 ∧
      (∃ C : ℝ, ∀ x k, |section4SiftedFamily c1 x k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ B0) ∧
      (∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B0) ∧
      MeanValue41 ε b ∧ ReferenceDensity u1 (section4SiftedFamily c1) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x,
        primeWeight k ≤ section4SiftedFamily c1 x k) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x,
        b x k = section4SiftedFamily c1 x k) ∧
      (∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        b x k = section4SiftedFamily c1 x k) := by
  obtain ⟨u1, c1, hu, hu', ⟨C, hC⟩, hm, hd, hdom⟩ :=
    leaf_upper_sieve_majorant_tapered_of_leaves h4 B0 hB0 ε hε hε10
  refine ⟨u1, c1, fun x k => upperTaperBump ((k : ℝ) / x) * section4SiftedFamily c1 x k,
    hu, hu', ⟨C, hC⟩, ⟨C, fun x k => ?_⟩, hm, hd, hdom, ?_, ?_⟩
  · rw [abs_mul]
    calc |upperTaperBump ((k : ℝ) / x)| * |section4SiftedFamily c1 x k|
        ≤ 1 * |section4SiftedFamily c1 x k| :=
          mul_le_mul_of_nonneg_right (upperTaper_abs_le_one _) (abs_nonneg _)
      _ ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B0 := by rw [one_mul]; exact hC x k
  · filter_upwards [eventually_left_end_I ε hε10, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    intro k hk
    have : upperTaperBump ((k : ℝ) / x) = 1 := by
      unfold leftInterval at hk
      exact upperTaper_eq_one_of_mem hx0 hx hk
    simp only [this, one_mul]
  · filter_upwards [eventually_left_end_I1, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    intro k hk
    have : upperTaperBump ((k : ℝ) / x) = 1 := upperTaper_eq_one_of_mem hx0 hx hk
    simp only [this, one_mul]

end LeanLab.BHP1997.Route1127MajorantSplit

#print axioms LeanLab.BHP1997.Route1127MajorantSplit.leaf_upper_discarded_excess
#print axioms LeanLab.BHP1997.Route1127MajorantSplit.leaf_prime_reference_density
#print axioms LeanLab.BHP1997.Route1127MajorantSplit.referenceDensity_add
#print axioms LeanLab.BHP1997.Route1127MajorantSplit.eventually_cutoff_le
#print axioms LeanLab.BHP1997.Route1127MajorantSplit.leaf_upper_sieve_majorant_tapered_of_leaves
#print axioms LeanLab.BHP1997.Route1127MajorantSplit.leaf_upper_sifted_tapered_of_leaves
