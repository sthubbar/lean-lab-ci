/-
Feed split S82 burst-20261122 of `upper_mean_value_supply` in
LeanLab.BHP1997.Decomp312b, P0069 Section 4, pages 41 and 42.

This file does not import Decomp312b, so Decomp312b can import it and close its
sorry with `upper_mean_value_supply_of_leaves`. It replaces the earlier split leaf
`leaf_smoothed_reference_family` of SPLIT_upper_mean_value_supply, which takes an
arbitrary auxiliary family and is false, by a corrected leaf: the tapered family
`b` is required to agree with the sifted family on the window I and on the reference
interval I1, which is what the page 42 taper with weight 1 on I and I1 gives. The
absolute approximation on I and the transfer of the I1 density to `b` are then
PROVED below, not assumed.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.Decomp312bFeed1122T131Leaves

namespace LeanLab.BHP1997.Decomp312bFeed1122
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open scoped BigOperators
open Filter

/-- LEAF: P0069 pages 41 and 42, the numeric constants of the upper construction.
One divisor exponent at least 1 and one threshold in (0, 1/10]. Class EASY. -/
theorem leaf_constants :
    ∃ B0 η : ℝ, 1 ≤ B0 ∧ 0 < η ∧ η ≤ 1 / 10 := by
  exact ⟨1, 1 / 10, le_rfl, by norm_num, le_rfl⟩

/-! AGY task131 route step. The two LEAF statements are in Decomp312bFeed1122T131Leaves.lean.
The page 42 taper is the inline Mathlib `ContDiffBump` centred at 9/8 with inner radius 3/8
and outer radius 1/2. All helpers below are PROVED. -/

/-- The bump takes values in [0, 1]. PROVED. -/
theorem t131_taper_abs_le_one (r : ℝ) :
    |(⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) r| ≤ 1 := by
  rw [abs_of_nonneg (ContDiffBump.nonneg' _ r)]
  exact ContDiffBump.le_one _

/-- On `(⌊a⌋, ⌊x⌋]` with `a ≥ 3x/4` the bump of `k / x` is 1. PROVED. -/
theorem t131_taper_eq_one_of_mem {x a : ℝ} (hx : 0 < x) (ha : 3 / 4 * x ≤ a) {k : ℕ}
    (hk : k ∈ Finset.Ioc ⌊a⌋₊ ⌊x⌋₊) :
    (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) =
      1 := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
  have hlow : a < (k : ℝ) := Nat.lt_of_floor_lt hk1
  have hup : (k : ℝ) ≤ x := le_trans (by exact_mod_cast hk2) (Nat.floor_le hx.le)
  apply ContDiffBump.one_of_mem_closedBall
  have hr : (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)).rIn =
      (3 / 8 : ℝ) := rfl
  rw [Metric.mem_closedBall, Real.dist_eq, hr, abs_le]
  have h1 : 3 / 4 ≤ (k : ℝ) / x := by rw [le_div_iff₀ hx]; linarith
  have h2 : (k : ℝ) / x ≤ 3 / 2 := by rw [div_le_iff₀ hx]; linarith
  constructor <;> linarith

/-- For large `x` the left end of I is at least 3x/4. PROVED. -/
theorem t131_eventually_left_end_I (ε : ℝ) (hε10 : ε ≤ 1 / 10) :
    ∀ᶠ x : ℝ in atTop, 3 / 4 * x ≤ x - 2 * x ^ (11 / 20 + ε) := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).eventually_ge_atTop 8,
    eventually_ge_atTop (1 : ℝ)] with x h8 hx1
  have hx0 : 0 < x := by linarith
  have hmono : x ^ (11 / 20 + ε) ≤ x ^ (13 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hsplit : x = x ^ (13 / 20 : ℝ) * x ^ (7 / 20 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have hpos : 0 ≤ x ^ (13 / 20 : ℝ) := Real.rpow_nonneg hx0.le _
  have : 8 * x ^ (13 / 20 : ℝ) ≤ x := by
    calc 8 * x ^ (13 / 20 : ℝ) ≤ x ^ (7 / 20 : ℝ) * x ^ (13 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_right h8 hpos
      _ = x := by rw [mul_comm]; exact hsplit.symm
  linarith

/-- For large `x` the left end of I1 is at least 3x/4. PROVED. -/
theorem t131_eventually_left_end_I1 :
    ∀ᶠ x : ℝ in atTop, 3 / 4 * x ≤ x - referenceWidth x := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hL3 : 1 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have he : Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ Real.exp (-3) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 : (4 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp (3 : ℝ); linarith
  have hm3 : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hw : referenceWidth x ≤ x * (1 / 4) := by
    unfold referenceWidth
    exact mul_le_mul_of_nonneg_left (he.trans hm3) hx0.le
  linarith

/-- The sifted family is additive in the coefficient family. PROVED. -/
theorem t131_section4SiftedFamily_add (a b : ℝ → ℕ → ℝ) (x : ℝ) (k : ℕ) :
    section4SiftedFamily (fun x k => a x k + b x k) x k =
      section4SiftedFamily a x k + section4SiftedFamily b x k := by
  unfold section4SiftedFamily
  ring

/-- I1 densities add. PROVED. -/
theorem t131_referenceDensity_add {u v : ℝ} {a b : ℝ → ℕ → ℝ}
    (ha : ReferenceDensity u a) (hb : ReferenceDensity v b) :
    ReferenceDensity (u + v) (fun x k => a x k + b x k) := by
  intro A hA
  obtain ⟨C₁, X₁, h₁⟩ := ha A hA
  obtain ⟨C₂, X₂, h₂⟩ := hb A hA
  refine ⟨C₁ + C₂, max X₁ X₂, fun x hx q hq hqA χ => ?_⟩
  have e1 := h₁ x (le_trans (le_max_left _ _) hx) q hq hqA χ
  have e2 := h₂ x (le_trans (le_max_right _ _) hx) q hq hqA χ
  have hadd : referenceAverage (fun x k => a x k + b x k) x χ =
      referenceAverage a x χ + referenceAverage b x χ := by
    unfold referenceAverage
    rw [← add_div]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  rw [hadd]
  have heq : referenceAverage a x χ + referenceAverage b x χ -
      Thm2.delta χ * ((u + v : ℝ) : ℂ) / (Real.log x : ℂ) =
      (referenceAverage a x χ - Thm2.delta χ * (u : ℂ) / (Real.log x : ℂ)) +
      (referenceAverage b x χ - Thm2.delta χ * (v : ℂ) / (Real.log x : ℂ)) := by
    push_cast
    ring
  rw [heq, add_mul]
  exact (norm_add_le _ _).trans (add_le_add e1 e2)

/-- The basic sifted weight lies in [0, 1]. PROVED. -/
theorem t131_siftedWeight_mem (n z : ℕ) : 0 ≤ siftedWeight n z ∧ siftedWeight n z ≤ 1 := by
  unfold siftedWeight
  split_ifs <;> norm_num

/-- A prime at least the cutoff passes the basic sieve. PROVED. -/
theorem t131_siftedWeight_prime {k z : ℕ} (hk : k.Prime) (hz : z ≤ k) :
    siftedWeight k z = 1 := by
  unfold siftedWeight
  exact if_pos (Or.inr (by rw [hk.minFac_eq]; exact hz))

/-- For large `x` the sieve cutoff exp(log^(9/10) x), rounded up, is below 3x/4. PROVED. -/
theorem t131_eventually_cutoff_le :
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

/-- LEAF: P0069 pages 41 and 42, the upper seven-step Buchstab construction with
Lemma 28, the final density computation, and the page 42 taper. For a fixed
`ε ∈ (0, 1/10]` it supplies the density constant `u1 ∈ [1, 1.0001)`, the sifted
coefficient family `c1` with its divisor bound and the eventual domination of the
prime indicator on I, the I1 density of the sifted family, and a tapered family `b`
with its divisor bound and the mean value 4.1 that agrees with the sifted family on
I and on I1 for all large `x`. Class HARD. Unlike the false unrestricted smoothing
leaf of SPLIT_upper_mean_value_supply, the family `b` is constructed together with
`c1`, so the counterexample there does not apply. -/
theorem leaf_upper_sifted_tapered (h4 : Thm4.Theorem4Paper) (B0 : ℝ) (hB0 : 1 ≤ B0)
    (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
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
  obtain ⟨v, D, hv0, hv1, hD0, ⟨C, hC⟩, hDd, hm⟩ :=
    t131_leaf_upper_discarded_excess h4 ε hε hε10
  set φ : ContDiffBump (9 / 8 : ℝ) := ⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ with hφ
  set c1 : ℝ → ℕ → ℝ := fun x k => primeWeight k + D x k with hc1
  -- divisor bound of the sifted family
  have hdiv : ∀ x k, |section4SiftedFamily c1 x k| ≤
      (1 + |C|) * ((k.divisors.card : ℕ) : ℝ) ^ B0 := by
    intro x k
    have hsw := t131_siftedWeight_mem k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊
    have hp : 0 ≤ primeWeight k ∧ primeWeight k ≤ 1 := by
      unfold primeWeight; split_ifs <;> norm_num
    have hc : 0 ≤ primeWeight k + D x k := add_nonneg hp.1 (hD0 x k)
    have habs : |section4SiftedFamily c1 x k| ≤ primeWeight k + D x k := by
      simp only [hc1, section4SiftedFamily]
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
  refine ⟨1 + v, c1, fun x k => φ ((k : ℝ) / x) * section4SiftedFamily c1 x k,
    by linarith, by linarith, ⟨1 + |C|, hdiv⟩, ⟨1 + |C|, fun x k => ?_⟩, hm, ?_, ?_, ?_, ?_⟩
  · -- divisor bound of the tapered family
    rw [abs_mul]
    calc |φ ((k : ℝ) / x)| * |section4SiftedFamily c1 x k|
        ≤ 1 * |section4SiftedFamily c1 x k| :=
          mul_le_mul_of_nonneg_right (t131_taper_abs_le_one _) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hdiv x k
  · -- reference density
    have h := t131_referenceDensity_add t131_leaf_prime_reference_density hDd
    have hfun : (fun x k => section4SiftedFamily (fun _ k => primeWeight k) x k +
        section4SiftedFamily D x k) = section4SiftedFamily c1 := by
      funext x k
      exact (t131_section4SiftedFamily_add (fun _ k => primeWeight k) D x k).symm
    rw [hfun] at h
    exact h
  · -- domination
    filter_upwards [t131_eventually_left_end_I ε hε10, t131_eventually_cutoff_le,
      eventually_gt_atTop (0 : ℝ)] with x hI hz hx0
    intro k hk
    have hsw := t131_siftedWeight_mem k ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊
    simp only [hc1, section4SiftedFamily]
    by_cases hkp : k.Prime
    · have hlow : x - 2 * x ^ (11 / 20 + ε) < (k : ℝ) := by
        unfold leftInterval at hk
        exact Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hk).1
      have hzk : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ k := by
        have : (⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ : ℝ) ≤ k := by linarith
        exact_mod_cast this
      rw [t131_siftedWeight_prime hkp hzk, mul_one]
      have : primeWeight k = 1 := by unfold primeWeight; simp [hkp]
      linarith [hD0 x k]
    · have : primeWeight k = 0 := by unfold primeWeight; simp [hkp]
      rw [this]
      exact mul_nonneg (by linarith [hD0 x k]) hsw.1
  · filter_upwards [t131_eventually_left_end_I ε hε10, eventually_gt_atTop (0 : ℝ)]
      with x hx hx0
    intro k hk
    have : φ ((k : ℝ) / x) = 1 := by
      unfold leftInterval at hk
      exact t131_taper_eq_one_of_mem hx0 hx hk
    simp only [this, one_mul]
  · filter_upwards [t131_eventually_left_end_I1, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    intro k hk
    have : φ ((k : ℝ) / x) = 1 := t131_taper_eq_one_of_mem hx0 hx hk
    simp only [this, one_mul]

/-- Agreement on the window I for all large `x` gives the absolute approximation
with zero error. PROVED. -/
theorem shortApproximation_of_eventually_eq {ε : ℝ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ leftInterval ε x, b x k = a x k) :
    ShortApproximation ε a b := by
  intro A _
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  refine ⟨0, X, fun x hx => ?_⟩
  have hs : (∑ k ∈ leftInterval ε x, |a x k - b x k|) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [hX x hx k hk, sub_self, abs_zero]
  rw [hs]
  simp

/-- Agreement on I1 for all large `x` transfers the reference density. PROVED. -/
theorem referenceDensity_of_eventually_eq {u : ℝ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      b x k = a x k)
    (ha : ReferenceDensity u a) : ReferenceDensity u b := by
  intro A hA
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  obtain ⟨C, X', hC⟩ := ha A hA
  refine ⟨C, max X X', fun x hx q hq hqA χ => ?_⟩
  have heq : referenceAverage b x χ = referenceAverage a x χ := by
    unfold referenceAverage
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [hX x (le_trans (le_max_left _ _) hx) k hk]
  rw [heq]
  exact hC x (le_trans (le_max_right _ _) hx) q hq hqA χ

/-- The statement of `upper_mean_value_supply` in Decomp312b, assembled from the
leaves above with no sorry. CONDITIONAL ON `leaf_upper_sifted_tapered`. -/
theorem upper_mean_value_supply_of_leaves (h4 : Thm4.Theorem4Paper) :
    ∃ B0 η : ℝ, 0 < B0 ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∃ (u1 : ℝ) (c1 b : ℝ → ℕ → ℝ),
        1 ≤ u1 ∧ u1 < 1.0001 ∧
        (∃ C : ℝ, ∀ x k, |section4SiftedFamily c1 x k| ≤
          C * ((k.divisors.card : ℕ) : ℝ) ^ B0) ∧
        (∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B0) ∧
        MeanValue41 ε b ∧ ReferenceDensity u1 b ∧
        ShortApproximation ε (section4SiftedFamily c1) b ∧
        ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
          ∀ k ∈ leftInterval ε x, primeWeight k ≤ section4SiftedFamily c1 x k := by
  obtain ⟨B0, η, hB0, hη, hη10⟩ := leaf_constants
  refine ⟨B0, η, lt_of_lt_of_le zero_lt_one hB0, hη, ?_⟩
  intro ε hε hεη
  have hε10 : ε ≤ 1 / 10 := le_of_lt (lt_of_lt_of_le hεη hη10)
  obtain ⟨u1, c1, b, hu, hu', hc, hb, hm, hd, hdom, hI, hI1⟩ :=
    leaf_upper_sifted_tapered h4 B0 hB0 ε hε hε10
  obtain ⟨X, hX⟩ := eventually_atTop.mp hdom
  exact ⟨u1, c1, b, hu, hu', hc, hb, hm, referenceDensity_of_eventually_eq hI1 hd,
    shortApproximation_of_eventually_eq hI, X, hX⟩

end LeanLab.BHP1997.Decomp312bFeed1122
