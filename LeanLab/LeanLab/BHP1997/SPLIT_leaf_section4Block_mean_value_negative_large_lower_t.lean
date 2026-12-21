/-
Split of `leaf_section4Block_mean_value_negative_large_lower_t` in
LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value_negative_large. burst-20261122 S84 feed1122, worker A1.

The parent asks for the integral mean value of display 4.1, P0069 page 24, for the
concrete tapered block of pages 26 and 27, at the negative height, over the height range
from the left endpoint exp of log x to the power 1/3 to the geometric midpoint x to the power half of 0.45 minus 2 eps over 3, with the sum over the whole block from x/2 to 2x, in the region display 4.8, the grouping 3.38.

The paper never proves an integral bound directly. Lemma 12, page 27, says "apply
Lemma 10 and 11", and Lemma 10, page 23, delivers the discrete bound 3.9 of page 12,
a sum of absolute values of the polynomial over a well spaced set of heights in the
sense of page 11, with all heights in one dyadic shell `[T/2, T]`, `T0 < T < T1`, as in
3.37. The proof of 3.9 on page 12 opens with "by a simple dyadic argument". The passage
from such shell sums to the integral 4.1 that Lemma 11 consumes is left implicit.
This split proves that passage and leaves only the shell bound open:

* Glue `leaf_section4Block_mean_value_negative_large_lower_t_discretize`, PROVED: for a continuous nonnegative function, the integral
  over an interval is at most twice its sum over some finite one separated set of
  points of that interval.
* Glue `leaf_section4Block_mean_value_negative_large_lower_t_dyadic`, PROVED: a sum over a finite set of points of `[1, H]` is at
  most `logb 2 H + 2` times a uniform bound for its sums over dyadic shells.
* LEAF `leaf_section4Block_mean_value_negative_large_lower_t_well_spaced_shell`, Class HARD, the one open leaf: the bound 3.9 for this block over every
  one separated set of heights of the range lying in one dyadic shell, from Lemma 10
  under its region hypothesis after the decomposition of page 27.
* Glue: continuity in the height and the logarithm count, PROVED.
* Assembly `leaf_section4Block_mean_value_negative_large_lower_t_split`: the parent statement, binder for binder, from the leaves and
  the glue, with no sorry. The shell leaf is used at `A + 1`, the extra logarithm pays
  for the number of shells, and the constant becomes `8 |C|`.

The parent keeps its own sorry, as this file imports it; folder convention, see
STATEMENTS.md near line 3151. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value_negative_large

namespace LeanLab.BHP1997.Decomp528a
open Classical Filter DecompC165b Decomp312c
open scoped BigOperators

/-- Glue, PROVED. The implicit passage from well spaced sums to the integral of display
4.1, P0069 page 24, used on page 27 when Lemma 10 feeds Lemma 11. For a continuous
nonnegative `f` and any reals `a, b`, the integral of `f` from `a` to `b` is at most
twice the sum of `f` over a finite set of points of `[a, b]` any two of which are at
distance at least one: cut into unit pieces, take a maximizer on each, keep the even
or the odd pieces. -/
theorem leaf_section4Block_mean_value_negative_large_lower_t_discretize (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t)
    (a b : ℝ) :
    ∃ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) ∧
      (∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) ∧
      (∫ t in a..b, f t) ≤ 2 * ∑ t ∈ S, f t := by
  rcases le_or_gt b a with hba | hab
  · refine ⟨∅, by simp, by simp, ?_⟩
    rw [intervalIntegral.integral_symm]
    simp only [Finset.sum_empty, mul_zero, neg_nonpos]
    exact intervalIntegral.integral_nonneg hba (fun t _ => hf0 t)
  · set N := ⌈b - a⌉₊ with hN
    set e : ℕ → ℝ := fun r => min (a + r) b with he
    have he_mono : Monotone e := by
      intro r s h
      simp only [he]
      have : (r : ℝ) ≤ s := by exact_mod_cast h
      exact min_le_min_right _ (by linarith)
    have hmax : ∀ r : ℕ, ∃ p ∈ Set.Icc (e r) (e (r + 1)),
        IsMaxOn f (Set.Icc (e r) (e (r + 1))) p := fun r =>
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (he_mono (Nat.le_succ r)))
        hf.continuousOn
    choose p hp hpmax using hmax
    have hlt : ∀ s ∈ Finset.range N, a + (s : ℝ) < b := by
      intro s hs
      have h1 : s < ⌈b - a⌉₊ := Finset.mem_range.mp hs
      have h2 : (s : ℝ) < b - a := Nat.lt_ceil.mp h1
      linarith
    have hes : ∀ s ∈ Finset.range N, e s = a + s := fun s hs =>
      min_eq_left (hlt s hs).le
    have hsplit : (∫ t in a..b, f t) =
        ∑ r ∈ Finset.range N, ∫ t in e r..e (r + 1), f t := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (fun r _ => hf.intervalIntegrable _ _)]
      have h0 : e 0 = a := by simp [he, hab.le]
      have hNe : e N = b := by
        simp only [he]
        apply min_eq_right
        have := Nat.le_ceil (b - a)
        linarith
      rw [h0, hNe]
    have hpiece : ∀ r, (∫ t in e r..e (r + 1), f t) ≤ f (p r) := by
      intro r
      have hle := he_mono (Nat.le_succ r)
      have hlen : e (r + 1) - e r ≤ 1 := by
        simp only [he]
        push_cast
        rcases min_cases (a + (r : ℝ)) b with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1]
          have := min_le_left (a + ((r : ℝ) + 1)) b
          linarith
        · rw [h1]
          have := min_le_right (a + ((r : ℝ) + 1)) b
          linarith
      calc (∫ t in e r..e (r + 1), f t) ≤ ∫ t in e r..e (r + 1), f (p r) :=
            intervalIntegral.integral_mono_on hle (hf.intervalIntegrable _ _)
              intervalIntegrable_const (fun t ht => hpmax r ht)
        _ = (e (r + 1) - e r) * f (p r) := by
            simp [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ 1 * f (p r) := mul_le_mul_of_nonneg_right hlen (hf0 _)
        _ = f (p r) := one_mul _
    -- separation for indices at least two apart
    have hsep : ∀ r ∈ Finset.range N, ∀ s ∈ Finset.range N, r + 2 ≤ s →
        p r + 1 ≤ p s := by
      intro r _ s hs hrs
      have h1 : p r ≤ e (r + 1) := (hp r).2
      have h2 : e (r + 1) ≤ a + ((r + 1 : ℕ) : ℝ) := min_le_left _ _
      have h3 : e s ≤ p s := (hp s).1
      rw [hes s hs] at h3
      have h4 : ((r + 2 : ℕ) : ℝ) ≤ s := by exact_mod_cast hrs
      push_cast at h2 h4
      linarith
    have hmem : ∀ r ∈ Finset.range N, a ≤ p r ∧ p r ≤ b := by
      intro r hr
      constructor
      · have := (hp r).1
        rw [hes r hr] at this
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      · exact le_trans (hp r).2 (min_le_right _ _)
    have hgood : ∀ F ⊆ Finset.range N,
        (∀ r ∈ F, ∀ s ∈ F, r ≠ s → r + 2 ≤ s ∨ s + 2 ≤ r) →
        (∀ t ∈ F.image p, a ≤ t ∧ t ≤ b) ∧
        (∀ t ∈ F.image p, ∀ u ∈ F.image p, t ≠ u → 1 ≤ |t - u|) ∧
        ∑ t ∈ F.image p, f t = ∑ r ∈ F, f (p r) := by
      intro F hF hgap
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
        exact hmem r (hF hr)
      · intro t ht u hu htu
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
        have hrs : r ≠ s := fun h => htu (by rw [h])
        rcases hgap r hr s hs hrs with h | h
        · have := hsep r (hF hr) s (hF hs) h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have := hsep s (hF hs) r (hF hr) h
          rw [abs_of_nonneg (by linarith)]
          linarith
      · apply Finset.sum_image
        intro r hr s hs hrs
        by_contra hne
        rcases hgap r hr s hs hne with h | h
        · have := hsep r (hF hr) s (hF hs) h
          rw [hrs] at this
          linarith
        · have := hsep s (hF hs) r (hF hr) h
          rw [hrs] at this
          linarith
    set E := (Finset.range N).filter (fun r => r % 2 = 0) with hE
    set O := (Finset.range N).filter (fun r => ¬ r % 2 = 0) with hO
    have hEg : ∀ r ∈ E, ∀ s ∈ E, r ≠ s → r + 2 ≤ s ∨ s + 2 ≤ r := by
      intro r hr s hs hrs
      have := (Finset.mem_filter.mp hr).2
      have := (Finset.mem_filter.mp hs).2
      omega
    have hOg : ∀ r ∈ O, ∀ s ∈ O, r ≠ s → r + 2 ≤ s ∨ s + 2 ≤ r := by
      intro r hr s hs hrs
      have := (Finset.mem_filter.mp hr).2
      have := (Finset.mem_filter.mp hs).2
      omega
    have htot : (∫ t in a..b, f t) ≤ ∑ r ∈ E, f (p r) + ∑ r ∈ O, f (p r) := by
      rw [hsplit, hE, hO, Finset.sum_filter_add_sum_filter_not]
      exact Finset.sum_le_sum (fun r _ => hpiece r)
    rcases le_total (∑ r ∈ O, f (p r)) (∑ r ∈ E, f (p r)) with hc | hc
    · obtain ⟨h1, h2, h3⟩ := hgood E (Finset.filter_subset _ _) hEg
      exact ⟨E.image p, h1, h2, by rw [h3]; linarith⟩
    · obtain ⟨h1, h2, h3⟩ := hgood O (Finset.filter_subset _ _) hOg
      exact ⟨O.image p, h1, h2, by rw [h3]; linarith⟩

/-- Glue, PROVED. The dyadic reduction that opens the proof of 3.9, "by a simple dyadic argument
we may suppose", P0069 page 12 after display 3.9, with the shells `|t| ∈ [T/2, T]` of
Lemma 10, page 23 display 3.37. For a nonnegative `g`, `H ≥ 1` and a finite set `S` of
points of `[1, H]`, if every subset of `S` lying in one shell `[T/2, T]` has `g` sum at
most `K`, then the `g` sum over `S` is at most `(logb 2 H + 2) K`. Proof idea: the
point `t` lies in the shell with `T = 2^(j+1)`, `j = ⌊logb 2 t⌋₊`, and `j` takes at
most `logb 2 H + 1` values; `K ≥ 0` from the empty subset. A pure counting
statement. -/
theorem leaf_section4Block_mean_value_negative_large_lower_t_dyadic (g : ℝ → ℝ) (_hg : ∀ t, 0 ≤ g t) (H K : ℝ) (hH : 1 ≤ H)
    (S : Finset ℝ) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ H)
    (hK : ∀ T : ℝ, ∀ S' ⊆ S, (∀ t ∈ S', T / 2 ≤ t ∧ t ≤ T) → ∑ t ∈ S', g t ≤ K) :
    ∑ t ∈ S, g t ≤ (Real.logb 2 H + 2) * K := by
  have hK0 : 0 ≤ K := by
    have := hK 1 ∅ (Finset.empty_subset _) (by simp)
    simpa using this
  set J := ⌊Real.logb 2 H⌋₊ + 1 with hJ
  let j : ℝ → ℕ := fun t => ⌊Real.logb 2 t⌋₊
  have hmaps : ∀ t ∈ S, j t ∈ Finset.range J := by
    intro t ht
    apply Finset.mem_range.mpr
    have h1 : Real.logb 2 t ≤ Real.logb 2 H :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith [(hS t ht).1]) (hS t ht).2
    have h2 : j t ≤ ⌊Real.logb 2 H⌋₊ := Nat.floor_mono h1
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ i ∈ Finset.range J, ∑ t ∈ S with j t = i, g t ≤ K := by
    intro i _
    apply hK ((2 : ℝ) ^ ((i : ℝ) + 1)) _ (Finset.filter_subset _ _)
    intro t ht
    obtain ⟨htS, hti⟩ := Finset.mem_filter.mp ht
    have ht1 := (hS t htS).1
    have ht0 : 0 < t := by linarith
    have hl0 : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) ht1
    have hlo : (i : ℝ) ≤ Real.logb 2 t := by
      rw [← hti]; exact Nat.floor_le hl0
    have hhi : Real.logb 2 t < (i : ℝ) + 1 := by
      rw [← hti]; exact Nat.lt_floor_add_one _
    have hrt : (2 : ℝ) ^ Real.logb 2 t = t := Real.rpow_logb (by norm_num) (by norm_num) ht0
    constructor
    · have : (2 : ℝ) ^ ((i : ℝ) + 1) / 2 = (2 : ℝ) ^ (i : ℝ) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        field_simp
      rw [this]
      calc (2 : ℝ) ^ (i : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 t :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo
        _ = t := hrt
    · calc t = (2 : ℝ) ^ Real.logb 2 t := hrt.symm
        _ ≤ (2 : ℝ) ^ ((i : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hhi.le
  calc ∑ i ∈ Finset.range J, ∑ t ∈ S with j t = i, g t
      ≤ ∑ _i ∈ Finset.range J, K := Finset.sum_le_sum hfib
    _ = (J : ℝ) * K := by simp
    _ ≤ (Real.logb 2 H + 2) * K := by
        apply mul_le_mul_of_nonneg_right _ hK0
        have hl0 : 0 ≤ Real.logb 2 H := Real.logb_nonneg (by norm_num) hH
        have := Nat.floor_le hl0
        rw [hJ]; push_cast
        linarith

/-- Page 27, the unsummed factor has a power gap over the lower height range,
even after the Mobius divisor of size at most `x^(ε/12)` is grouped with `M`. -/
theorem section4Block_lower_t_length_gap {ε m n x : ℝ} (hx : 1 ≤ x)
    (hreg : max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775) :
    x ^ ((0.45 - 2 * ε / 3) / 2) * x ^ (ε / 4) ≤
      x ^ (1 - m - n - ε / 12) := by
  have hmn : m + n ≤ (0.775 : ℝ) :=
    (add_le_add (le_max_right _ _) (le_max_right _ _)).trans hreg
  rw [← Real.rpow_add (by linarith : 0 < x)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- Page 23, display 3.37. Every nonempty shell in the lower height range
satisfies the full Lemma 10 shell range once `x ≥ 64` and `ε ≤ 1/10`. -/
theorem section4Block_lower_t_shell_range {ε x T : ℝ} (hε : ε ≤ 1 / 10)
    (hx : 64 ≤ x) (S : Finset ℝ) (hne : S.Nonempty)
    (hS : ∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
      t ≤ x ^ ((0.45 - 2 * ε / 3) / 2) ∧ T / 2 ≤ t ∧ t ≤ T) :
    Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ T ∧ T ≤ x ^ (0.45 - 2 * ε / 3) := by
  obtain ⟨t, ht⟩ := hne
  obtain ⟨hlo, hhi, hhalf, htT⟩ := hS t ht
  have hx1 : 1 ≤ x := by linarith
  have htwo : 2 ≤ x ^ ((0.45 - 2 * ε / 3) / 2) := by
    calc
      (2 : ℝ) = 64 ^ (1 / 6 : ℝ) := by norm_num
      _ ≤ x ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by norm_num) hx (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  refine ⟨hlo.trans htT, ?_⟩
  calc
    T ≤ 2 * x ^ ((0.45 - 2 * ε / 3) / 2) := by linarith
    _ ≤ x ^ ((0.45 - 2 * ε / 3) / 2) * x ^ ((0.45 - 2 * ε / 3) / 2) :=
      mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (by linarith) _)
    _ = x ^ (0.45 - 2 * ε / 3) := by
      rw [← Real.rpow_add (by linarith : 0 < x)]
      congr 1
      ring

/-- Pages 26 and 27, the divisor majorant controls each block polynomial.
This triangle estimate has no cancellation and asserts no logarithmic saving. -/
theorem section4Block_polynomial_norm_le_divisor_sum {ε m n B : ℝ} (hB : 0 ≤ B)
    (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B)
    (x t : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
        (k : ℂ) ^ Thm4.half (-t)‖ ≤
      ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (k.divisors.card : ℝ) ^ (2 * B + 3) / (k : ℝ) ^ (1 / 2 : ℝ) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  have hk0 : 0 < k := by have := (Finset.mem_Ioc.mp hk).1; omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk0
  have hden : ‖(k : ℂ) ^ Thm4.half (-t)‖ = (k : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hkR]
    congr 1
    norm_num [Thm4.half]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hden]
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hkR.le _)
  exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
    (auxiliaryConvolution_divisor_bound_general _ _ _ _ a b hB ha hb x k)

/-! ### Private helper lemmas for the shell leaf -/
private theorem wt_zero_left {v : ℝ} (hv : v ≤ 1 / 2) : taper 1 v = 0 := taper_zero zero_lt_one (Or.inl (by simpa using hv))
private theorem wt_zero_right {v : ℝ} (hv : 2 ≤ v) : taper 1 v = 0 := taper_zero zero_lt_one (Or.inr (by simpa using hv))
private theorem wt_iteratedDeriv_zero_of_lt_half (k : ℕ) {v : ℝ} (hv : v < 1 / 2) : iteratedDeriv k (taper 1) v = 0 := by
  induction k generalizing v with
  | zero => simpa [iteratedDeriv_zero] using wt_zero_left hv.le
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (taper 1) =ᶠ[nhds v] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hv] with z hz
      exact ih hz
    rw [hev.deriv_eq, deriv_const]
private theorem wt_iteratedDeriv_zero_of_two_lt (k : ℕ) {v : ℝ} (hv : 2 < v) : iteratedDeriv k (taper 1) v = 0 := by
  induction k generalizing v with
  | zero => simpa [iteratedDeriv_zero] using wt_zero_right hv.le
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (taper 1) =ᶠ[nhds v] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hv] with z hz
      exact ih hz
    rw [hev.deriv_eq, deriv_const]
private theorem wt_iteratedDeriv_at_half (k : ℕ) : iteratedDeriv k (taper 1) (1 / 2) = 0 := by
  have hcont : Continuous (iteratedDeriv k (taper 1)) := (taper_contDiff 1).continuous_iteratedDeriv k (by simp)
  have h1 : Tendsto (fun z : ℝ => iteratedDeriv k (taper 1) z) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (iteratedDeriv k (taper 1) (1 / 2))) := (hcont.tendsto _).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℝ => iteratedDeriv k (taper 1) z) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (0 : ℝ)) := by
    have hev : (fun z : ℝ => iteratedDeriv k (taper 1) z) =ᶠ[nhdsWithin (1 / 2) (Set.Iio (1 / 2))] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact wt_iteratedDeriv_zero_of_lt_half k hz
    exact hev.tendsto
  exact tendsto_nhds_unique h1 h2
private theorem wt_iteratedDeriv_at_two (k : ℕ) : iteratedDeriv k (taper 1) 2 = 0 := by
  have hcont : Continuous (iteratedDeriv k (taper 1)) := (taper_contDiff 1).continuous_iteratedDeriv k (by simp)
  have h1 : Tendsto (fun z : ℝ => iteratedDeriv k (taper 1) z) (nhdsWithin (2 : ℝ) (Set.Ioi (2 : ℝ))) (nhds (iteratedDeriv k (taper 1) 2)) := (hcont.tendsto _).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℝ => iteratedDeriv k (taper 1) z) (nhdsWithin (2 : ℝ) (Set.Ioi (2 : ℝ))) (nhds (0 : ℝ)) := by
    have hev : (fun z : ℝ => iteratedDeriv k (taper 1) z) =ᶠ[nhdsWithin (2 : ℝ) (Set.Ioi (2 : ℝ))] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact wt_iteratedDeriv_zero_of_two_lt k hz
    exact hev.tendsto
  exact tendsto_nhds_unique h1 h2
private theorem wt_iteratedDeriv_bounded (K : ℕ) : ∃ W : ℝ, 0 ≤ W ∧ ∀ j ≤ K, ∀ v : ℝ, |iteratedDeriv j (taper 1) v| ≤ W := by
  have hsingle : ∀ j : ℕ, ∃ W : ℝ, 0 ≤ W ∧ ∀ v : ℝ, |iteratedDeriv j (taper 1) v| ≤ W := by
    intro j
    have hcont : Continuous (iteratedDeriv j (taper 1)) := (taper_contDiff 1).continuous_iteratedDeriv j (by simp)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (1 / 2 : ℝ) 2)
      hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
    by_cases hv : v ∈ Set.Icc (1 / 2 : ℝ) 2
    · have hnorm : ‖iteratedDeriv j (taper 1) v‖ ≤ C := hC v hv
      rw [Real.norm_eq_abs] at hnorm
      exact hnorm.trans (le_max_left _ _)
    · rw [Set.mem_Icc, not_and_or] at hv
      have hz : iteratedDeriv j (taper 1) v = 0 := by
        rcases hv with hv | hv
        · exact wt_iteratedDeriv_zero_of_lt_half j (lt_of_not_ge hv)
        · exact wt_iteratedDeriv_zero_of_two_lt j (lt_of_not_ge hv)
      rw [hz, abs_zero]
      exact le_max_right _ _
  induction K with
  | zero =>
    obtain ⟨W, hW0, hW⟩ := hsingle 0
    exact ⟨W, hW0, fun j hj v => by
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      exact hW v⟩
  | succ K ih =>
    obtain ⟨W, hW0, hW⟩ := ih
    obtain ⟨W', hW'0, hW'⟩ := hsingle (K + 1)
    refine ⟨max W W', le_max_of_le_left hW0, fun j hj v => ?_⟩
    rcases Nat.lt_or_ge j (K + 1) with hlt | hge
    · exact (hW j (Nat.lt_succ_iff.mp hlt) v).trans (le_max_left _ _)
    · have hj' : j = K + 1 := le_antisymm hj hge
      subst hj'
      exact (hW' v).trans (le_max_right _ _)
private theorem cpow_half_neg_iteratedDeriv (t : ℝ) (j : ℕ) : ∀ v : ℝ, 0 < v → iteratedDeriv j (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t))) v = (∏ m ∈ Finset.range j, (-Thm4.half (-t) - (m : ℂ))) * (v : ℂ) ^ (-Thm4.half (-t) - (j : ℂ)) := by
  induction j with
  | zero =>
    intro v hv
    simp [iteratedDeriv_zero]
  | succ j ih =>
    intro v hv
    have hev : iteratedDeriv j (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t))) =ᶠ[nhds v]
        fun u : ℝ => (∏ m ∈ Finset.range j, (-Thm4.half (-t) - (m : ℂ))) * (u : ℂ) ^ (-Thm4.half (-t) - (j : ℂ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hv] with u hu
      exact ih u hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hsne : -Thm4.half (-t) - (j : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp [Thm4.half] at hre
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hderiv : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t) - (j : ℂ))) ((-Thm4.half (-t) - (j : ℂ)) * (v : ℂ) ^ (-Thm4.half (-t) - (j : ℂ) - 1)) v := hasDerivAt_ofReal_cpow_const (by linarith : v ≠ 0) hsne
    have hc := hderiv.const_mul (∏ m ∈ Finset.range j, (-Thm4.half (-t) - (m : ℂ)))
    rw [hc.deriv]
    rw [Finset.prod_range_succ]
    have hexp : -Thm4.half (-t) - ((j + 1 : ℕ) : ℂ) = -Thm4.half (-t) - (j : ℂ) - 1 := by push_cast; ring
    rw [hexp]
    ring
private theorem norm_cpow_half_neg_iteratedDeriv_le (t : ℝ) (K j : ℕ) (hj : j ≤ K) : ∀ v : ℝ, 1 / 2 ≤ v → ‖iteratedDeriv j (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t))) v‖ ≤ ((K + 1 : ℝ) * (1 + |t|)) ^ K * (2 : ℝ) ^ (K + 1) := by
  intro v hv
  rw [cpow_half_neg_iteratedDeriv t j v (by linarith)]
  have hbase : (1 : ℝ) ≤ (K + 1 : ℝ) * (1 + |t|) := by
    have h0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have ht0 : (0 : ℝ) ≤ |t| := abs_nonneg t
    nlinarith
  have hprod : ‖∏ m ∈ Finset.range j, (-Thm4.half (-t) - (m : ℂ))‖ ≤ ((K + 1 : ℝ) * (1 + |t|)) ^ K := by
    rw [norm_prod]
    calc ∏ m ∈ Finset.range j, ‖-Thm4.half (-t) - (m : ℂ)‖ ≤ ∏ _m ∈ Finset.range j, ((K + 1 : ℝ) * (1 + |t|)) := by
          apply Finset.prod_le_prod₀
          · intro m hm
            positivity
          · intro m hm
            have hmK : m ≤ K := by
              have := Finset.mem_range.mp hm
              omega
            have hnorm := Complex.norm_le_abs_re_add_abs_im (-Thm4.half (-t) - (m : ℂ))
            have hre : (-Thm4.half (-t) - (m : ℂ)).re = -(1 / 2) - (m : ℝ) := by
              simp [Thm4.half]
            have him : (-Thm4.half (-t) - (m : ℂ)).im = t := by
              simp [Thm4.half]
            rw [hre, him] at hnorm
            have h1 : |-(1 / 2 : ℝ) - (m : ℝ)| = 1 / 2 + (m : ℝ) := by
              have hnonpos : -(1 / 2 : ℝ) - (m : ℝ) ≤ 0 := by
                have hm0' : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                linarith
              rw [abs_of_nonpos hnonpos]
              ring
            rw [h1] at hnorm
            have hmK' : (m : ℝ) ≤ K := by exact_mod_cast hmK
            have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have ht0 : (0 : ℝ) ≤ |t| := abs_nonneg t
            have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
            have h2 : 1 / 2 + (m : ℝ) + |t| ≤ (K + 1 : ℝ) * (1 + |t|) := by
              nlinarith
            exact hnorm.trans h2
      _ = ((K + 1 : ℝ) * (1 + |t|)) ^ j := by simp
      _ ≤ ((K + 1 : ℝ) * (1 + |t|)) ^ K := pow_le_pow_right₀ hbase hj
  have hcp : ‖(v : ℂ) ^ (-Thm4.half (-t) - (j : ℂ))‖ ≤ (2 : ℝ) ^ (K + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    have hre : (-Thm4.half (-t) - (j : ℂ)).re = -(1 / 2) - (j : ℝ) := by
      simp [Thm4.half]
    rw [hre]
    have hvpos : 0 < v := by linarith
    have he1 : v ^ (-(1 / 2) - (j : ℝ)) = (v ^ ((1 / 2 : ℝ) + (j : ℝ)))⁻¹ := by
      rw [show -(1 / 2) - (j : ℝ) = -((1 / 2 : ℝ) + (j : ℝ)) by ring, Real.rpow_neg hvpos.le]
    rw [he1]
    have hxj : (0 : ℝ) ≤ (1 / 2 : ℝ) + (j : ℝ) := by positivity
    have hge : (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) + (j : ℝ)) ≤ v ^ ((1 / 2 : ℝ) + (j : ℝ)) := Real.rpow_le_rpow (by norm_num) hv hxj
    have hpos1 : 0 < (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) + (j : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hpos2 : 0 < v ^ ((1 / 2 : ℝ) + (j : ℝ)) := Real.rpow_pos_of_pos hvpos _
    calc (v ^ ((1 / 2 : ℝ) + (j : ℝ)))⁻¹ ≤ ((1 / 2 : ℝ) ^ ((1 / 2 : ℝ) + (j : ℝ)))⁻¹ := inv_anti₀ hpos1 hge
      _ = (2 : ℝ) ^ ((1 / 2 : ℝ) + (j : ℝ)) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
          simp
      _ ≤ (2 : ℝ) ^ (K + 1) := by
          rw [← Real.rpow_natCast (2 : ℝ) (K + 1)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hjK : (j : ℝ) ≤ K := by exact_mod_cast hj
          have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
          linarith
  rw [norm_mul]
  calc ‖∏ m ∈ Finset.range j, (-Thm4.half (-t) - (m : ℂ))‖ * ‖(v : ℂ) ^ (-Thm4.half (-t) - (j : ℂ))‖ ≤ (((K + 1 : ℝ) * (1 + |t|)) ^ K) * ((2 : ℝ) ^ (K + 1)) := mul_le_mul hprod hcp (norm_nonneg _) (by positivity)
    _ = ((K + 1 : ℝ) * (1 + |t|)) ^ K * (2 : ℝ) ^ (K + 1) := rfl
private theorem iteratedDeriv_ofReal_complex (h : ℝ → ℝ) (hh : ContDiff ℝ (↑(⊤ : ℕ∞)) h) (n : ℕ) : iteratedDeriv n (fun x : ℝ => (h x : ℂ)) = fun x : ℝ => (((iteratedDeriv n h) x : ℝ) : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ, ih]
    have hcd_iter : ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv n h) := by
      rw [iteratedDeriv_eq_iterate]
      exact hh.iterate_deriv n
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n h) x := (hcd_iter.differentiable (by simp)) x
    have houter : HasFDerivAt (fun y : ℝ => ((y : ℝ) : ℂ)) Complex.ofRealCLM ((iteratedDeriv n h) x) := Complex.ofRealCLM.hasFDerivAt
    have hcomp := HasFDerivAt.comp_hasDerivAt x houter hdiff.hasDerivAt
    have hhas : HasDerivAt (fun y : ℝ => (((iteratedDeriv n h) y : ℝ) : ℂ)) (((deriv (iteratedDeriv n h) x : ℝ) : ℂ)) x := by
      convert hcomp using 1
      · ext y; rfl
      · simp [Complex.ofRealCLM_apply]
    rw [hhas.deriv]
    congr 1
    rw [← iteratedDeriv_succ]
private theorem contDiffAt_cpow_ofReal (s : ℂ) {u : ℝ} (hu : 0 < u) (n : WithTop ℕ∞) : ContDiffAt ℝ n (fun x : ℝ => (x : ℂ) ^ s) u := by
  have hmem : (u : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hu
  have hana : AnalyticAt ℂ (fun z : ℂ => z ^ s) (u : ℂ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hmem] with z hz
    exact (Complex.hasStrictDerivAt_cpow_const (c := s) hz).hasDerivAt.differentiableAt
  have hcd : ContDiffAt ℂ n (fun z : ℂ => z ^ s) (u : ℂ) := hana.contDiffAt
  have hcdR : ContDiffAt ℝ n (fun z : ℂ => z ^ s) (u : ℂ) := hcd.restrict_scalars ℝ
  exact ContDiffAt.comp u hcdR Complex.ofRealCLM.contDiff.contDiffAt
private theorem h_contDiff (t : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 u : ℂ)) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_or_ge u (1 / 2) with hu | hu
  · have hev : (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) =ᶠ[nhds u] fun _ => (0 : ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with x hx
      simp [wt_zero_left hx.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hu0 : 0 < u := by linarith
    have h1 : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t))) u := contDiffAt_cpow_ofReal _ hu0 _
    have h2 : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => (taper 1 x : ℂ)) u := (Complex.ofRealCLM.contDiff.comp (taper_contDiff 1)).contDiffAt
    exact h1.mul h2
private theorem h_hasCompactSupport (t : ℝ) : HasCompactSupport (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 u : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (1 / 2 : ℝ) 2) isCompact_Icc
  intro u hu
  by_contra hnot
  rw [Set.mem_Icc, not_and_or] at hnot
  apply hu
  rcases hnot with h | h
  · have hz : taper 1 u = 0 := wt_zero_left (le_of_not_ge h)
    simp [hz]
  · have hz : taper 1 u = 0 := wt_zero_right (le_of_not_ge h)
    simp [hz]
private theorem h_iteratedDeriv_bound (t : ℝ) (K : ℕ) {W : ℝ} (hW : ∀ j ≤ K, ∀ v : ℝ, |iteratedDeriv j (taper 1) v| ≤ W) : ∀ v : ℝ, 1 / 2 < v → v < 2 → ‖iteratedDeriv K (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 u : ℂ)) v‖ ≤ (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W := by
  intro v hv1 hv2
  have hv0 : 0 < v := by linarith
  have hfg : (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 u : ℂ)) = (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t))) * (fun u : ℝ => (taper 1 u : ℂ)) := rfl
  rw [hfg]
  have hfcont : ContDiffAt ℝ (K : WithTop ℕ∞) (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t))) v := contDiffAt_cpow_ofReal _ hv0 _
  have hcd_taper_complex : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ℝ => (taper 1 u : ℂ)) := Complex.ofRealCLM.contDiff.comp (taper_contDiff 1)
  have hgcont : ContDiffAt ℝ (K : WithTop ℕ∞) (fun u : ℝ => (taper 1 u : ℂ)) v := (hcd_taper_complex.of_le (by simp)).contDiffAt
  rw [iteratedDeriv_mul hfcont hgcont]
  have hgiter : ∀ j : ℕ, ∀ x : ℝ, iteratedDeriv j (fun u : ℝ => (taper 1 u : ℂ)) x = (((iteratedDeriv j (taper 1) x : ℝ)) : ℂ) := by
    intro j x
    have := congrFun (iteratedDeriv_ofReal_complex (taper 1) (taper_contDiff 1) j) x
    simpa using this
  calc ‖∑ i ∈ Finset.range (K + 1), (K.choose i : ℂ) * iteratedDeriv i (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t))) v * iteratedDeriv (K - i) (fun u : ℝ => (taper 1 u : ℂ)) v‖ ≤ ∑ i ∈ Finset.range (K + 1), ‖(K.choose i : ℂ) * iteratedDeriv i (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t))) v * iteratedDeriv (K - i) (fun u : ℝ => (taper 1 u : ℂ)) v‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (K + 1), ((K.choose i : ℝ) * (((K + 1 : ℝ) * (1 + |t|)) ^ K * (2 : ℝ) ^ (K + 1)) * W) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiK : i ≤ K := by
          have := Finset.mem_range.mp hi
          omega
        have h1 := norm_cpow_half_neg_iteratedDeriv_le t K i hiK v (by linarith)
        have h2 : ‖iteratedDeriv (K - i) (fun u : ℝ => (taper 1 u : ℂ)) v‖ ≤ W := by
          rw [hgiter (K - i) v, Complex.norm_real, Real.norm_eq_abs]
          exact hW (K - i) (Nat.sub_le K i) v
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have hW0 : 0 ≤ W := by
          have := hW 0 (Nat.zero_le K) v
          exact le_trans (abs_nonneg _) this
        have hc0 : (0 : ℝ) ≤ ((K + 1 : ℝ) * (1 + |t|)) ^ K * (2 : ℝ) ^ (K + 1) := by positivity
        calc (K.choose i : ℝ) * ‖iteratedDeriv i (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t))) v‖ * ‖iteratedDeriv (K - i) (fun u : ℝ => (taper 1 u : ℂ)) v‖ ≤ (K.choose i : ℝ) * (((K + 1 : ℝ) * (1 + |t|)) ^ K * (2 : ℝ) ^ (K + 1)) * W := by
              have hc1 : (0 : ℝ) ≤ (K.choose i : ℝ) := Nat.cast_nonneg _
              have hc2 : (0 : ℝ) ≤ ‖iteratedDeriv i (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t))) v‖ := norm_nonneg _
              have ha : (K.choose i : ℝ) * ‖iteratedDeriv i (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t))) v‖ ≤ (K.choose i : ℝ) * (((K + 1 : ℝ) * (1 + |t|)) ^ K * (2 : ℝ) ^ (K + 1)) := mul_le_mul_of_nonneg_left h1 hc1
              exact mul_le_mul ha h2 (norm_nonneg _) (mul_nonneg hc1 hc0)
            _ = (K.choose i : ℝ) * (((K + 1 : ℝ) * (1 + |t|)) ^ K * (2 : ℝ) ^ (K + 1)) * W := rfl
    _ = (2 : ℝ) ^ K * (((K + 1 : ℝ) * (1 + |t|)) ^ K * (2 : ℝ) ^ (K + 1)) * W := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have hsum : (∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ)) = (2 : ℝ) ^ K := by
          exact_mod_cast Nat.sum_range_choose K
        rw [hsum]
    _ = (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W := by
        rw [show 2 * K + 1 = K + (K + 1) by ring, pow_add]
        ring
private theorem deriv_ofReal_complex (g : ℝ → ℝ) {x : ℝ} (hg : DifferentiableAt ℝ g x) : deriv (fun y : ℝ => (g y : ℂ)) x = ((deriv g x : ℝ) : ℂ) := by
  have houter : HasFDerivAt (fun y : ℝ => ((y : ℝ) : ℂ)) Complex.ofRealCLM (g x) := Complex.ofRealCLM.hasFDerivAt
  have hcomp : HasDerivAt (fun y : ℝ => (g y : ℂ)) (Complex.ofRealCLM (deriv g x)) x := HasFDerivAt.comp_hasDerivAt x houter hg.hasDerivAt
  rw [hcomp.deriv]
  simp
private theorem h_interval_decay (t : ℝ) (ht : 1 ≤ |t|) {W2 : ℝ} (hW20 : 0 ≤ W2) (hW2 : ∀ v : ℝ, |iteratedDeriv 2 (taper 1) v| ≤ W2) : ‖∫ v in (1 / 2 : ℝ)..2, (v : ℂ) ^ (-Thm4.half (-t)) * (taper 1 v : ℂ)‖ ≤ 8 * W2 / t ^ 2 := by
  let s : ℂ := -Thm4.half (-t)
  have hs_re : s.re = -(1 / 2 : ℝ) := by simp [s, Thm4.half]
  have hsne1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hs_re] at this
    norm_num at this
  have hsne2 : s + 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hs_re] at this
    norm_num at this
  have hU1 : ∀ v ∈ Set.uIcc (1 / 2 : ℝ) 2, HasDerivAt (fun y : ℝ => (y : ℂ) ^ (s + 1) / (s + 1)) ((v : ℂ) ^ s) v := by
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hv
    have hv0 : 0 < v := by linarith [hv.1]
    have h := hasDerivAt_ofReal_cpow_const (by linarith : v ≠ 0) hsne1
    have h' := h.div_const (s + 1)
    convert h' using 1
    · have hexp : s + 1 - 1 = s := by ring
      rw [hexp]
      field_simp
  have hU2 : ∀ v ∈ Set.uIcc (1 / 2 : ℝ) 2, HasDerivAt (fun y : ℝ => (y : ℂ) ^ (s + 2) / (s + 2)) ((v : ℂ) ^ (s + 1)) v := by
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hv
    have hv0 : 0 < v := by linarith [hv.1]
    have h := hasDerivAt_ofReal_cpow_const (by linarith : v ≠ 0) hsne2
    have h' := h.div_const (s + 2)
    convert h' using 1
    · have hexp : s + 2 - 1 = s + 1 := by ring
      rw [hexp]
      field_simp
  have hcont_taper_deriv : ∀ j : ℕ, Continuous (fun y : ℝ => (((iteratedDeriv j (taper 1) y : ℝ)) : ℂ)) := by
    intro j
    exact Complex.continuous_ofReal.comp ((taper_contDiff 1).continuous_iteratedDeriv j (by simp))
  have hV1 : ∀ v ∈ Set.uIcc (1 / 2 : ℝ) 2, HasDerivAt (fun y : ℝ => (taper 1 y : ℂ)) (((iteratedDeriv 1 (taper 1) v : ℝ)) : ℂ) v := by
    intro v hv
    have hdiff : DifferentiableAt ℝ (fun y : ℝ => (taper 1 y : ℂ)) v := (Complex.ofRealCLM.contDiff.comp (taper_contDiff 1)).differentiable (by simp) v
    have hderiv : deriv (fun y : ℝ => (taper 1 y : ℂ)) v = (((iteratedDeriv 1 (taper 1) v : ℝ)) : ℂ) := by
      have h := congrFun (iteratedDeriv_ofReal_complex (taper 1) (taper_contDiff 1) 1) v
      simpa [iteratedDeriv_one] using h
    rw [← hderiv]
    exact hdiff.hasDerivAt
  have hW1 : ∀ v ∈ Set.uIcc (1 / 2 : ℝ) 2, HasDerivAt (fun y : ℝ => (((iteratedDeriv 1 (taper 1) y : ℝ)) : ℂ)) (((iteratedDeriv 2 (taper 1) v : ℝ)) : ℂ) v := by
    intro v hv
    have h1cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv 1 (taper 1)) := by
      rw [iteratedDeriv_eq_iterate]
      exact (taper_contDiff 1).iterate_deriv 1
    have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : ℝ => (((iteratedDeriv 1 (taper 1) y : ℝ)) : ℂ)) := Complex.ofRealCLM.contDiff.comp h1cd
    have hdiff : DifferentiableAt ℝ (fun y : ℝ => (((iteratedDeriv 1 (taper 1) y : ℝ)) : ℂ)) v := hcd.differentiable (by simp) v
    have hderiv : deriv (fun y : ℝ => (((iteratedDeriv 1 (taper 1) y : ℝ)) : ℂ)) v = (((iteratedDeriv 2 (taper 1) v : ℝ)) : ℂ) := by
      rw [deriv_ofReal_complex (iteratedDeriv 1 (taper 1)) (h1cd.differentiable (by simp) v)]
      congr 1
      rw [← iteratedDeriv_succ]
    rw [← hderiv]
    exact hdiff.hasDerivAt
  have hint_s : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ s) MeasureTheory.volume (1 / 2) 2 := by
    apply ContinuousOn.intervalIntegrable
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hv
    have hv0 : 0 < v := by linarith [hv.1]
    exact ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hv0)).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hint_s1 : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (s + 1)) MeasureTheory.volume (1 / 2) 2 := by
    apply ContinuousOn.intervalIntegrable
    intro v hv
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hv
    have hv0 : 0 < v := by linarith [hv.1]
    exact ((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hv0)).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hint_w1 : IntervalIntegrable (fun y : ℝ => (((iteratedDeriv 1 (taper 1) y : ℝ)) : ℂ))
      MeasureTheory.volume (1 / 2) 2 := (hcont_taper_deriv 1).intervalIntegrable _ _
  have hint_w2 : IntervalIntegrable (fun y : ℝ => (((iteratedDeriv 2 (taper 1) y : ℝ)) : ℂ))
      MeasureTheory.volume (1 / 2) 2 := (hcont_taper_deriv 2).intervalIntegrable _ _
  have hbd1 : (taper 1 (2 : ℝ) : ℂ) = 0 := by rw [wt_zero_right le_rfl]; simp
  have hbd2 : (taper 1 (1 / 2 : ℝ) : ℂ) = 0 := by rw [wt_zero_left le_rfl]; simp
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1 / 2 : ℝ)) (b := 2) (u := fun y : ℝ => (y : ℂ) ^ (s + 1) / (s + 1)) (u' := fun y : ℝ => (y : ℂ) ^ s) (v := fun y : ℝ => (taper 1 y : ℂ)) (v' := fun y : ℝ => (((iteratedDeriv 1 (taper 1) y : ℝ)) : ℂ))
    hU1 hV1 hint_s hint_w1
  rw [hbd1, hbd2] at hibp1
  simp only [mul_zero, sub_zero, zero_sub] at hibp1
  -- hibp1 : ∫ x, U1 x * W1 x = - ∫ x, x^s * taper x
  have h1 : ∫ x in (1 / 2 : ℝ)..2, (x : ℂ) ^ s * (taper 1 x : ℂ) = - ∫ x in (1 / 2 : ℝ)..2, ((x : ℂ) ^ (s + 1) / (s + 1)) * (((iteratedDeriv 1 (taper 1) x : ℝ)) : ℂ) := by
    simpa using (congrArg Neg.neg hibp1).symm
  have hJ1 : ∫ x in (1 / 2 : ℝ)..2, ((x : ℂ) ^ (s + 1) / (s + 1)) * (((iteratedDeriv 1 (taper 1) x : ℝ)) : ℂ) = (1 / (s + 1)) * ∫ x in (1 / 2 : ℝ)..2, (x : ℂ) ^ (s + 1) * (((iteratedDeriv 1 (taper 1) x : ℝ)) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    ring
  have hbdw1_2 : (((iteratedDeriv 1 (taper 1) (2 : ℝ) : ℝ)) : ℂ) = 0 := by
    rw [wt_iteratedDeriv_at_two 1]; simp
  have hbdw1_half : (((iteratedDeriv 1 (taper 1) (1 / 2 : ℝ) : ℝ)) : ℂ) = 0 := by
    rw [wt_iteratedDeriv_at_half 1]; simp
  have hW1eq : (fun y : ℝ => (((iteratedDeriv 1 (taper 1) y : ℝ)) : ℂ)) = (fun y : ℝ => (((iteratedDeriv 1 (taper 1) y : ℝ)) : ℂ)) := rfl
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (1 / 2 : ℝ)) (b := 2) (u := fun y : ℝ => (y : ℂ) ^ (s + 2) / (s + 2)) (u' := fun y : ℝ => (y : ℂ) ^ (s + 1)) (v := fun y : ℝ => (((iteratedDeriv 1 (taper 1) y : ℝ)) : ℂ)) (v' := fun y : ℝ => (((iteratedDeriv 2 (taper 1) y : ℝ)) : ℂ))
    hU2 hW1 hint_s1 hint_w2
  rw [hbdw1_2, hbdw1_half] at hibp2
  simp only [mul_zero, sub_zero, zero_sub] at hibp2
  have h2 : ∫ x in (1 / 2 : ℝ)..2, (x : ℂ) ^ (s + 1) * (((iteratedDeriv 1 (taper 1) x : ℝ)) : ℂ) = - ∫ x in (1 / 2 : ℝ)..2, ((x : ℂ) ^ (s + 2) / (s + 2)) * (((iteratedDeriv 2 (taper 1) x : ℝ)) : ℂ) := by
    simpa using (congrArg Neg.neg hibp2).symm
  have hJ2 : ∫ x in (1 / 2 : ℝ)..2, ((x : ℂ) ^ (s + 2) / (s + 2)) * (((iteratedDeriv 2 (taper 1) x : ℝ)) : ℂ) = (1 / (s + 2)) * ∫ x in (1 / 2 : ℝ)..2, (x : ℂ) ^ (s + 2) * (((iteratedDeriv 2 (taper 1) x : ℝ)) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    ring
  have hmain : ∫ x in (1 / 2 : ℝ)..2, (x : ℂ) ^ s * (taper 1 x : ℂ) = (1 / ((s + 1) * (s + 2))) * ∫ x in (1 / 2 : ℝ)..2, (x : ℂ) ^ (s + 2) * (((iteratedDeriv 2 (taper 1) x : ℝ)) : ℂ) := by
    rw [h1, hJ1, h2, hJ2]
    field_simp
  -- norm estimates
  have hs1_norm : |t| ≤ ‖s + 1‖ := by
    have hsq : t ^ 2 ≤ ‖s + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (s + 1).re = 1 / 2 := by simp [s, Thm4.half]; norm_num
      have him : (s + 1).im = t := by simp [s, Thm4.half]
      rw [hre, him]
      nlinarith [sq_nonneg (1 / 2 : ℝ)]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg (s + 1))] at hs
  have hs2_norm : |t| ≤ ‖s + 2‖ := by
    have hsq : t ^ 2 ≤ ‖s + 2‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (s + 2).re = 3 / 2 := by simp [s, Thm4.half]; norm_num
      have him : (s + 2).im = t := by simp [s, Thm4.half]
      rw [hre, him]
      nlinarith [sq_nonneg (3 / 2 : ℝ)]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg (s + 2))] at hs
  have htpos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have ht2pos : 0 < t ^ 2 := by nlinarith [sq_abs t]
  have hden : t ^ 2 ≤ ‖s + 1‖ * ‖s + 2‖ := by
    have : t ^ 2 = |t| * |t| := by rw [← sq, sq_abs]
    rw [this]
    exact mul_le_mul hs1_norm hs2_norm (abs_nonneg t) (norm_nonneg _)
  have hcoef : ‖(1 : ℂ) / ((s + 1) * (s + 2))‖ ≤ 1 / t ^ 2 := by
    rw [norm_div, norm_one, norm_mul]
    rw [div_le_div_iff₀ (by positivity) ht2pos]
    -- 1 * t^2 ≤ ‖s+1‖*‖s+2‖ * 1
    simpa using hden
  have hterm : ∀ x ∈ Set.uIoc (1 / 2 : ℝ) 2, ‖(x : ℂ) ^ (s + 2) * (((iteratedDeriv 2 (taper 1) x : ℝ)) : ℂ)‖ ≤ 4 * W2 := by
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx2 : x ≤ 2 := hx.2
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
    have hre : (s + 2).re = 3 / 2 := by simp [s, Thm4.half]; norm_num
    rw [hre]
    have hrpow : x ^ (3 / 2 : ℝ) ≤ 4 := by
      have h1 : x ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hx0.le hx2 (by norm_num)
      have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
      have h3 : 2 * Real.sqrt 2 ≤ 4 := by
        have hsq : Real.sqrt 2 ≤ 2 := by
          have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 4 by norm_num)
          simpa using this
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    have hW := hW2 x
    exact mul_le_mul hrpow hW (abs_nonneg _) (by norm_num)
  have hJ2bound : ‖∫ x in (1 / 2 : ℝ)..2, (x : ℂ) ^ (s + 2) * (((iteratedDeriv 2 (taper 1) x : ℝ)) : ℂ)‖ ≤ 8 * W2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := 2) (C := 4 * W2) hterm
    have habs : |(2 : ℝ) - 1 / 2| = 3 / 2 := by norm_num
    rw [habs] at h
    nlinarith [hW20]
  rw [hmain, norm_mul]
  calc ‖(1 / ((s + 1) * (s + 2)))‖ * ‖∫ x in (1 / 2 : ℝ)..2, (x : ℂ) ^ (s + 2) * (((iteratedDeriv 2 (taper 1) x : ℝ)) : ℂ)‖ ≤ (1 / t ^ 2) * (8 * W2) := by
        exact mul_le_mul hcoef hJ2bound (norm_nonneg _) (by positivity)
    _ = 8 * W2 / t ^ 2 := by ring
private theorem h_integral_decay (t : ℝ) (ht : 1 ≤ |t|) {W2 : ℝ} (hW20 : 0 ≤ W2) (hW2 : ∀ v : ℝ, |iteratedDeriv 2 (taper 1) v| ≤ W2) : ‖∫ v : ℝ, (v : ℂ) ^ (-Thm4.half (-t)) * (taper 1 v : ℂ)‖ ≤ 8 * W2 / t ^ 2 := by
  have hsupp : Function.support (fun v : ℝ => (v : ℂ) ^ (-Thm4.half (-t)) * (taper 1 v : ℂ)) ⊆
      Set.Ioc (1 / 2 : ℝ) 2 := by
    intro v hv
    by_contra hnot
    rw [Set.mem_Ioc, not_and_or] at hnot
    apply hv
    rcases hnot with h | h
    · have hz : taper 1 v = 0 := wt_zero_left (le_of_not_gt h)
      simp [hz]
    · have hz : taper 1 v = 0 := wt_zero_right (le_of_lt (not_le.mp h))
      simp [hz]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  exact h_interval_decay t ht hW20 hW2
private theorem hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hf : HasCompactSupport f) (j : ℕ) : HasCompactSupport (iteratedDeriv j f) := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ j ih => simpa [iteratedDeriv_succ] using ih.deriv
private theorem exists_abs_bound_of_hasCompactSupport {f : ℝ → ℂ} (hf : HasCompactSupport f) : ∃ M : ℕ, ∀ x : ℝ, (M : ℝ) < |x| → f x = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨Nat.ceil (max R 0), fun x hx => ?_⟩
  by_contra hne
  have hmem : x ∈ tsupport f := subset_tsupport f hne
  have hx' := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx'
  have hle : |x| ≤ (Nat.ceil (max R 0) : ℝ) := by
    have h1 : (0 : ℝ) ≤ max R 0 := le_max_right _ _
    have h2 : R ≤ max R 0 := le_max_left _ _
    have h3 : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
    linarith
  linarith
private theorem nat_inv_pow_tsum_le_two {K : ℕ} (hK : 2 ≤ K) : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ)) ^ (-(K : ℝ))) ∧ (∑' n : ℕ, (if n = 0 then (0 : ℝ) else ((n : ℝ)) ^ (-(K : ℝ)))) ≤ 2 := by
  let g2 : ℕ → ℝ := fun i => if i = 0 then 0 else ((i : ℝ) ^ 2)⁻¹
  have hg2_nonneg : ∀ i, 0 ≤ g2 i := by
    intro i; dsimp [g2]; split_ifs <;> positivity
  have hbound2 : ∀ N : ℕ, (∑ i ∈ Finset.range N, g2 i) ≤ 2 := by
    intro N
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst N; simp
    · rcases Nat.lt_or_ge N 2 with hN2 | hN2
      · interval_cases N <;> simp [g2]
      · have hset : Finset.range N = insert 0 (Finset.Ioc 0 (N - 1)) := by
          ext i
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
          constructor
          · intro hi
            rcases Nat.eq_zero_or_pos i with h | h
            · exact Or.inl h
            · exact Or.inr ⟨by omega, by omega⟩
          · rintro (rfl | ⟨h1, h2⟩) <;> omega
        have hnotmem : (0 : ℕ) ∉ Finset.Ioc 0 (N - 1) := by simp
        rw [hset, Finset.sum_insert hnotmem]
        have h0 : g2 0 = 0 := by simp [g2]
        rw [h0, zero_add]
        have hIoc : Finset.Ioc 0 (N - 1) = insert 1 (Finset.Ioc 1 (N - 1)) := by
          ext i
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          constructor
          · intro ⟨h1, h2⟩
            rcases Nat.lt_or_ge 1 i with hlt | hge
            · exact Or.inr ⟨hlt, h2⟩
            · exact Or.inl (by omega)
          · rintro (rfl | ⟨h1, h2⟩) <;> omega
        have hnot1 : (1 : ℕ) ∉ Finset.Ioc 1 (N - 1) := by simp
        rw [hIoc, Finset.sum_insert hnot1]
        have hg1 : g2 1 = 1 := by simp [g2]
        rw [hg1]
        have htail : (∑ i ∈ Finset.Ioc 1 (N - 1), g2 i) = ∑ i ∈ Finset.Ioc 1 (N - 1), (((i : ℝ) ^ 2)⁻¹) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi1 : i ≠ 0 := by have := (Finset.mem_Ioc.mp hi).1; omega
          simp [g2, hi1]
        rw [htail]
        have hle := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := N - 1) (by norm_num) (by omega)
        have hnonneg : (0 : ℝ) ≤ (((N - 1 : ℕ) : ℝ))⁻¹ := by positivity
        have hone : ((1 : ℕ) : ℝ)⁻¹ = 1 := by norm_num
        rw [hone] at hle
        linarith
  have hg2_sum : Summable g2 := summable_of_sum_range_le hg2_nonneg hbound2
  have hg2_tsum : ∑' i : ℕ, g2 i ≤ 2 := Real.tsum_le_of_sum_range_le hg2_nonneg hbound2
  let fK : ℕ → ℝ := fun i => if i = 0 then 0 else ((i : ℝ)) ^ (-(K : ℝ))
  have hfK_nonneg : ∀ i, 0 ≤ fK i := by
    intro i; dsimp [fK]; split_ifs with h
    · norm_num
    · have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      exact Real.rpow_nonneg this _
  have hle : ∀ i, fK i ≤ g2 i := by
    intro i
    dsimp [fK, g2]
    by_cases h : i = 0
    · simp [h]
    · simp only [if_neg h]
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have hexp : -(K : ℝ) ≤ -2 := by
        have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
        linarith
      have h1 : (i : ℝ) ^ (-(K : ℝ)) ≤ (i : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hi1 hexp
      have h2 : (i : ℝ) ^ (-2 : ℝ) = ((i : ℝ) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg i), Real.rpow_natCast]
      rwa [h2] at h1
  have hfK_sum : Summable fK := Summable.of_nonneg_of_le hfK_nonneg hle hg2_sum
  refine ⟨?_, ?_⟩
  · exact hfK_sum
  · calc ∑' n : ℕ, (if n = 0 then (0 : ℝ) else ((n : ℝ)) ^ (-(K : ℝ))) = ∑' n : ℕ, fK n := rfl
      _ ≤ ∑' n : ℕ, g2 n := hfK_sum.tsum_le_tsum hle hg2_sum
      _ ≤ 2 := hg2_tsum
private theorem tsum_abs_rpow_neg_le_four {K : ℕ} (hK : 2 ≤ K) : ∑' n : ℤ, (if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ (-(K : ℝ))) ≤ 4 := by
  let fK : ℕ → ℝ := fun i => if i = 0 then 0 else ((i : ℝ)) ^ (-(K : ℝ))
  let F : ℤ → ℝ := fun n => if n = 0 then 0 else |(n : ℝ)| ^ (-(K : ℝ))
  obtain ⟨hfK_sum, hfK_bound⟩ := nat_inv_pow_tsum_le_two hK
  have hseq1 : (fun n : ℕ => F (n : ℤ)) = fK := by
    funext n
    by_cases hn : n = 0
    · subst hn; simp [F, fK]
    · have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by push_cast; ring
      have hne : (n : ℤ) ≠ 0 := by exact_mod_cast hn
      dsimp [F, fK]
      rw [if_neg hne, if_neg hn, hcast, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
  have hseq2 : (fun n : ℕ => F (-((n : ℤ) + 1))) = fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(K : ℝ)) := by
    funext n
    have hne : -((n : ℤ) + 1) ≠ 0 := by omega
    have hcast : ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    dsimp [F]
    rw [if_neg hne, hcast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (n + 1))]
  have hsum1 : Summable (fun n : ℕ => F (n : ℤ)) := by rw [hseq1]; exact hfK_sum
  have hfac : ∀ n : ℕ, fK (n + 1) = ((n + 1 : ℕ) : ℝ) ^ (-(K : ℝ)) := by
    intro n
    simp [fK]
  have hsum2 : Summable (fun n : ℕ => F (-((n : ℤ) + 1))) := by
    have : (fun n : ℕ => F (-((n : ℤ) + 1))) = fun n : ℕ => fK (n + 1) := by
      funext n
      rw [hfac n]
      exact congrFun hseq2 n
    rw [this]
    exact hfK_sum.comp_injective Nat.succ_injective
  have hshift : (∑' n : ℕ, fK (n + 1)) = ∑' n : ℕ, fK n := by
    have h := hfK_sum.tsum_eq_zero_add
    have h0 : fK 0 = 0 := by simp [fK]
    have h' : (∑' b : ℕ, fK b) = fK 0 + ∑' b : ℕ, fK (b + 1) := h
    rw [h0, zero_add] at h'
    exact h'.symm
  rw [tsum_of_nat_of_neg_add_one hsum1 hsum2]
  have h1 : (∑' n : ℕ, F (n : ℤ)) ≤ 2 := by rw [hseq1]; exact hfK_bound
  have h2 : (∑' n : ℕ, F (-((n : ℤ) + 1))) ≤ 2 := by
    have heq : (fun n : ℕ => F (-((n : ℤ) + 1))) = fun n : ℕ => fK (n + 1) := by
      funext n
      rw [hfac n]
      exact congrFun hseq2 n
    rw [heq, hshift]
    exact hfK_bound
  linarith
private theorem smooth_sum_untwisted (f : ℝ → ℂ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hfs : HasCompactSupport f) (K : ℕ) (hK : 2 ≤ K) : ‖∑' n : ℤ, f n - ∫ x : ℝ, f x‖ ≤ ∫ x : ℝ, ‖iteratedDeriv K f x‖ := by
  have hpoisson : ∑' n : ℤ, f n = ∑' n : ℤ, (FourierTransform.fourier f (n : ℝ)) := by
    let F : SchwartzMap ℝ ℂ := hfs.toSchwartzMap hf
    have hp := F.tsum_eq_tsum_fourier 0
    simp only [SchwartzMap.fourier_coe] at hp
    change (∑' n : ℤ, f (0 + (n : ℝ))) = ∑' n : ℤ, (FourierTransform.fourier f (n : ℝ)) * fourier n (0 : UnitAddCircle) at hp
    simpa using hp
  have hF0 : FourierTransform.fourier f 0 = ∫ x : ℝ, f x := by
    rw [Real.fourier_eq]
    simp
  have hint_iter : ∀ j : ℕ, MeasureTheory.Integrable (iteratedDeriv j f) := by
    intro j
    exact (hf.continuous_iteratedDeriv j (by simp)).integrable_of_hasCompactSupport (hasCompactSupport_iteratedDeriv hfs j)
  have hFbound : ∀ n : ℤ, n ≠ 0 → ‖FourierTransform.fourier f (n : ℝ)‖ ≤ (∫ x : ℝ, ‖iteratedDeriv K f x‖) / (2 * Real.pi * |(n : ℝ)|) ^ K := by
    intro n hn
    have hfiter : FourierTransform.fourier (iteratedDeriv K f) = fun x : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ^ K • FourierTransform.fourier f x := by
      apply Real.fourier_iteratedDeriv (N := ⊤) (n := K)
      · exact hf.of_le (by simp)
      · intro j hj
        exact hint_iter j
      · simp
    have h1 := congrFun hfiter (n : ℝ)
    have hnorm : ‖2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ)‖ = 2 * Real.pi * |(n : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      rw [abs_of_pos Real.pi_pos]
    have h2 : (2 * Real.pi * |(n : ℝ)|) ^ K * ‖FourierTransform.fourier f (n : ℝ)‖ = ‖FourierTransform.fourier (iteratedDeriv K f) (n : ℝ)‖ := by
      rw [h1, norm_smul, norm_pow, hnorm]
    have h3 : ‖FourierTransform.fourier (iteratedDeriv K f) (n : ℝ)‖ ≤ ∫ x : ℝ, ‖iteratedDeriv K f x‖ := Real.norm_fourier_le_integral_norm (iteratedDeriv K f) (n : ℝ)
    have hpos : 0 < (2 * Real.pi * |(n : ℝ)|) ^ K := by
      have hn0 : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
      positivity
    rw [← h2] at h3
    exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using h3)
  let I : ℝ := ∫ x : ℝ, ‖iteratedDeriv K f x‖
  have hI0 : 0 ≤ I := MeasureTheory.integral_nonneg (fun x => norm_nonneg _)
  let C : ℝ := I * (((2 * Real.pi) ^ K)⁻¹)
  have hC0 : 0 ≤ C := mul_nonneg hI0 (by positivity)
  have hsum_abs : Summable (fun n : ℤ => |(n : ℝ)| ^ (-(K : ℝ))) := Real.summable_abs_int_rpow (by exact_mod_cast (by omega : 1 < K))
  have hboundC : ∀ n : ℤ, n ≠ 0 → ‖FourierTransform.fourier f (n : ℝ)‖ ≤ C * |(n : ℝ)| ^ (-(K : ℝ)) := by
    intro n hn
    have hnabs : |(n : ℝ)| ≠ 0 := by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      exact abs_ne_zero.mpr hn0
    have hnpos : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    have h1 := hFbound n hn
    have hpow : (2 * Real.pi * |(n : ℝ)|) ^ K = (2 * Real.pi) ^ K * |(n : ℝ)| ^ K := by
      rw [mul_pow]
    have hnegK : |(n : ℝ)| ^ (-(K : ℝ)) = (|(n : ℝ)| ^ K)⁻¹ := by
      rw [← Real.rpow_natCast |(n : ℝ)| K, Real.rpow_neg (abs_nonneg _)]
    have hposK : 0 < (2 * Real.pi) ^ K := by positivity
    have hposN : 0 < |(n : ℝ)| ^ K := by positivity
    calc ‖FourierTransform.fourier f (n : ℝ)‖ ≤ I / (2 * Real.pi * |(n : ℝ)|) ^ K := h1
      _ = C * |(n : ℝ)| ^ (-(K : ℝ)) := by
        rw [hpow, hnegK]
        dsimp only [C, I]
        field_simp
  have hK0 : (K : ℝ) ≠ 0 := by
    have : K ≠ 0 := by omega
    exact_mod_cast this
  have hzero_pow : (-(K : ℝ)) ≠ 0 := neg_ne_zero.mpr hK0
  have hsum_if : Summable (fun n : ℤ => if n = 0 then (0 : ℂ) else FourierTransform.fourier f (n : ℝ)) := by
    apply Summable.of_norm_bounded (g := fun n : ℤ => C * |(n : ℝ)| ^ (-(K : ℝ))) (hsum_abs.mul_left C)
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [Real.zero_rpow hzero_pow]
    · simp only [if_neg hn]
      exact hboundC n hn
  have hsingle : Summable (fun n : ℤ => if n = 0 then FourierTransform.fourier f 0 else (0 : ℂ)) := by
    apply Summable.of_norm_bounded_eventually (g := fun _ : ℤ => (0 : ℝ)) summable_zero
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with n hn
    simp [hn]
  have hsumF : Summable (fun n : ℤ => FourierTransform.fourier f (n : ℝ)) := by
    have h := hsum_if.add hsingle
    refine h.congr (fun n => ?_)
    by_cases hn : n = 0 <;> simp [hn]
  have hsum_norm : Summable (fun n : ℤ => ‖if n = 0 then (0 : ℂ) else FourierTransform.fourier f (n : ℝ)‖) := by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ (hsum_abs.mul_left C)
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [Real.zero_rpow hzero_pow]
    · simp only [if_neg hn]
      exact hboundC n hn
  have hsum_if_bound : ‖∑' n : ℤ, (if n = 0 then (0 : ℂ) else FourierTransform.fourier f (n : ℝ))‖ ≤ ∑' n : ℤ, (C * |(n : ℝ)| ^ (-(K : ℝ))) := by
    calc ‖∑' n : ℤ, (if n = 0 then (0 : ℂ) else FourierTransform.fourier f (n : ℝ))‖ ≤ ∑' n : ℤ, ‖if n = 0 then (0 : ℂ) else FourierTransform.fourier f (n : ℝ)‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℤ, (C * |(n : ℝ)| ^ (-(K : ℝ))) := by
          apply hsum_norm.tsum_le_tsum ?_ (hsum_abs.mul_left C)
          intro n
          by_cases hn : n = 0
          · subst hn
            simp [Real.zero_rpow hzero_pow]
          · simp only [if_neg hn]
            exact hboundC n hn
  have hsplit := hsumF.tsum_eq_add_tsum_ite 0
  simp only [Int.cast_zero] at hsplit
  rw [hpoisson, hsplit, hF0]
  simp only [add_sub_cancel_left]
  have hC4 : 4 * C ≤ I := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hx4 : (4 : ℝ) ≤ (2 * Real.pi) ^ K := by
      calc (4 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
        _ ≤ (2 * Real.pi) ^ K := pow_le_pow_right₀ (by linarith) hK
    have hxpos : 0 < (2 * Real.pi) ^ K := by positivity
    have hcoef4 : 4 * (((2 * Real.pi) ^ K)⁻¹) ≤ 1 := by
      calc 4 * (((2 * Real.pi) ^ K)⁻¹) ≤ (2 * Real.pi) ^ K * (((2 * Real.pi) ^ K)⁻¹) := mul_le_mul_of_nonneg_right hx4 (by positivity)
        _ = 1 := mul_inv_cancel₀ hxpos.ne'
    calc 4 * C = (4 * (((2 * Real.pi) ^ K)⁻¹)) * I := by dsimp only [C]; ring
      _ ≤ 1 * I := mul_le_mul_of_nonneg_right hcoef4 hI0
      _ = I := one_mul I
  calc ‖∑' n : ℤ, (if n = 0 then (0 : ℂ) else FourierTransform.fourier f (n : ℝ))‖ ≤ ∑' n : ℤ, (C * |(n : ℝ)| ^ (-(K : ℝ))) := hsum_if_bound
    _ = C * ∑' n : ℤ, |(n : ℝ)| ^ (-(K : ℝ)) := tsum_mul_left
    _ = C * ∑' n : ℤ, (if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ (-(K : ℝ))) := by
        congr 1
        apply tsum_congr
        intro n
        by_cases hn : n = 0
        · subst hn
          simp [Real.zero_rpow hzero_pow]
        · simp [hn]
    _ ≤ C * 4 := mul_le_mul_of_nonneg_left (tsum_abs_rpow_neg_le_four hK) hC0
    _ = 4 * C := by ring
    _ ≤ I := hC4
private theorem iteratedDeriv_affine (f : ℝ → ℂ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (b q : ℝ) (K : ℕ) (v : ℝ) : iteratedDeriv K (fun v : ℝ => f (b + q * v)) v = (((q : ℝ) ^ K : ℝ) : ℂ) * iteratedDeriv K f (b + q * v) := by
  have hcd : ContDiff ℝ (↑(K : ℕ) : WithTop ℕ∞) (fun u : ℝ => f (u + b)) := by
    have h1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ℝ => f (u + b)) := hf.comp (contDiff_id.add contDiff_const)
    exact h1.of_le (by simp)
  have h := congrFun (iteratedDeriv_comp_const_smul (n := K) hcd q) v
  rw [iteratedDeriv_comp_add_const K f b] at h
  have h' : iteratedDeriv K (fun x : ℝ => f (b + q * x)) v = (q : ℝ) ^ K • iteratedDeriv K f (b + q * v) := by
    have hfun : (fun x : ℝ => f (b + q * x)) = fun x : ℝ => f (q * x + b) := by
      funext x; ring_nf
    rw [hfun]
    simpa [add_comm] using h
  rw [h']
  simp [Complex.real_smul]
private theorem hasCompactSupport_affine {f : ℝ → ℂ} (hfs : HasCompactSupport f) {q : ℝ} (hq : 0 < q) (b : ℝ) : HasCompactSupport (fun v : ℝ => f (b + q * v)) := by
  obtain ⟨M, hM⟩ := exists_abs_bound_of_hasCompactSupport hfs
  set N : ℕ := Nat.ceil ((M + |b| + 1) / q) + 1 with hN
  have hNgt : ((M : ℝ) + |b| + 1) / q < (N : ℝ) := by
    have h1 := Nat.le_ceil (((M : ℝ) + |b| + 1) / q)
    have h2 : (N : ℝ) = ((Nat.ceil (((M : ℝ) + |b| + 1) / q) : ℕ) : ℝ) + 1 := by
      dsimp [N]; push_cast; ring
    rw [h2]; linarith
  have hqN : (M : ℝ) + |b| + 1 < q * (N : ℝ) := by
    have := mul_lt_mul_of_pos_left hNgt hq
    rwa [mul_div_cancel₀ _ hq.ne'] at this
  apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-(N : ℝ)) (N : ℝ)) isCompact_Icc
  intro v hv
  by_contra hnot
  rw [Set.mem_Icc, not_and_or] at hnot
  have habs : (N : ℝ) ≤ |v| := by
    rcases hnot with h | h
    · have hle : v ≤ -(N : ℝ) := by linarith
      have := neg_le_abs v
      linarith
    · have hle : (N : ℝ) ≤ v := le_of_lt (not_le.mp h)
      exact le_trans hle (le_abs_self v)
  have hbig : (M : ℝ) < |b + q * v| := by
    have h1 : q * (N : ℝ) ≤ q * |v| := mul_le_mul_of_nonneg_left habs hq.le
    have h2 : |b + q * v| ≥ q * |v| - |b| := by
      have := abs_sub_abs_le_abs_sub (q * v) (-b)  -- maybe not
      have h3 : |b + q * v| = |q * v - (-b)| := by ring_nf
      rw [h3]
      have h4 : |q * v| - |-b| ≤ |q * v - (-b)| := abs_sub_abs_le_abs_sub (q * v) (-b)
      rw [abs_neg, abs_mul, abs_of_pos hq] at h4
      exact h4
    linarith
  exact hv (hM (b + q * v) hbig)
private theorem integral_affine_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) (hg : HasCompactSupport g) (b : ℝ) {q : ℝ} (hq : 0 < q) : ∫ v : ℝ, g (b + q * v) = q⁻¹ • ∫ x : ℝ, g x := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hsupp_g : ∀ x, M < |x| → g x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ tsupport g := subset_tsupport g hne
    have hx' := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    have h3 : ‖x‖ ≤ R := hx'
    have h2 : R ≤ M := le_max_left _ _
    rw [← Real.norm_eq_abs] at hx
    linarith
  set N : ℕ := Nat.ceil ((M + |b| + 1) / q) + 1 with hN
  have hNgt : (M + |b| + 1) / q < (N : ℝ) := by
    have h1 := Nat.le_ceil ((M + |b| + 1) / q)
    have h2 : (N : ℝ) = ((Nat.ceil ((M + |b| + 1) / q) : ℕ) : ℝ) + 1 := by
      dsimp [N]; push_cast; ring
    rw [h2]; linarith
  have hqN : M + |b| + 1 < q * (N : ℝ) := by
    have := mul_lt_mul_of_pos_left hNgt hq
    rwa [mul_div_cancel₀ _ hq.ne'] at this
  have hsupport1 : Function.support (fun v : ℝ => g (b + q * v)) ⊆ Set.Ioc (-(N : ℝ)) (N : ℝ) := by
    intro v hv
    rw [Set.mem_Ioc]
    by_contra hnot
    rw [not_and_or] at hnot
    have habs : (N : ℝ) ≤ |v| := by
      rcases hnot with h | h
      · have hle : v ≤ -(N : ℝ) := by linarith
        have := neg_le_abs v
        linarith
      · have hle : (N : ℝ) ≤ v := le_of_lt (not_le.mp h)
        exact le_trans hle (le_abs_self v)
    have hbig : M < |b + q * v| := by
      have h1 : q * (N : ℝ) ≤ q * |v| := mul_le_mul_of_nonneg_left habs hq.le
      have h2 : |b + q * v| ≥ q * |v| - |b| := by
        have h3 : |b + q * v| = |q * v - (-b)| := by ring_nf
        rw [h3]
        have h4 : |q * v| - |-b| ≤ |q * v - (-b)| := abs_sub_abs_le_abs_sub (q * v) (-b)
        rw [abs_neg, abs_mul, abs_of_pos hq] at h4
        exact h4
      linarith
    exact hv (hsupp_g (b + q * v) hbig)
  have hsupport2 : Function.support g ⊆ Set.Ioc (b - q * (N : ℝ)) (b + q * (N : ℝ)) := by
    intro x hx
    rw [Set.mem_Ioc]
    have hxabs : |x| ≤ M := by
      by_contra hgt
      exact hx (hsupp_g x (lt_of_not_ge hgt))
    rcases abs_le.mp hxabs with ⟨hxl, hxr⟩
    constructor
    · have hb : b ≤ |b| := le_abs_self b
      have : b - q * (N : ℝ) < -M := by linarith
      linarith
    · have hb : -|b| ≤ b := neg_abs_le b
      have : M < b + q * (N : ℝ) := by linarith
      linarith
  have h1 : ∫ v : ℝ, g (b + q * v) = ∫ v in (-(N : ℝ))..(N : ℝ), g (b + q * v) := (intervalIntegral.integral_eq_integral_of_support_subset hsupport1).symm
  have h2 : ∫ v in (-(N : ℝ))..(N : ℝ), g (b + q * v) = q⁻¹ • ∫ x in (b + q * (-(N : ℝ)))..(b + q * (N : ℝ)), g x := by
    exact intervalIntegral.integral_comp_add_mul (f := g) (a := -(N : ℝ)) (b := (N : ℝ)) (c := q) (d := b) hq.ne'
  have h3 : ∫ x in (b + q * (-(N : ℝ)))..(b + q * (N : ℝ)), g x = ∫ x : ℝ, g x := by
    have hlo : b + q * (-(N : ℝ)) = b - q * (N : ℝ) := by ring
    rw [hlo]
    exact intervalIntegral.integral_eq_integral_of_support_subset hsupport2
  rw [h1, h2, h3]
private theorem smooth_sum_twisted_bound (q : ℕ) (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) (f : ℝ → ℂ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hfs : HasCompactSupport f) (K : ℕ) (hK : 2 ≤ K) : ‖∑' l : ℤ, χ ((l : ℤ) : ZMod q) * f (l : ℝ)‖ ≤ ‖∫ x : ℝ, f x‖ + (q : ℝ) ^ K * ∫ x : ℝ, ‖iteratedDeriv K f x‖ := by
  obtain ⟨M, hM⟩ := exists_abs_bound_of_hasCompactSupport hfs
  let g : ℤ → ℂ := fun l => χ ((l : ℤ) : ZMod q) * f (l : ℝ)
  let bf : ℤ → ℕ := fun l => (l % (q : ℤ)).toNat
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  let B : ℤ := ((M + q + 1 : ℕ) : ℤ)
  have hqZpos : (0 : ℤ) < q := by exact_mod_cast hq
  have hqRpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hS_bound : ∀ l ∉ S, g l = 0 := by
    intro l hl
    have habs : (M : ℝ) < |(l : ℝ)| := by
      have hl' : (M : ℤ) < |l| := by
        by_contra hle
        have hle' : |l| ≤ (M : ℤ) := le_of_not_gt hle
        have hneg := neg_abs_le l
        have hpos := le_abs_self l
        exact hl (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hcast : ((|l| : ℤ) : ℝ) = |(l : ℝ)| := Int.cast_abs
      have hl'R : (M : ℝ) < ((|l| : ℤ) : ℝ) := by exact_mod_cast hl'
      simpa [hcast] using hl'R
    have : f (l : ℝ) = 0 := hM (l : ℝ) habs
    simp [g, this]
  have hbf_mem : ∀ l : ℤ, bf l ∈ Finset.range q := by
    intro l
    apply Finset.mem_range.mpr
    have h0 : 0 ≤ l % (q : ℤ) := Int.emod_nonneg l (by omega)
    have hlt : l % (q : ℤ) < (q : ℤ) := by
      have := Int.emod_lt_of_pos l hqZpos
      simpa using this
    have : (bf l : ℤ) = l % (q : ℤ) := Int.toNat_of_nonneg h0
    omega
  have htsum_fin : ∑' l : ℤ, g l = ∑ l ∈ S, g l := by
    rw [tsum_eq_sum (s := S) (fun l hl => hS_bound l hl)]
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range q) (g := bf) (fun l hl => hbf_mem l) (fun l => g l)
  have hfiber_bound : ∀ b ∈ Finset.range q, ‖∑ l ∈ S.filter (fun l => bf l = b), g l‖ ≤ (q : ℝ)⁻¹ * ‖∫ x : ℝ, f x‖ + (q : ℝ) ^ (K - 1) * ∫ x : ℝ, ‖iteratedDeriv K f x‖ := by
    intro b hb
    have hbq : b < q := Finset.mem_range.mp hb
    have hbZ0 : 0 ≤ (b : ℤ) := Int.ofNat_nonneg b
    have hbZq : (b : ℤ) < (q : ℤ) := by exact_mod_cast hbq
    let Jb : Finset ℤ := (Finset.Icc (-B) B).filter (fun j : ℤ => (b : ℤ) + (q : ℤ) * j ∈ S)
    have hmod_of_mem : ∀ l ∈ S.filter (fun l => bf l = b), l % (q : ℤ) = (b : ℤ) := by
      intro l hl
      obtain ⟨hlS, hlb⟩ := Finset.mem_filter.mp hl
      have h0 : 0 ≤ l % (q : ℤ) := Int.emod_nonneg l (by omega)
      have hcast : ((bf l : ℕ) : ℤ) = l % (q : ℤ) := Int.toNat_of_nonneg h0
      have hlbZ : (bf l : ℤ) = (b : ℤ) := by exact_mod_cast hlb
      rw [← hcast, hlbZ]
    have hdecomp_of_mem : ∀ l ∈ S.filter (fun l => bf l = b), l = (b : ℤ) + (q : ℤ) * (l / (q : ℤ)) := by
      intro l hl
      have h := Int.emod_add_mul_ediv l (q : ℤ)
      rw [hmod_of_mem l hl] at h
      linarith
    have hreindex : ∑ l ∈ S.filter (fun l => bf l = b), g l = ∑ j ∈ Jb, g ((b : ℤ) + (q : ℤ) * j) := by
      apply Finset.sum_bij (fun l hl => l / (q : ℤ))
      · intro l hl
        obtain ⟨hlS, hlb⟩ := Finset.mem_filter.mp hl
        have hl_eq := hdecomp_of_mem l hl
        have hlabs : |l| ≤ (M : ℤ) := by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hlS
          rw [abs_le]; constructor <;> omega
        have hbabs : |(b : ℤ)| ≤ (q : ℤ) := by
          rw [abs_of_nonneg hbZ0]; omega
        have hqeq : (q : ℤ) * (l / (q : ℤ)) = l - (b : ℤ) := by linarith
        have h2eq : (q : ℤ) * |l / (q : ℤ)| = |l - (b : ℤ)| := by
          have hqabs : |(q : ℤ)| = q := abs_of_pos hqZpos
          calc (q : ℤ) * |l / (q : ℤ)| = |(q : ℤ)| * |l / (q : ℤ)| := by rw [hqabs]
            _ = |(q : ℤ) * (l / (q : ℤ))| := by rw [abs_mul]
            _ = |l - (b : ℤ)| := by rw [hqeq]
        have h3 : |l - (b : ℤ)| ≤ (M : ℤ) + (q : ℤ) := by
          calc |l - (b : ℤ)| ≤ |l| + |(b : ℤ)| := abs_sub l (b : ℤ)
            _ ≤ (M : ℤ) + (q : ℤ) := add_le_add hlabs hbabs
        have h4 : |l / (q : ℤ)| ≤ (q : ℤ) * |l / (q : ℤ)| := by
          have hnn : 0 ≤ |l / (q : ℤ)| := abs_nonneg _
          calc |l / (q : ℤ)| = 1 * |l / (q : ℤ)| := (one_mul _).symm
            _ ≤ (q : ℤ) * |l / (q : ℤ)| := mul_le_mul_of_nonneg_right (by omega) hnn
        have hBval : B = (M : ℤ) + (q : ℤ) + 1 := by dsimp [B]
        have h2 : |l / (q : ℤ)| ≤ B := by linarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · have := abs_le.mp h2; linarith
        · have := abs_le.mp h2; linarith
        · rw [← hl_eq]; exact hlS
      · intro l1 hl1 l2 hl2 heq
        rw [hdecomp_of_mem l1 hl1, hdecomp_of_mem l2 hl2, heq]
      · intro j hj
        obtain ⟨hjI, hjS⟩ := Finset.mem_filter.mp hj
        refine ⟨(b : ℤ) + (q : ℤ) * j, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨hjS, ?_⟩
          have hmod : ((b : ℤ) + (q : ℤ) * j) % (q : ℤ) = (b : ℤ) := by
            rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hbZ0 hbZq]
          have h0 : 0 ≤ ((b : ℤ) + (q : ℤ) * j) % (q : ℤ) := Int.emod_nonneg _ (by omega)
          have hcast : ((bf ((b : ℤ) + (q : ℤ) * j) : ℕ) : ℤ) = ((b : ℤ) + (q : ℤ) * j) % (q : ℤ) := Int.toNat_of_nonneg h0
          have hb' : ((bf ((b : ℤ) + (q : ℤ) * j) : ℕ) : ℤ) = (b : ℤ) := by rw [hcast, hmod]
          exact_mod_cast hb'
        · rw [mul_comm (q : ℤ) j, Int.add_mul_ediv_right (b : ℤ) j (by omega)]
          rw [Int.ediv_eq_zero_of_lt hbZ0 hbZq, zero_add]
      · intro l hl
        conv_lhs => rw [hdecomp_of_mem l hl]
    have hchi : ∀ j : ℤ, g ((b : ℤ) + (q : ℤ) * j) = χ ((b : ℕ) : ZMod q) * f ((b : ℝ) + (q : ℝ) * (j : ℝ)) := by
      intro j
      have hmod : (((b : ℤ) + (q : ℤ) * j : ℤ) : ZMod q) = ((b : ℕ) : ZMod q) := by
        push_cast
        simp
      have hcast : (((b : ℤ) + (q : ℤ) * j : ℤ) : ℝ) = (b : ℝ) + (q : ℝ) * (j : ℝ) := by
        push_cast; ring
      simp only [g]
      rw [hmod, hcast]
    have htsum_ext : ∑ j ∈ Jb, f ((b : ℝ) + (q : ℝ) * (j : ℝ)) = ∑' j : ℤ, f ((b : ℝ) + (q : ℝ) * (j : ℝ)) := by
      symm
      apply tsum_eq_sum (s := Jb)
      intro j hj
      have hBval : (B : ℝ) = ((M + q + 1 : ℕ) : ℝ) := by dsimp [B]; push_cast; rfl
      have hbabs : |(b : ℝ)| ≤ (q : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg b)]
        have := (Finset.mem_range.mp hb)
        have : (b : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt this
        linarith
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have htri : ∀ j : ℤ, |(b : ℝ) + (q : ℝ) * (j : ℝ)| ≥ (q : ℝ) * |(j : ℝ)| - |(b : ℝ)| := by
        intro j
        have h := abs_sub_abs_le_abs_sub ((q : ℝ) * (j : ℝ)) (-(b : ℝ))
        rw [abs_neg] at h
        have heq : |(q : ℝ) * (j : ℝ) - (-(b : ℝ))| = |(b : ℝ) + (q : ℝ) * (j : ℝ)| := by
          ring_nf
        rw [heq, abs_mul, abs_of_pos hqRpos] at h
        exact h
      by_cases hI : j ∈ Finset.Icc (-B) B
      · have hSnot : (b : ℤ) + (q : ℤ) * j ∉ S := by
          intro hmem
          exact hj (Finset.mem_filter.mpr ⟨hI, hmem⟩)
        have habs : (M : ℝ) < |(((b : ℤ) + (q : ℤ) * j : ℤ) : ℝ)| := by
          have hl' : (M : ℤ) < |(b : ℤ) + (q : ℤ) * j| := by
            by_contra hle
            have hle' : |(b : ℤ) + (q : ℤ) * j| ≤ (M : ℤ) := le_of_not_gt hle
            have := neg_abs_le ((b : ℤ) + (q : ℤ) * j)
            have := le_abs_self ((b : ℤ) + (q : ℤ) * j)
            exact hSnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hcast : ((|(b : ℤ) + (q : ℤ) * j| : ℤ) : ℝ) = |(((b : ℤ) + (q : ℤ) * j : ℤ) : ℝ)| := Int.cast_abs
          have hl'R : (M : ℝ) < ((|(b : ℤ) + (q : ℤ) * j| : ℤ) : ℝ) := by exact_mod_cast hl'
          simpa [hcast] using hl'R
        have hcast : (((b : ℤ) + (q : ℤ) * j : ℤ) : ℝ) = (b : ℝ) + (q : ℝ) * (j : ℝ) := by
          push_cast; ring
        rw [hcast] at habs
        exact hM _ habs
      · have hB : ((M + q + 1 : ℕ) : ℝ) < |(j : ℝ)| := by
          have hj' : B < |j| := by
            by_contra hle
            have hle' : |j| ≤ B := le_of_not_gt hle
            obtain ⟨hj1, hj2⟩ := abs_le.mp hle'
            exact hI (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hcast : ((|j| : ℤ) : ℝ) = |(j : ℝ)| := Int.cast_abs
          have hj'R : (B : ℝ) < ((|j| : ℤ) : ℝ) := by exact_mod_cast hj'
          rwa [hcast, hBval] at hj'R
        have hqj : |(j : ℝ)| ≤ (q : ℝ) * |(j : ℝ)| := by
          calc |(j : ℝ)| = 1 * |(j : ℝ)| := (one_mul _).symm
            _ ≤ (q : ℝ) * |(j : ℝ)| := mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
        have hMq : ((M + q + 1 : ℕ) : ℝ) = (M : ℝ) + (q : ℝ) + 1 := by push_cast; ring
        have hbig : (M : ℝ) < |(b : ℝ) + (q : ℝ) * (j : ℝ)| := by
          have := htri j
          linarith [hB, hqj, hbabs, hq1, hMq]
        exact hM _ hbig
    have hcont_h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun v : ℝ => f ((b : ℝ) + (q : ℝ) * v)) := hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have hsupp_h : HasCompactSupport (fun v : ℝ => f ((b : ℝ) + (q : ℝ) * v)) := hasCompactSupport_affine hfs hqRpos (b : ℝ)
    have hPS := smooth_sum_untwisted (fun v : ℝ => f ((b : ℝ) + (q : ℝ) * v)) hcont_h hsupp_h K hK
    have hint_eq : ∫ v : ℝ, f ((b : ℝ) + (q : ℝ) * v) = (((q : ℝ)⁻¹ : ℝ) : ℂ) * ∫ x : ℝ, f x := by
      have h := integral_affine_comp f hfs (b : ℝ) hqRpos
      simpa [Complex.real_smul] using h
    have hnorm_deriv : ∫ v : ℝ, ‖iteratedDeriv K (fun v : ℝ => f ((b : ℝ) + (q : ℝ) * v)) v‖ = (q : ℝ) ^ K * ((q : ℝ)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv K f x‖) := by
      have hderiv_fun : ∀ v : ℝ, iteratedDeriv K (fun v : ℝ => f ((b : ℝ) + (q : ℝ) * v)) v = (((q : ℝ) ^ K : ℝ) : ℂ) * iteratedDeriv K f ((b : ℝ) + (q : ℝ) * v) := by
        intro v
        exact iteratedDeriv_affine f hf (b : ℝ) (q : ℝ) K v
      have h1 : (fun v : ℝ => ‖iteratedDeriv K (fun v : ℝ => f ((b : ℝ) + (q : ℝ) * v)) v‖) = fun v : ℝ => (q : ℝ) ^ K * ‖iteratedDeriv K f ((b : ℝ) + (q : ℝ) * v)‖ := by
        funext v
        rw [hderiv_fun v, norm_mul]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [h1, MeasureTheory.integral_const_mul]
      congr 1
      have hG : HasCompactSupport (fun x : ℝ => ‖iteratedDeriv K f x‖) := (hasCompactSupport_iteratedDeriv hfs K).comp_left (g := fun z : ℂ => ‖z‖) (by simp)
      have h2 := integral_affine_comp (fun x : ℝ => ‖iteratedDeriv K f x‖) hG (b : ℝ) hqRpos
      simpa [smul_eq_mul] using h2
    have hnorm_deriv_eq : ∫ v : ℝ, ‖iteratedDeriv K (fun v : ℝ => f ((b : ℝ) + (q : ℝ) * v)) v‖ = (q : ℝ) ^ (K - 1) * ∫ x : ℝ, ‖iteratedDeriv K f x‖ := by
      rw [hnorm_deriv]
      have hK1 : 1 ≤ K := by omega
      have hpow : (q : ℝ) ^ K * (q : ℝ)⁻¹ = (q : ℝ) ^ (K - 1) := by
        obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
        rw [hm, pow_succ, mul_assoc, mul_inv_cancel₀ hqRpos.ne', mul_one]
        congr 1
      rw [← mul_assoc, hpow]
    have hbound_h : ‖∑' j : ℤ, f ((b : ℝ) + (q : ℝ) * (j : ℝ))‖ ≤ (q : ℝ)⁻¹ * ‖∫ x : ℝ, f x‖ + (q : ℝ) ^ (K - 1) * ∫ x : ℝ, ‖iteratedDeriv K f x‖ := by
      have htri := norm_add_le (∑' j : ℤ, f ((b : ℝ) + (q : ℝ) * (j : ℝ)) - ∫ v : ℝ, f ((b : ℝ) + (q : ℝ) * v)) (∫ v : ℝ, f ((b : ℝ) + (q : ℝ) * v))
      have h1 : ‖∑' j : ℤ, f ((b : ℝ) + (q : ℝ) * (j : ℝ))‖ ≤ ‖∑' j : ℤ, f ((b : ℝ) + (q : ℝ) * (j : ℝ)) - ∫ v : ℝ, f ((b : ℝ) + (q : ℝ) * v)‖ + ‖∫ v : ℝ, f ((b : ℝ) + (q : ℝ) * v)‖ := by
        simpa using htri
      have h2 : ‖∫ v : ℝ, f ((b : ℝ) + (q : ℝ) * v)‖ = (q : ℝ)⁻¹ * ‖∫ x : ℝ, f x‖ := by
        rw [hint_eq, norm_mul]
        have hcoef : ‖(((q : ℝ)⁻¹ : ℝ) : ℂ)‖ = (q : ℝ)⁻¹ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [hcoef]
      have hPS' := hPS
      rw [hnorm_deriv_eq] at hPS'
      linarith
    have hfiber_eq : ∑ l ∈ S.filter (fun l => bf l = b), g l = χ ((b : ℕ) : ZMod q) * ∑' j : ℤ, f ((b : ℝ) + (q : ℝ) * (j : ℝ)) := by
      rw [hreindex]
      calc ∑ j ∈ Jb, g ((b : ℤ) + (q : ℤ) * j) = ∑ j ∈ Jb, χ ((b : ℕ) : ZMod q) * f ((b : ℝ) + (q : ℝ) * (j : ℝ)) := Finset.sum_congr rfl (fun j _ => hchi j)
        _ = χ ((b : ℕ) : ZMod q) * ∑ j ∈ Jb, f ((b : ℝ) + (q : ℝ) * (j : ℝ)) := by
            rw [Finset.mul_sum]
        _ = χ ((b : ℕ) : ZMod q) * ∑' j : ℤ, f ((b : ℝ) + (q : ℝ) * (j : ℝ)) := by
            rw [htsum_ext]
    calc ‖∑ l ∈ S.filter (fun l => bf l = b), g l‖ = ‖χ ((b : ℕ) : ZMod q) * ∑' j : ℤ, f ((b : ℝ) + (q : ℝ) * (j : ℝ))‖ := by
          rw [hfiber_eq]
      _ ≤ ‖∑' j : ℤ, f ((b : ℝ) + (q : ℝ) * (j : ℝ))‖ := by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
      _ ≤ (q : ℝ)⁻¹ * ‖∫ x : ℝ, f x‖ + (q : ℝ) ^ (K - 1) * ∫ x : ℝ, ‖iteratedDeriv K f x‖ := hbound_h
  have hnorm_sum : ‖∑' l : ℤ, g l‖ ≤ ∑ b ∈ Finset.range q, ‖∑ l ∈ S.filter (fun l => bf l = b), g l‖ := by
    rw [htsum_fin, ← hfiber]
    exact norm_sum_le _ _
  calc ‖∑' l : ℤ, χ ((l : ℤ) : ZMod q) * f (l : ℝ)‖ = ‖∑' l : ℤ, g l‖ := rfl
    _ ≤ ∑ b ∈ Finset.range q, ‖∑ l ∈ S.filter (fun l => bf l = b), g l‖ := hnorm_sum
    _ ≤ ∑ _b ∈ Finset.range q, ((q : ℝ)⁻¹ * ‖∫ x : ℝ, f x‖ + (q : ℝ) ^ (K - 1) * ∫ x : ℝ, ‖iteratedDeriv K f x‖) := Finset.sum_le_sum hfiber_bound
    _ = (q : ℝ) * ((q : ℝ)⁻¹ * ‖∫ x : ℝ, f x‖ + (q : ℝ) ^ (K - 1) * ∫ x : ℝ, ‖iteratedDeriv K f x‖) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ‖∫ x : ℝ, f x‖ + (q : ℝ) ^ K * ∫ x : ℝ, ‖iteratedDeriv K f x‖ := by
        have hK1 : 1 ≤ K := by omega
        have hpow : (q : ℝ) * (q : ℝ) ^ (K - 1) = (q : ℝ) ^ K := by
          conv_rhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
        have hqinv : (q : ℝ) * (q : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hqRpos.ne'
        calc (q : ℝ) * ((q : ℝ)⁻¹ * ‖∫ x : ℝ, f x‖ + (q : ℝ) ^ (K - 1) * ∫ x : ℝ, ‖iteratedDeriv K f x‖) = ((q : ℝ) * (q : ℝ)⁻¹) * ‖∫ x : ℝ, f x‖ + ((q : ℝ) * (q : ℝ) ^ (K - 1)) * ∫ x : ℝ, ‖iteratedDeriv K f x‖ := by ring
          _ = 1 * ‖∫ x : ℝ, f x‖ + (q : ℝ) ^ K * ∫ x : ℝ, ‖iteratedDeriv K f x‖ := by
              rw [hqinv, hpow]
          _ = ‖∫ x : ℝ, f x‖ + (q : ℝ) ^ K * ∫ x : ℝ, ‖iteratedDeriv K f x‖ := by ring
private theorem h_iteratedDeriv_zero_of_lt_half (t : ℝ) (K : ℕ) {v : ℝ} (hv : v < 1 / 2) : iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) v = 0 := by
  have hev : (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) =ᶠ[nhds v]
      fun _ => (0 : ℂ) := by
    filter_upwards [isOpen_Iio.mem_nhds hv] with x hx
    simp [wt_zero_left (le_of_lt hx)]
  exact (hev.iteratedDeriv_eq K).trans (by simp)
private theorem h_iteratedDeriv_zero_of_two_lt (t : ℝ) (K : ℕ) {v : ℝ} (hv : 2 < v) : iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) v = 0 := by
  have hev : (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) =ᶠ[nhds v]
      fun _ => (0 : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with x hx
    simp [wt_zero_right (le_of_lt hx)]
  exact (hev.iteratedDeriv_eq K).trans (by simp)
private theorem h_iteratedDeriv_zero_of_le_half (t : ℝ) (K : ℕ) {v : ℝ} (hv : v ≤ 1 / 2) : iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) v = 0 := by
  rcases lt_or_eq_of_le hv with hlt | rfl
  · exact h_iteratedDeriv_zero_of_lt_half t K hlt
  · have hcont : Continuous (iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ))) := (h_contDiff t).continuous_iteratedDeriv K (by simp)
    have h1 : Tendsto (fun z : ℝ => iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) z) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) (1 / 2))) := (hcont.tendsto _).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z : ℝ => iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) z) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds (0 : ℂ)) := by
      have hev : (fun z : ℝ =>
          iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) z) =ᶠ[
            nhdsWithin (1 / 2) (Set.Iio (1 / 2))] fun _ => (0 : ℂ) := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact h_iteratedDeriv_zero_of_lt_half t K hz
      exact hev.tendsto
    exact tendsto_nhds_unique h1 h2
private theorem h_iteratedDeriv_zero_of_two_le (t : ℝ) (K : ℕ) {v : ℝ} (hv : 2 ≤ v) : iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) v = 0 := by
  rcases lt_or_eq_of_le hv with hlt | rfl
  · exact h_iteratedDeriv_zero_of_two_lt t K hlt
  · have hcont : Continuous (iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ))) := (h_contDiff t).continuous_iteratedDeriv K (by simp)
    have h1 : Tendsto (fun z : ℝ => iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) z) (nhdsWithin (2 : ℝ) (Set.Ioi 2)) (nhds (iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) 2)) := (hcont.tendsto _).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z : ℝ => iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) z) (nhdsWithin (2 : ℝ) (Set.Ioi 2)) (nhds (0 : ℂ)) := by
      have hev : (fun z : ℝ =>
          iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 x : ℂ)) z) =ᶠ[
            nhdsWithin (2 : ℝ) (Set.Ioi 2)] fun _ => (0 : ℂ) := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact h_iteratedDeriv_zero_of_two_lt t K hz
      exact hev.tendsto
    exact tendsto_nhds_unique h1 h2
private theorem fY_eq (Y : ℝ) (hY : 0 < Y) (t : ℝ) (u : ℝ) : (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ) = (Y : ℂ) ^ (-Thm4.half (-t)) * (((u / Y : ℝ) : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ)) := by
  by_cases hu : 0 < u
  · have hdiv : ((u / Y : ℝ) : ℂ) = (u : ℂ) / (Y : ℂ) := by push_cast; ring
    rw [hdiv, Complex.div_cpow_ofReal_nonneg hu.le hY.le]
    have hYne : (Y : ℂ) ^ (-Thm4.half (-t)) ≠ 0 := by
      apply Complex.cpow_ne_zero_iff.mpr
      left
      exact_mod_cast hY.ne'
    field_simp
  · have hu' : u ≤ 0 := le_of_not_gt hu
    have hzero : taper 1 (u / Y) = 0 := by
      apply wt_zero_left
      rw [div_le_iff₀ hY]
      nlinarith
    simp [hzero]
private theorem fY_contDiff (Y : ℝ) (hY : 0 < Y) (t : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ)) := by
  have hcomp : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ℝ => (((u / Y : ℝ) : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ))) := (h_contDiff t).comp (contDiff_id.div_const Y)
  have hmul : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ℝ => (Y : ℂ) ^ (-Thm4.half (-t)) * (((u / Y : ℝ) : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ))) := by
    simpa [smul_eq_mul] using ContDiff.const_smul ((Y : ℂ) ^ (-Thm4.half (-t))) hcomp
  have hfun : (fun u : ℝ => (Y : ℂ) ^ (-Thm4.half (-t)) * (((u / Y : ℝ) : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ))) = fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ) := by
    funext u
    exact (fY_eq Y hY t u).symm
  rw [← hfun]
  exact hmul
private theorem fY_hasCompactSupport (Y : ℝ) (hY : 0 < Y) (t : ℝ) : HasCompactSupport (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (Y / 2) (2 * Y)) isCompact_Icc
  intro u hu
  by_contra hnot
  rw [Set.mem_Icc, not_and_or] at hnot
  apply hu
  rcases hnot with h | h
  · have hz : taper 1 (u / Y) = 0 := by
      apply wt_zero_left
      rw [div_le_iff₀ hY]
      have := not_le.mp h
      linarith
    simp [hz]
  · have hz : taper 1 (u / Y) = 0 := by
      apply wt_zero_right
      rw [le_div_iff₀ hY]
      have := not_le.mp h
      linarith
    simp [hz]
private theorem fY_integral_norm_le (Y : ℝ) (hY : 0 < Y) (t : ℝ) (ht : 1 ≤ |t|) {W2 : ℝ} (hW20 : 0 ≤ W2) (hW2 : ∀ j ≤ 2, ∀ v : ℝ, |iteratedDeriv j (taper 1) v| ≤ W2) : ‖∫ u : ℝ, (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ)‖ ≤ Y ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2) := by
  let g : ℝ → ℂ := fun v => (v : ℂ) ^ (-Thm4.half (-t)) * (taper 1 v : ℂ)
  have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
  have hEq : (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ)) = fun u : ℝ => (Y : ℂ) ^ (-Thm4.half (-t)) * g (Y⁻¹ * u) := by
    funext u
    have h1 : Y⁻¹ * u = u / Y := by field_simp
    rw [h1]
    exact fY_eq Y hY t u
  have hcomp := integral_affine_comp g (h_hasCompactSupport t) 0 hYinv
  have hcomp' : ∫ u : ℝ, g (Y⁻¹ * u) = (Y : ℝ) • ∫ v : ℝ, g v := by
    simpa using hcomp
  have hInt : ∫ u : ℝ, (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ) = (Y : ℂ) ^ (-Thm4.half (-t)) * ∫ u : ℝ, g (Y⁻¹ * u) := by
    rw [hEq, MeasureTheory.integral_const_mul]
  rw [hInt, hcomp']
  have hmul : ‖(Y : ℂ) ^ (-Thm4.half (-t)) * ((Y : ℝ) • ∫ v : ℝ, g v)‖ = Y ^ (-(1 / 2 : ℝ)) * (Y * ‖∫ v : ℝ, g v‖) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY]
    have hre : (-Thm4.half (-t)).re = -(1 / 2 : ℝ) := by simp [Thm4.half]
    rw [hre, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  rw [hmul]
  have hdecay : ‖∫ v : ℝ, g v‖ ≤ 8 * W2 / t ^ 2 := h_integral_decay t ht hW20 (fun v => hW2 2 le_rfl v)
  have h1 : Y ^ (-(1 / 2 : ℝ)) * (Y * ‖∫ v : ℝ, g v‖) ≤ Y ^ (-(1 / 2 : ℝ)) * (Y * (8 * W2 / t ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hY.le _)
    exact mul_le_mul_of_nonneg_left hdecay hY.le
  have h2 : Y ^ (-(1 / 2 : ℝ)) * (Y * (8 * W2 / t ^ 2)) = Y ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2) := by
    have hpow : Y ^ (-(1 / 2 : ℝ)) * Y = Y ^ (1 / 2 : ℝ) := by
      calc Y ^ (-(1 / 2 : ℝ)) * Y = Y ^ (-(1 / 2 : ℝ)) * Y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = Y ^ (-(1 / 2 : ℝ) + 1) := by rw [Real.rpow_add hY]
        _ = Y ^ (1 / 2 : ℝ) := by congr 1; norm_num
    calc Y ^ (-(1 / 2 : ℝ)) * (Y * (8 * W2 / t ^ 2)) = (Y ^ (-(1 / 2 : ℝ)) * Y) * (8 * W2 / t ^ 2) := by ring
      _ = Y ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2) := by rw [hpow]
  linarith
private theorem fY_iteratedDeriv_eq (Y : ℝ) (hY : 0 < Y) (t : ℝ) (K : ℕ) (u : ℝ) : iteratedDeriv K (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ)) u = (Y : ℂ) ^ (-Thm4.half (-t)) * (((((Y : ℝ)⁻¹) ^ K : ℝ)) : ℂ) * iteratedDeriv K (fun v : ℝ => (v : ℂ) ^ (-Thm4.half (-t)) * (taper 1 v : ℂ)) (u / Y) := by
  let h : ℝ → ℂ := fun v => (v : ℂ) ^ (-Thm4.half (-t)) * (taper 1 v : ℂ)
  have hcd : ContDiff ℝ (↑(K : ℕ) : WithTop ℕ∞) h := (h_contDiff t).of_le (by simp)
  have hcont_g : ContDiffAt ℝ (↑(K : ℕ) : WithTop ℕ∞) (fun u : ℝ => h (Y⁻¹ * u)) u := (hcd.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hfun_eq : (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ)) = fun u : ℝ => (Y : ℂ) ^ (-Thm4.half (-t)) * h (Y⁻¹ * u) := by
    funext x
    have hx : Y⁻¹ * x = x / Y := by field_simp
    rw [hx]
    exact fY_eq Y hY t x
  have hcomp_eq := congrFun (iteratedDeriv_comp_const_smul (n := K) hcd (Y⁻¹)) u
  rw [hfun_eq, iteratedDeriv_const_mul ((Y : ℂ) ^ (-Thm4.half (-t))) hcont_g, hcomp_eq]
  rw [show Y⁻¹ * u = u / Y by field_simp]
  rw [Complex.real_smul]
  rw [mul_assoc]
private theorem fY_deriv_integral_le (Y : ℝ) (hY : 0 < Y) (t : ℝ) (K : ℕ) {W : ℝ} (hW0 : 0 ≤ W) (hW : ∀ j ≤ K, ∀ v : ℝ, |iteratedDeriv j (taper 1) v| ≤ W) : ∫ u : ℝ, ‖iteratedDeriv K (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ)) u‖ ≤ (8 * (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) * Y ^ ((1 / 2 : ℝ) - (K : ℝ)) := by
  let fY : ℝ → ℂ := fun u => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ)
  have hsupp : Function.support (fun u : ℝ => ‖iteratedDeriv K fY u‖) ⊆ Set.Ioc (Y / 4) (2 * Y) := by
    intro u hu
    rw [Set.mem_Ioc]
    by_contra hnot
    rw [not_and_or] at hnot
    simp only [Function.mem_support, ne_eq, norm_eq_zero] at hu
    apply hu
    rcases hnot with hc | hc
    · have hv : u / Y ≤ 1 / 2 := by rw [div_le_iff₀ hY]; linarith
      dsimp [fY]
      rw [fY_iteratedDeriv_eq Y hY t K u, h_iteratedDeriv_zero_of_le_half t K hv, mul_zero]
    · have hge : 2 ≤ u / Y := by rw [le_div_iff₀ hY]; linarith
      dsimp [fY]
      rw [fY_iteratedDeriv_eq Y hY t K u, h_iteratedDeriv_zero_of_two_le t K hge, mul_zero]
  have hsupp' : Function.support (fun u : ℝ => ‖iteratedDeriv K (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ)) u‖) ⊆ Set.Ioc (Y / 4) (2 * Y) := hsupp
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (f := fun u : ℝ => ‖iteratedDeriv K (fun u : ℝ => (u : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (u / Y) : ℂ)) u‖) hsupp']
  have hpoint : ∀ u ∈ Set.uIoc (Y / 4) (2 * Y), ‖iteratedDeriv K fY u‖ ≤ (Y ^ (-(1 / 2) - (K : ℝ) : ℝ)) * ((2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith : Y / 4 ≤ 2 * Y)] at hu
    obtain ⟨hu1, hu2⟩ := hu
    have hupos : 0 < u := by nlinarith
    have hEq := fY_iteratedDeriv_eq Y hY t K u
    have hnorm : ‖iteratedDeriv K fY u‖ = Y ^ (-(1 / 2 : ℝ)) * (Y ^ (-(K : ℝ))) * ‖iteratedDeriv K (fun v : ℝ => (v : ℂ) ^ (-Thm4.half (-t)) * (taper 1 v : ℂ)) (u / Y)‖ := by
      dsimp [fY]
      rw [hEq, norm_mul, norm_mul]
      have hre : (-Thm4.half (-t)).re = -(1 / 2 : ℝ) := by simp [Thm4.half]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY, hre]
      have hcoef : ‖((((Y : ℝ)⁻¹) ^ K : ℝ) : ℂ)‖ = Y ^ (-(K : ℝ)) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [show (-(K : ℝ)) = -((K : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hY.le, Real.rpow_natCast]
        simp [inv_pow]
      rw [hcoef]
    rw [hnorm]
    have hbound_v : ‖iteratedDeriv K (fun v : ℝ => (v : ℂ) ^ (-Thm4.half (-t)) * (taper 1 v : ℂ)) (u / Y)‖ ≤ (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W := by
      by_cases hvle : u / Y ≤ 1 / 2
      · rw [h_iteratedDeriv_zero_of_le_half t K hvle, norm_zero]
        positivity
      · by_cases hvge : 2 ≤ u / Y
        · rw [h_iteratedDeriv_zero_of_two_le t K hvge, norm_zero]
          positivity
        · push_neg at hvle hvge
          exact h_iteratedDeriv_bound t K hW (u / Y) hvle hvge
    have hcoef0 : 0 ≤ Y ^ (-(1 / 2 : ℝ)) * Y ^ (-(K : ℝ)) := by positivity
    calc Y ^ (-(1 / 2 : ℝ)) * Y ^ (-(K : ℝ)) * ‖iteratedDeriv K (fun v : ℝ => (v : ℂ) ^ (-Thm4.half (-t)) * (taper 1 v : ℂ)) (u / Y)‖ ≤ Y ^ (-(1 / 2 : ℝ)) * Y ^ (-(K : ℝ)) * ((2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) := mul_le_mul_of_nonneg_left hbound_v hcoef0
      _ = Y ^ (-(1 / 2) - (K : ℝ) : ℝ) * ((2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) := by
          rw [← Real.rpow_add hY]
          congr 2
  have hpoint' : ∀ u ∈ Set.uIoc (Y / 4) (2 * Y), ‖‖iteratedDeriv K fY u‖‖ ≤ (Y ^ (-(1 / 2) - (K : ℝ) : ℝ)) * ((2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) := by
    intro u hu
    have := hpoint u hu
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using this
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := Y / 4) (b := 2 * Y) (f := fun u : ℝ => ‖iteratedDeriv K fY u‖) (C := (Y ^ (-(1 / 2) - (K : ℝ) : ℝ)) * ((2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W)) hpoint'
  have habs : |2 * Y - Y / 4| = 7 * Y / 4 := by
    have hnn : 0 ≤ 2 * Y - Y / 4 := by linarith
    rw [abs_of_nonneg hnn]; ring
  rw [habs] at hint_le
  have hnorm_int : ‖∫ u in (Y / 4)..(2 * Y), ‖iteratedDeriv K fY u‖‖ = ∫ u in (Y / 4)..(2 * Y), ‖iteratedDeriv K fY u‖ := by
    apply Real.norm_of_nonneg
    exact intervalIntegral.integral_nonneg (by linarith) (fun u _ => norm_nonneg _)
  rw [hnorm_int] at hint_le
  have hS : 0 ≤ (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W := by positivity
  have hpow : Y ^ (-(1 / 2) - (K : ℝ) : ℝ) * Y = Y ^ ((1 / 2 : ℝ) - (K : ℝ)) := by
    calc Y ^ (-(1 / 2) - (K : ℝ) : ℝ) * Y = Y ^ (-(1 / 2) - (K : ℝ) : ℝ) * Y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = Y ^ ((-(1 / 2) - (K : ℝ)) + 1) := by rw [Real.rpow_add hY]
      _ = Y ^ ((1 / 2 : ℝ) - (K : ℝ)) := by congr 1; ring
  calc ∫ u in (Y / 4)..(2 * Y), ‖iteratedDeriv K fY u‖ ≤ (Y ^ (-(1 / 2) - (K : ℝ) : ℝ)) * ((2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) * (7 * Y / 4) := hint_le
    _ ≤ (Y ^ (-(1 / 2) - (K : ℝ) : ℝ)) * ((2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) * (2 * Y) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hY]
    _ = (2 * ((2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W)) * (Y ^ (-(1 / 2) - (K : ℝ) : ℝ) * Y) := by ring
    _ = (2 * ((2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W)) * Y ^ ((1 / 2 : ℝ) - (K : ℝ)) := by rw [hpow]
    _ ≤ (8 * (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) * Y ^ ((1 / 2 : ℝ) - (K : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY.le _)
        nlinarith [hS]
private theorem smooth_sum_fY_bound (q : ℕ) (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) (Y : ℝ) (hY : 0 < Y) (t : ℝ) (ht : 1 ≤ |t|) (K : ℕ) (hK : 2 ≤ K) {W2 W : ℝ} (hW20 : 0 ≤ W2) (hW2 : ∀ j ≤ 2, ∀ v : ℝ, |iteratedDeriv j (taper 1) v| ≤ W2) (hW0 : 0 ≤ W) (hW : ∀ j ≤ K, ∀ v : ℝ, |iteratedDeriv j (taper 1) v| ≤ W) : ‖∑' l : ℤ, χ ((l : ℤ) : ZMod q) * ((l : ℂ) ^ (-Thm4.half (-t)) * (taper 1 ((l : ℝ) / Y) : ℂ))‖ ≤ Y ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2) + (q : ℝ) ^ K * (8 * (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) * Y ^ ((1 / 2 : ℝ) - (K : ℝ)) := by
  have h := smooth_sum_twisted_bound q hq χ (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (x / Y) : ℂ)) (fY_contDiff Y hY t) (fY_hasCompactSupport Y hY t) K hK
  have h1 := fY_integral_norm_le Y hY t ht hW20 hW2
  have h2 := fY_deriv_integral_le Y hY t K hW0 hW
  have hqK0 : (0 : ℝ) ≤ (q : ℝ) ^ K := by positivity
  calc ‖∑' l : ℤ, χ ((l : ℤ) : ZMod q) * ((l : ℂ) ^ (-Thm4.half (-t)) * (taper 1 ((l : ℝ) / Y) : ℂ))‖ ≤ ‖∫ x : ℝ, (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (x / Y) : ℂ)‖ + (q : ℝ) ^ K * ∫ x : ℝ, ‖iteratedDeriv K (fun x : ℝ => (x : ℂ) ^ (-Thm4.half (-t)) * (taper 1 (x / Y) : ℂ)) x‖ := h
    _ ≤ Y ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2) + (q : ℝ) ^ K * ((8 * (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) * Y ^ ((1 / 2 : ℝ) - (K : ℝ))) := by
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hqK0)
    _ = Y ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2) + (q : ℝ) ^ K * (8 * (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) * Y ^ ((1 / 2 : ℝ) - (K : ℝ)) := by ring
private theorem ht_sum_divisors_Ioc_reindex (M : ℝ) (hM : 0 ≤ M) (g : ℕ → ℝ) {k : ℕ} (hk : k ≠ 0) : (∑ m ∈ k.divisors, if M < m ∧ (m : ℝ) ≤ 2 * M then g m else 0) = ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, if m ∣ k then g m else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · intro h
    rcases h with ⟨⟨hmk, hk'⟩, h1, h2⟩
    have hm0 : m ≠ 0 := (Nat.pos_of_dvd_of_pos hmk (Nat.pos_of_ne_zero hk')).ne'
    exact ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt' hm0).mpr h1, (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 * M)).mpr h2⟩, hmk⟩
  · intro h
    rcases h with ⟨hmI, hmk⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hmI
    have hm0 : m ≠ 0 := by omega
    exact ⟨⟨hmk, hk⟩, (Nat.floor_lt' hm0).mp h1, (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 * M)).mp h2⟩
private theorem ht_finiteConvolution_eq_dyadic_sum {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (a b r : ℕ → ℝ) {k : ℕ} (hk : k ≠ 0) : finiteConvolution M N a b r k = ∑ p ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, if p.1 * p.2 ∣ k then a p.1 * b p.2 * r (k / (p.1 * p.2)) else 0 := by
  unfold finiteConvolution
  have hinner : ∀ m : ℕ, (∑ n ∈ k.divisors, if M < m ∧ (m : ℝ) ≤ 2 * M ∧ N < n ∧ (n : ℝ) ≤ 2 * N ∧ m * n ∣ k
          then a m * b n * r (k / (m * n)) else 0) = if M < m ∧ (m : ℝ) ≤ 2 * M then
          ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, if n ∣ k then (if m * n ∣ k then a m * b n * r (k / (m * n)) else 0) else 0
        else 0 := by
    intro m
    by_cases hm : M < m ∧ (m : ℝ) ≤ 2 * M
    · rw [if_pos hm]
      have h1 : (∑ n ∈ k.divisors, if M < m ∧ (m : ℝ) ≤ 2 * M ∧ N < n ∧ (n : ℝ) ≤ 2 * N ∧ m * n ∣ k
            then a m * b n * r (k / (m * n)) else 0) = ∑ n ∈ k.divisors, if N < n ∧ (n : ℝ) ≤ 2 * N then (if m * n ∣ k then a m * b n * r (k / (m * n)) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        by_cases h : N < n ∧ (n : ℝ) ≤ 2 * N <;> by_cases hmn : m * n ∣ k <;>
          simp [hm, h, hmn]
      rw [h1]
      exact ht_sum_divisors_Ioc_reindex N hN _ hk
    · rw [if_neg hm]
      apply Finset.sum_eq_zero
      intro n _
      rw [if_neg]
      intro hc
      exact hm ⟨hc.1, hc.2.1⟩
  simp_rw [hinner]
  have h2 : (∑ m ∈ k.divisors, if M < m ∧ (m : ℝ) ≤ 2 * M then
        ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, if n ∣ k then (if m * n ∣ k then a m * b n * r (k / (m * n)) else 0) else 0
      else 0) = ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, if m ∣ k then
            ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, if n ∣ k then (if m * n ∣ k then a m * b n * r (k / (m * n)) else 0) else 0
          else 0 := ht_sum_divisors_Ioc_reindex M hM _ hk
  rw [h2, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hmk : m ∣ k
  · rw [if_pos hmk]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hnk : n ∣ k
    · rw [if_pos hnk]
    · rw [if_neg hnk]
      have hmn : ¬ m * n ∣ k := fun h => hnk (dvd_of_mul_left_dvd h)
      simp [hmn]
  · rw [if_neg hmk]
    symm
    apply Finset.sum_eq_zero
    intro n _
    have hmn : ¬ m * n ∣ k := fun h => hmk (dvd_of_mul_right_dvd h)
    rw [if_neg hmn]
private theorem ht_truncatedRough_eq_divisor_filter {n : ℕ} (hn : n ≠ 0) (z γ : ℝ) : truncatedRough n z γ = ∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ γ), if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hP : Thm2.primorialBelow z ≠ 0 := (primorial_squarefree z).ne_zero
  rw [← Finset.sum_filter]
  unfold truncatedRough
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, hn, hP, and_true]
  tauto
private theorem ht_section4Block_eq_dyadic_sum {x : ℝ} (hx : 0 < x) (ε m n : ℝ) (a b : ℝ → ℕ → ℝ) {k : ℕ} (hk : k ≠ 0) : section4Block ε m n a b x k = taper x k * ∑ p ∈ Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ ((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12)))), a x p.1 * b x p.2.1 * (ArithmeticFunction.moebius p.2.2 : ℝ) * (if p.1 * p.2.1 * p.2.2 ∣ k then 1 else 0) := by
  have hM0 : (0 : ℝ) ≤ x ^ m := Real.rpow_nonneg hx.le _
  have hN0 : (0 : ℝ) ≤ x ^ n := Real.rpow_nonneg hx.le _
  have hP : Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ))) ≠ 0 := (primorial_squarefree _).ne_zero
  unfold section4Block auxiliaryConvolution tapered
  dsimp only
  rw [ht_finiteConvolution_eq_dyadic_sum hM0 hN0 (a x) (b x) (fun l => truncatedRough l (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12))) hk]
  congr 1
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : i * j ∣ k
  · have hl : k / (i * j) ≠ 0 := by
      intro h0
      exact hk (by rw [← Nat.div_mul_cancel hij, h0, zero_mul])
    rw [if_pos hij, ht_truncatedRough_eq_divisor_filter hl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    have heq : d ∣ k / (i * j) ↔ i * j * d ∣ k := Nat.dvd_div_iff_mul_dvd hij
    by_cases h : i * j * d ∣ k
    · rw [if_pos (heq.mpr h), if_pos h]
      ring
    · rw [if_neg (mt heq.mp h), if_neg h]
      ring
  · rw [if_neg hij]
    symm
    apply Finset.sum_eq_zero
    intro d _
    have hnd : ¬ i * j * d ∣ k := fun h => hij ((dvd_mul_right (i * j) d).trans h)
    simp [hnd]
private theorem ht_taper_eq_taper1 {x : ℝ} (t : ℕ) : taper x (t : ℝ) = taper 1 ((t : ℝ) / x) := by
  unfold taper
  simp only [div_one, one_mul]
private theorem ht_block_sum_reindex {x : ℝ} (hx : 1 < x) (ε m n : ℝ) (a b : ℝ → ℕ → ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s)) = ∑ p ∈ Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ ((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12)))), (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) * (χ ((p.1 * p.2.1 * p.2.2 : ℕ) : ZMod q) * ((p.1 * p.2.1 * p.2.2 : ℕ) : ℂ) ^ (-s)) * (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 (((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s)) := by
  have hx0 : 0 < x := by linarith
  let S : Finset ℕ := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  let J : Finset ℕ := Finset.Icc 1 ⌊2 * x⌋₊
  let Z : ℝ := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let γ : ℝ := x ^ (ε / 12)
  let D : Finset ℕ := (Thm2.primorialBelow Z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ γ)
  let Pset : Finset (ℕ × ℕ × ℕ) := Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ D)
  let sp : ℕ × ℕ × ℕ → ℕ := fun p => p.1 * p.2.1 * p.2.2
  -- step 1: expand section4Block
  have hexp : (∑ k ∈ S, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s)) = ∑ k ∈ S, ∑ p ∈ Pset, (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) * (if sp p ∣ k then (1 : ℂ) else 0) * (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkpos : k ≠ 0 := by
      obtain ⟨h1, _⟩ := Finset.mem_Ioc.mp hk
      have : 0 ≤ ⌊x / 2⌋₊ := Nat.zero_le _
      omega
    rw [ht_section4Block_eq_dyadic_sum hx0 ε m n a b hkpos]
    simp only [Z, γ, D, Pset, sp]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr (M := ℂ) rfl
    intro p hp
    by_cases h : p.1 * p.2.1 * p.2.2 ∣ k
    · rw [if_pos h, if_pos h]
      simp only [Complex.ofReal_one, mul_one]
      ring
    · rw [if_neg h, if_neg h]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul]
  rw [hexp]
  -- step 2: interchange the k and p sums
  rw [Finset.sum_comm]
  -- step 3: inner k-sum for fixed p
  have hinner : ∀ p ∈ Pset, (∑ k ∈ S, (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) * (if sp p ∣ k then (1 : ℂ) else 0) * (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s)) = (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) * (χ ((sp p : ℕ) : ZMod q) * ((sp p : ℕ) : ℂ) ^ (-s)) * (∑ j ∈ J, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s)) := by
    intro p hp
    set r : ℕ := sp p with hrdef
    have hr1 : 1 ≤ r := by
      dsimp only [r, sp]
      have h1 : 1 ≤ p.1 := by
        have := (Finset.mem_Ioc.mp (Finset.mem_product.mp hp).1).1
        omega
      have h2 : 1 ≤ p.2.1 := by
        have := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1).1
        omega
      have h3 : 1 ≤ p.2.2 := by
        have hd := (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2
        have hdP := (Finset.mem_filter.mp hd).1
        exact Nat.pos_of_mem_divisors hdP
      have h12 : 1 ≤ p.1 * p.2.1 := Nat.mul_pos (by omega) (by omega)
      exact Nat.mul_pos (by omega) (by omega)
    have hr0 : r ≠ 0 := by omega
    -- rewrite the k-sum as a sum over S.filter (r ∣ ·)
    have hsp : sp p = r := hrdef.symm
    have hSf : (∑ k ∈ S, (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) * (if sp p ∣ k then (1 : ℂ) else 0) * (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s)) = (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) * ∑ k ∈ S.filter (fun k => r ∣ k), (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s) := by
      rw [hsp, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h : r ∣ k
      · rw [if_pos h, if_pos h]
        ring
      · rw [if_neg h, if_neg h]
        ring
    rw [hSf]
    -- show the j-sum can be restricted to J.filter
    have hJf : (∑ j ∈ J, χ (j : ZMod q) * (taper 1 ((r : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s)) = ∑ j ∈ J.filter (fun j => r * j ∈ S), χ (j : ZMod q) * (taper 1 ((r : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hjJ hjNot
      have hnotS : r * j ∉ S := fun h => hjNot (Finset.mem_filter.mpr ⟨hjJ, h⟩)
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjJ).1
      have hk1 : 1 ≤ r * j := Nat.mul_pos (by omega) (by omega)
      have hz : taper 1 ((r : ℝ) * j / x) = 0 := by
        by_cases hhalf : (r * j : ℕ) ≤ ⌊x / 2⌋₊
        · apply wt_zero_left
          have : ((r * j : ℕ) : ℝ) ≤ x / 2 := by
            calc ((r * j : ℕ) : ℝ) ≤ (⌊x / 2⌋₊ : ℝ) := by exact_mod_cast hhalf
              _ ≤ x / 2 := Nat.floor_le (by linarith)
          have he : (r : ℝ) * j / x = ((r * j : ℕ) : ℝ) / x := by push_cast; ring
          rw [he, div_le_iff₀ hx0]
          linarith
        · apply wt_zero_right
          have hgt : ⌊2 * x⌋₊ < r * j := by
            by_contra hle
            apply hnotS
            exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge hhalf, le_of_not_gt hle⟩
          have h2x : 2 * x ≤ ((r * j : ℕ) : ℝ) := by
            have h1 := Nat.lt_floor_add_one (2 * x)
            have h2 : ((⌊2 * x⌋₊ + 1 : ℕ) : ℝ) ≤ ((r * j : ℕ) : ℝ) := by
              exact_mod_cast hgt
            push_cast at h2 ⊢
            linarith
          have he : (r : ℝ) * j / x = ((r * j : ℕ) : ℝ) / x := by push_cast; ring
          rw [he, le_div_iff₀ hx0]
          exact h2x
      rw [hz]
      simp
    rw [hJf]
    -- bijection between J.filter and S.filter
    have hbij : (∑ j ∈ J.filter (fun j => r * j ∈ S), χ (r : ZMod q) * (r : ℂ) ^ (-s) * (χ (j : ZMod q) * (taper 1 ((r : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s))) = ∑ k ∈ S.filter (fun k => r ∣ k), (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s) := by
      refine Finset.sum_bij (fun j hj => r * j) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, dvd_mul_right r j⟩
      · intro j1 h1 j2 h2 heq
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) heq
      · intro k hk
        obtain ⟨hkS, hdvd⟩ := Finset.mem_filter.mp hk
        obtain ⟨j, rfl⟩ := hdvd
        have hj1 : 1 ≤ j := by
          obtain ⟨h1, _⟩ := Finset.mem_Ioc.mp hkS
          by_contra h0
          have : j = 0 := by omega
          rw [this, mul_zero] at h1
          exact absurd h1 (by omega)
        have hk2 : r * j ≤ ⌊2 * x⌋₊ := (Finset.mem_Ioc.mp hkS).2
        have hk4 : ((r * j : ℕ) : ℝ) ≤ 2 * x := by
          calc ((r * j : ℕ) : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast hk2
            _ ≤ 2 * x := Nat.floor_le (by positivity)
        have hj2 : j ≤ ⌊2 * x⌋₊ := by
          apply Nat.le_floor
          have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          have hjle : (j : ℝ) ≤ ((r * j : ℕ) : ℝ) := by
            rw [Nat.cast_mul]
            calc (j : ℝ) = 1 * (j : ℝ) := by ring
              _ ≤ (r : ℝ) * (j : ℝ) := mul_le_mul_of_nonneg_right hr1R (Nat.cast_nonneg j)
          linarith
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj2⟩, hkS⟩, rfl⟩
      · intro j hj
        have hrj : r * j ∈ S := (Finset.mem_filter.mp hj).2
        have hχ : χ (((r * j : ℕ) : ZMod q)) = χ (r : ZMod q) * χ (j : ZMod q) := by
          rw [Nat.cast_mul]; exact map_mul χ _ _
        have hcp : (((r * j : ℕ) : ℂ)) ^ (-s) = ((r : ℂ) ^ (-s)) * ((j : ℂ) ^ (-s)) := by
          have hcast : ((r * j : ℕ) : ℂ) = ((r : ℝ) : ℂ) * ((j : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg j) (-s)]
          simp only [Complex.ofReal_natCast]
        have htap : (taper x ((r * j : ℕ) : ℝ) : ℂ) = (taper 1 ((r : ℝ) * j / x) : ℂ) := by
          rw [ht_taper_eq_taper1 (x := x) (t := r * j)]
          congr 1; push_cast; ring
        rw [htap, hχ, hcp]
        ring
    rw [← hbij]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr (M := ℂ) rfl
    intro j hj
    ring
  -- assemble
  apply Finset.sum_congr rfl
  intro p hp
  simpa only [sp, J] using hinner p hp
private theorem hd_card_divisors_mul_le (a b : ℕ) : (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le
private theorem hd_divisor_pow_succ_le (r n : ℕ) : (n.divisors.card : ℝ) ^ (r + 1) ≤ ∑ d ∈ n.divisors, (d.divisors.card : ℝ) ^ r * ((n / d).divisors.card : ℝ) ^ r := by
  classical
  calc
    _ = ∑ d ∈ n.divisors, (n.divisors.card : ℝ) ^ r := by
      simp [pow_succ, mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      have hdn := Nat.dvd_of_mem_divisors hd
      have hτ : n.divisors.card ≤ d.divisors.card * (n / d).divisors.card := by
        calc
          _ = (d * (n / d)).divisors.card := by rw [Nat.mul_div_cancel' hdn]
          _ ≤ _ := hd_card_divisors_mul_le d (n / d)
      have hτR : (n.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * ((n / d).divisors.card : ℝ) := by
        exact_mod_cast hτ
      simpa only [mul_pow] using
        pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n.divisors.card) hτR r
private theorem hd_divisor_harmonic_recurrence (r M : ℕ) : (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ (r + 1) / n) ≤ (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ^ 2 := by
  classical
  let s := (Finset.Icc 1 M).sigma (fun n => n.divisors)
  let t := (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)
  let e : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  have hmul : ∀ p ∈ s, p.2 * (p.1 / p.2) = p.1 := by
    intro p hp
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
  have hinj : Set.InjOn e (s : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq he
    have hd : p.2 = q.2 := congrArg Prod.fst he
    have hquot : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd he
    have hn : p.1 = q.1 := by
      calc
        p.1 = p.2 * (p.1 / p.2) := (hmul p hp).symm
        _ = q.2 * (q.1 / q.2) := by rw [hquot, hd]
        _ = q.1 := hmul q hq
    exact Sigma.ext hn (heq_of_eq hd)
  have hmap : Finset.image e s ⊆ t := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hn := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
    have hd := (Finset.mem_sigma.mp hp).2
    have hqpos : 1 ≤ p.1 / p.2 := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro he
      have hh := hmul p hp
      rw [he, mul_zero] at hh
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans hn.2⟩, Finset.mem_Icc.mpr ⟨hqpos, (Nat.div_le_self _ _).trans hn.2⟩⟩
  have hsum : (∑ p ∈ s, (p.2.divisors.card : ℝ) ^ r * ((p.1 / p.2).divisors.card : ℝ) ^ r / p.1) ≤ ∑ p ∈ t, ((p.1.divisors.card : ℝ) ^ r / p.1) * ((p.2.divisors.card : ℝ) ^ r / p.2) := by
    apply Finset.sum_le_sum_of_injOn e hinj hmap
    · intro p hp
      dsimp only [e]
      rw [div_mul_div_comm, ← Nat.cast_mul, hmul p hp]
    · intro p hp hn
      positivity
  calc
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ (r + 1) / n)
        ≤ ∑ n ∈ Finset.Icc 1 M, (∑ d ∈ n.divisors, (d.divisors.card : ℝ) ^ r * ((n / d).divisors.card : ℝ) ^ r) / n := by
      apply Finset.sum_le_sum
      intro n hn
      exact div_le_div_of_nonneg_right (hd_divisor_pow_succ_le r n) (Nat.cast_nonneg _)
    _ = ∑ p ∈ s, (p.2.divisors.card : ℝ) ^ r * ((p.1 / p.2).divisors.card : ℝ) ^ r / p.1 := by
      simp_rw [Finset.sum_div]
      exact Finset.sum_sigma' _ _ _
    _ ≤ _ := hsum
    _ = (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ^ 2 := by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
private theorem hd_divisor_harmonic_log_bound (r M : ℕ) : (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ≤ (1 + Real.log M) ^ (2 ^ r) := by
  induction r with
  | zero =>
    simpa only [pow_zero, pow_one, one_div, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log M
  | succ r ih =>
    apply (hd_divisor_harmonic_recurrence r M).trans
    calc (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ^ 2 ≤ ((1 + Real.log M) ^ (2 ^ r)) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ = _ := by rw [← pow_mul, pow_succ]
private theorem hd_divisor_harmonic_log_bound_real {B : ℝ} (hB : 0 ≤ B) (M : ℕ) : (∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) ^ B) / (n : ℝ)) ≤ (1 + Real.log M) ^ (2 ^ ⌈B⌉₊) := by
  let r : ℕ := ⌈B⌉₊
  have hBr : B ≤ (r : ℝ) := by
    dsimp [r]
    exact Nat.le_ceil B
  have hMn : ∀ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) ^ B) / (n : ℝ) ≤ ((n.divisors.card : ℝ) ^ r) / (n : ℝ) := by
    intro n hn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := by omega
    have hcard : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩
    rw [← Real.rpow_natCast (n.divisors.card : ℝ) r]
    exact Real.rpow_le_rpow_of_exponent_le hcard hBr
  calc ∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) ^ B) / (n : ℝ) ≤ ∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) ^ r) / (n : ℝ) := Finset.sum_le_sum hMn
    _ ≤ (1 + Real.log M) ^ (2 ^ r) := hd_divisor_harmonic_log_bound r M
private theorem ht_finite_sum_eq_tsum {x : ℝ} (hx : 0 < x) (ε : ℝ) (m n : ℝ) (a b : ℝ → ℕ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (e : ℕ) (he : 1 ≤ e) : (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 ((e : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-Thm4.half (-t))) = ∑' l : ℤ, χ ((l : ℤ) : ZMod q) * ((l : ℂ) ^ (-Thm4.half (-t)) * (taper 1 ((l : ℝ) / (x / (e : ℝ))) : ℂ)) := by
  let N : ℕ := ⌊2 * x⌋₊
  let s : ℂ := -Thm4.half (-t)
  let term : ℤ → ℂ := fun l => χ ((l : ℤ) : ZMod q) * ((l : ℂ) ^ s * (taper 1 ((l : ℝ) / (x / (e : ℝ))) : ℂ))
  have hSsupp : ∀ l ∉ Finset.Icc (1 : ℤ) (N : ℤ), term l = 0 := by
    intro l hl
    have hnot := Finset.mem_Icc.not.mp hl
    rw [not_and_or] at hnot
    rcases hnot with hlow | hhigh
    · have hl0 : l ≤ 0 := by omega
      have hratio : (l : ℝ) / (x / (e : ℝ)) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg
        · exact_mod_cast hl0
        · positivity
      have hz : taper 1 ((l : ℝ) / (x / (e : ℝ))) = 0 := wt_zero_left (le_trans hratio (by norm_num))
      simp [term, hz]
    · have hgt : (N : ℤ) < l := by omega
      have hge1 : ((N : ℤ) + 1) ≤ l := by omega
      have hcastN1 : ((N : ℝ) + 1) ≤ (l : ℝ) := by exact_mod_cast hge1
      have hN2 : 2 * x < (N : ℝ) + 1 := Nat.lt_floor_add_one (2 * x)
      have hlx : 2 * x < (l : ℝ) := lt_of_lt_of_le hN2 hcastN1
      have hratio : 2 ≤ (l : ℝ) / (x / (e : ℝ)) := by
        have hxe : 0 < x / (e : ℝ) := by positivity
        rw [le_div_iff₀ hxe]
        have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
        have hdiv : 2 * (x / (e : ℝ)) ≤ 2 * x := by
          have h := div_le_self (by positivity : 0 ≤ 2 * x) he1
          calc 2 * (x / (e : ℝ)) = 2 * x / (e : ℝ) := by ring
            _ ≤ 2 * x := h
        linarith
      have hz : taper 1 ((l : ℝ) / (x / (e : ℝ))) = 0 := wt_zero_right hratio
      simp [term, hz]
  have htsum : ∑' l : ℤ, term l = ∑ l ∈ Finset.Icc (1 : ℤ) (N : ℤ), term l := tsum_eq_sum (s := Finset.Icc (1 : ℤ) (N : ℤ)) (fun l hl => hSsupp l hl)
  have hbij : ∑ l ∈ Finset.Icc (1 : ℤ) (N : ℤ), term l = ∑ j ∈ Finset.Icc 1 N, χ (j : ZMod q) * (taper 1 ((e : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-Thm4.half (-t)) := by
    refine Finset.sum_bij (fun l hl => l.toNat) ?_ ?_ ?_ ?_
    · intro l hl
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hl
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro l1 hl1 l2 hl2 heq
      obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hl1
      obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hl2
      have h1n : 0 ≤ l1 := by omega
      have h2n : 0 ≤ l2 := by omega
      rw [← Int.toNat_of_nonneg h1n, ← Int.toNat_of_nonneg h2n, heq]
    · intro j hj
      refine ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact_mod_cast (Finset.mem_Icc.mp hj).1
      · exact_mod_cast (Finset.mem_Icc.mp hj).2
      · exact Int.toNat_natCast j
    · intro l hl
      obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hl
      have hl0 : 0 ≤ l := by omega
      have hcast : ((l.toNat : ℕ) : ℤ) = l := Int.toNat_of_nonneg hl0
      simp only [term, s]
      conv_lhs => rw [← hcast]
      push_cast
      have he0 : (0 : ℝ) < e := by exact_mod_cast he
      have htcap : ((l.toNat : ℕ) : ℝ) / (x / (e : ℝ)) = (e : ℝ) * (l.toNat : ℕ) / x := by
        field_simp [hx.ne', he0.ne']
      rw [htcap]
      ring
  -- left side target
  rw [← hbij, ← htsum]
private lemma ht_rpow_le_mul_exp (B c : ℝ) (hB : 0 < B) (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → t ^ B ≤ K * Real.exp (c * t) := by
  set n := ⌈B⌉₊
  refine ⟨1 + n.factorial / c ^ n, by positivity, fun t ht => ?_⟩
  have hexp1 : 1 ≤ Real.exp (c * t) := Real.one_le_exp (by positivity)
  have hK1 : 1 ≤ 1 + n.factorial / c ^ n := by
    have : 0 ≤ (n.factorial : ℝ) / c ^ n := by positivity
    linarith
  rcases le_or_gt t 1 with ht1 | ht1
  · have : t ^ B ≤ 1 := Real.rpow_le_one ht ht1 hB.le
    nlinarith
  · have h1 : t ^ B ≤ t ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le (Nat.le_ceil B)
    rw [Real.rpow_natCast] at h1
    have h2 := Real.pow_div_factorial_le_exp (c * t) (by positivity) n
    have hcn : 0 < c ^ n := by positivity
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have h3 : t ^ n ≤ n.factorial / c ^ n * Real.exp (c * t) := by
      rw [mul_pow, div_le_iff₀ hf] at h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hcn]
      nlinarith
    have : 0 ≤ Real.exp (c * t) := (Real.exp_pos _).le
    nlinarith
theorem ht_eventually_log_rpow_mul_exp_neg (lam : ℝ) (hlam : 0 < lam) (p : ℝ) (hp : 0 < p) (N : ℝ) (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ x : ℝ in atTop, Real.log x ^ N * Real.exp (-lam * Real.log x ^ p) ≤ δ := by
  by_cases hN : N ≤ 0
  · set C₀ := max (-Real.log δ) 0 / lam with hC₀
    have hC0 : 0 ≤ C₀ := by
      have h1 : (0 : ℝ) ≤ max (-Real.log δ) 0 := le_max_right _ _
      rw [hC₀]; positivity
    have hC0eq : lam * C₀ = max (-Real.log δ) 0 := by
      rw [hC₀]; field_simp
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop (C₀ ^ ((1 : ℝ) / p))] with x hx hxB
    have hL0 : 0 < Real.log x := by linarith
    have htB : C₀ ≤ Real.log x ^ p := by
      rcases lt_or_eq_of_le hC0 with h | h
      · have h1 : (C₀ ^ ((1 : ℝ) / p)) ^ p = C₀ := by
          rw [← Real.rpow_mul h.le]
          have h2 : (1 : ℝ) / p * p = 1 := by field_simp
          rw [h2, Real.rpow_one]
        rw [← h1]
        exact Real.rpow_le_rpow (Real.rpow_nonneg h.le _) hxB hp.le
      · rw [← h]
        exact Real.rpow_nonneg hL0.le p
    have h1 : Real.log x ^ N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx hN
    have h2 : Real.exp (-lam * Real.log x ^ p) ≤ δ := by
      have h5 : -Real.log δ ≤ lam * Real.log x ^ p := by
        have h6 : -Real.log δ ≤ max (-Real.log δ) 0 := le_max_left _ _
        have h7 : lam * C₀ ≤ lam * Real.log x ^ p := mul_le_mul_of_nonneg_left htB hlam.le
        rw [hC0eq] at h7
        linarith
      calc Real.exp (-lam * Real.log x ^ p) ≤ Real.exp (Real.log δ) := by
            apply Real.exp_le_exp.mpr
            linarith
        _ = δ := Real.exp_log hδ
    calc Real.log x ^ N * Real.exp (-lam * Real.log x ^ p) ≤ 1 * δ := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
      _ = δ := one_mul δ
  · push_neg at hN
    obtain ⟨K, hK, hKle⟩ := ht_rpow_le_mul_exp (N / p) (lam / 2) (by positivity) (by positivity)
    set B := (lam / 2)⁻¹ * max (Real.log K - Real.log δ) 1 with hBdef
    have hBpos : 0 < B := by
      have h1 : 0 < (lam / 2)⁻¹ := by positivity
      have h2 : 0 < max (Real.log K - Real.log δ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      exact mul_pos h1 h2
    have hBB : (lam / 2) * B = max (Real.log K - Real.log δ) 1 := by
      rw [hBdef]; field_simp
    have hBk : Real.log K - Real.log δ ≤ (lam / 2) * B := by
      rw [hBB]; exact le_max_left _ _
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (B ^ ((1 : ℝ) / p))] with x hx
    have hBp : 0 < B ^ ((1 : ℝ) / p) := Real.rpow_pos_of_pos hBpos _
    have hL0 : 0 < Real.log x := lt_of_lt_of_le hBp hx
    have ht0 : 0 ≤ Real.log x ^ p := Real.rpow_nonneg hL0.le p
    have htB : B ≤ Real.log x ^ p := by
      have h1 : (B ^ ((1 : ℝ) / p)) ^ p = B := by
        rw [← Real.rpow_mul hBpos.le]
        have h2 : (1 : ℝ) / p * p = 1 := by field_simp
        rw [h2, Real.rpow_one]
      rw [← h1]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hBpos.le _) hx hp.le
    have hLN : Real.log x ^ N = (Real.log x ^ p) ^ (N / p) := by
      rw [← Real.rpow_mul hL0.le]
      congr 1
      have hp' : p ≠ 0 := hp.ne'
      field_simp
    rw [hLN]
    have h1 : (Real.log x ^ p) ^ (N / p) ≤ K * Real.exp ((lam / 2) * (Real.log x ^ p)) := hKle _ ht0
    have hexp : Real.exp ((lam / 2) * (Real.log x ^ p)) * Real.exp (-lam * Real.log x ^ p) = Real.exp (-(lam / 2) * (Real.log x ^ p)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hBk2 : Real.log K - Real.log δ ≤ (lam / 2) * (Real.log x ^ p) := by
      have hpos : (0 : ℝ) ≤ lam / 2 := by positivity
      calc Real.log K - Real.log δ ≤ (lam / 2) * B := hBk
        _ ≤ (lam / 2) * (Real.log x ^ p) := mul_le_mul_of_nonneg_left htB hpos
    have h2 : Real.exp (-(lam / 2) * (Real.log x ^ p)) ≤ Real.exp (-(Real.log K - Real.log δ)) := by
      apply Real.exp_le_exp.mpr
      linarith
    calc (Real.log x ^ p) ^ (N / p) * Real.exp (-lam * Real.log x ^ p) ≤ (K * Real.exp ((lam / 2) * (Real.log x ^ p))) * Real.exp (-lam * Real.log x ^ p) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = K * Real.exp (-(lam / 2) * (Real.log x ^ p)) := by rw [mul_assoc, hexp]
      _ ≤ K * Real.exp (-(Real.log K - Real.log δ)) := mul_le_mul_of_nonneg_left h2 hK.le
      _ = δ := by
          rw [neg_sub, Real.exp_sub, Real.exp_log hK, Real.exp_log hδ]
          field_simp
private theorem section4Block_gap_factors {ε m n x q t e A : ℝ} (hx1 : 1 ≤ x) (hε : ε < 1 / 10) (hreg : max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775) (hq : q ≤ Real.log x ^ A) (ht : |t| ≤ x ^ ((0.45 - 2 * ε / 3) / 2)) (he1 : 1 ≤ e) (he : e ≤ 4 * x ^ (m + n + ε / 12)) : q * (1 + |t|) * e / x ≤ 8 * Real.log x ^ A * x ^ (-(ε / 4)) := by
  have hx0 : 0 < x := by linarith
  have hmn : m + n ≤ (0.775 : ℝ) := by
    have h1 : m ≤ max (0.45 : ℝ) m := le_max_right _ _
    have h2 : n ≤ max (0.225 : ℝ) n := le_max_right _ _
    linarith
  have hc0 : 0 ≤ (0.45 - 2 * ε / 3) / 2 := by linarith
  have hxpow1 : (1 : ℝ) ≤ x ^ ((0.45 - 2 * ε / 3) / 2) := Real.one_le_rpow hx1 hc0
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h1 : q * (1 + |t|) ≤ Real.log x ^ A * (2 * x ^ ((0.45 - 2 * ε / 3) / 2)) := by
    apply mul_le_mul hq ?_ (by positivity) (by positivity)
    linarith [ht, hxpow1]
  have he0 : 0 ≤ e := by linarith
  have h2 : q * (1 + |t|) * e ≤ (Real.log x ^ A * (2 * x ^ ((0.45 - 2 * ε / 3) / 2))) * (4 * x ^ (m + n + ε / 12)) := mul_le_mul h1 he he0 (mul_nonneg (Real.rpow_nonneg hL0 A) (by positivity))
  have hLA0 : 0 ≤ Real.log x ^ A := Real.rpow_nonneg hL0 A
  have h3 : (Real.log x ^ A * (2 * x ^ ((0.45 - 2 * ε / 3) / 2))) * (4 * x ^ (m + n + ε / 12)) / x ≤ 8 * Real.log x ^ A * x ^ (-(ε / 4)) := by
    have hgap := section4Block_lower_t_length_gap (ε := ε) (m := m) (n := n) (x := x) hx1 hreg
    have hgap' : x ^ ((0.45 - 2 * ε / 3) / 2) ≤ x ^ (1 - m - n - ε / 12) * x ^ (-(ε / 4)) := by
      have h4 : x ^ ((0.45 - 2 * ε / 3) / 2) * x ^ (ε / 4) * x ^ (-(ε / 4)) ≤ x ^ (1 - m - n - ε / 12) * x ^ (-(ε / 4)) := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hx0.le _)
      have hcancel : x ^ (ε / 4) * x ^ (-(ε / 4)) = 1 := by
        rw [← Real.rpow_add hx0]
        rw [show (ε / 4) + (-(ε / 4)) = 0 by ring, Real.rpow_zero]
      rwa [mul_assoc, hcancel, mul_one] at h4
    have hstep : (Real.log x ^ A * (2 * x ^ ((0.45 - 2 * ε / 3) / 2))) * (4 * x ^ (m + n + ε / 12)) / x = 8 * Real.log x ^ A * (x ^ ((0.45 - 2 * ε / 3) / 2) * x ^ (m + n + ε / 12 - 1)) := by
      have hxi : x ^ (m + n + ε / 12) / x = x ^ (m + n + ε / 12 - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx0]
        congr 1
      calc (Real.log x ^ A * (2 * x ^ ((0.45 - 2 * ε / 3) / 2))) * (4 * x ^ (m + n + ε / 12)) / x = 8 * Real.log x ^ A * (x ^ ((0.45 - 2 * ε / 3) / 2) * (x ^ (m + n + ε / 12) / x)) := by ring
        _ = 8 * Real.log x ^ A * (x ^ ((0.45 - 2 * ε / 3) / 2) * x ^ (m + n + ε / 12 - 1)) := by rw [hxi]
    rw [hstep]
    have hle2 : x ^ ((0.45 - 2 * ε / 3) / 2) * x ^ (m + n + ε / 12 - 1) ≤ x ^ (-(ε / 4)) := by
      calc x ^ ((0.45 - 2 * ε / 3) / 2) * x ^ (m + n + ε / 12 - 1) ≤ (x ^ (1 - m - n - ε / 12) * x ^ (-(ε / 4))) * x ^ (m + n + ε / 12 - 1) := mul_le_mul_of_nonneg_right hgap' (Real.rpow_nonneg hx0.le _)
        _ = (x ^ (1 - m - n - ε / 12) * x ^ (m + n + ε / 12 - 1)) * x ^ (-(ε / 4)) := by ring
        _ = x ^ ((1 - m - n - ε / 12) + (m + n + ε / 12 - 1)) * x ^ (-(ε / 4)) := by
              rw [Real.rpow_add hx0]
        _ = x ^ (-(ε / 4)) := by
              rw [show (1 - m - n - ε / 12) + (m + n + ε / 12 - 1) = 0 by ring, Real.rpow_zero, one_mul]
    exact mul_le_mul_of_nonneg_left hle2 (by positivity)
  exact (div_le_div_of_nonneg_right h2 hx0.le).trans h3
private theorem ht_D_factor_bound {x ε : ℝ} (hx4 : 4 ≤ x) (hε0 : 0 < ε) (hε : ε < 1 / 10) : (∑ d ∈ (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12)), (1 : ℝ) / (d : ℝ)) ≤ 2 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact le_trans Real.exp_one_lt_d9.le (by linarith)
  let γ : ℝ := x ^ (ε / 12)
  have hγ1 : 1 ≤ γ := Real.one_le_rpow (by linarith) (by positivity)
  have hfloor1 : 1 ≤ ⌊γ⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact hγ1
  let D : Finset ℕ := (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => (d : ℝ) ≤ γ)
  have hDsub : D ⊆ Finset.Icc 1 ⌊γ⌋₊ := by
    intro d hd
    obtain ⟨hddiv, hdγ⟩ := Finset.mem_filter.mp hd
    have hpos : 1 ≤ d := Nat.pos_of_mem_divisors hddiv
    have hle : d ≤ ⌊γ⌋₊ := by
      apply Nat.le_floor
      exact_mod_cast hdγ
    exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
  have hsum_le : ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 ⌊γ⌋₊, (1 : ℝ) / (d : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hDsub (fun d hd _ => by positivity)
  have hharm : ∑ d ∈ Finset.Icc 1 ⌊γ⌋₊, (1 : ℝ) / (d : ℝ) = (harmonic ⌊γ⌋₊ : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro d hd
    simp [one_div]
  have hlog : Real.log (⌊γ⌋₊ : ℝ) ≤ (ε / 12) * Real.log x := by
    have hle : (⌊γ⌋₊ : ℝ) ≤ γ := Nat.floor_le (by positivity)
    calc Real.log (⌊γ⌋₊ : ℝ) ≤ Real.log γ := Real.log_le_log (by exact_mod_cast hfloor1) hle
      _ = Real.log (x ^ (ε / 12)) := rfl
      _ = (ε / 12) * Real.log x := Real.log_rpow hx0 _
  calc ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 ⌊γ⌋₊, (1 : ℝ) / (d : ℝ) := hsum_le
    _ = (harmonic ⌊γ⌋₊ : ℝ) := hharm
    _ ≤ 1 + Real.log (⌊γ⌋₊ : ℝ) := harmonic_le_one_add_log ⌊γ⌋₊
    _ ≤ 1 + (ε / 12) * Real.log x := by linarith
    _ ≤ 2 * Real.log x := by nlinarith
private theorem ht_dyadic_factor_bound {x a : ℝ} (hx1 : 1 ≤ x) (hL1 : 1 ≤ Real.log x) (ha0 : 0 ≤ a) (ha55 : a ≤ 0.55) {B : ℝ} (hB : 0 ≤ B) : (∑ k ∈ Finset.Ioc ⌊x ^ a⌋₊ ⌊2 * x ^ a⌋₊, ((k.divisors.card : ℝ) ^ B) / (k : ℝ)) ≤ (3 * Real.log x) ^ (2 ^ ⌈B⌉₊) := by
  have hx0 : 0 < x := by linarith
  let M : ℕ := ⌊2 * x ^ a⌋₊
  have hxapos : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have hM1 : 1 ≤ M := by
    apply Nat.le_floor
    push_cast
    have : 1 ≤ x ^ a := Real.one_le_rpow hx1 ha0
    nlinarith
  have hsub : Finset.Ioc ⌊x ^ a⌋₊ ⌊2 * x ^ a⌋₊ ⊆ Finset.Icc 1 M := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hnonneg : ∀ k ∈ Finset.Icc 1 M, 0 ≤ ((k.divisors.card : ℝ) ^ B) / (k : ℝ) := by
    intro k hk
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  have hmoment := hd_divisor_harmonic_log_bound_real hB M
  have hMx : (M : ℝ) ≤ 2 * x ^ a := Nat.floor_le (by positivity)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hlogM : Real.log (M : ℝ) ≤ Real.log 2 + a * Real.log x := by
    calc Real.log (M : ℝ) ≤ Real.log (2 * x ^ a) := Real.log_le_log hMpos hMx
      _ = Real.log 2 + a * Real.log x := by
          rw [Real.log_mul (by norm_num) hxapos.ne', Real.log_rpow hx0]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hbase : 1 + Real.log (M : ℝ) ≤ 3 * Real.log x := by
    have h1 : 1 + Real.log (M : ℝ) ≤ 1 + (1 + a * Real.log x) := by linarith
    have h2 : a * Real.log x ≤ 0.55 * Real.log x := mul_le_mul_of_nonneg_right ha55 (by linarith)
    nlinarith
  have hbase0 : 0 ≤ 1 + Real.log (M : ℝ) := by
    have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
    linarith
  calc ∑ k ∈ Finset.Ioc ⌊x ^ a⌋₊ ⌊2 * x ^ a⌋₊, ((k.divisors.card : ℝ) ^ B) / (k : ℝ) ≤ ∑ k ∈ Finset.Icc 1 M, ((k.divisors.card : ℝ) ^ B) / (k : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk hnot => hnonneg k hk)
    _ ≤ (1 + Real.log (M : ℝ)) ^ (2 ^ ⌈B⌉₊) := hmoment
    _ ≤ (3 * Real.log x) ^ (2 ^ ⌈B⌉₊) := pow_le_pow_left₀ hbase0 hbase _
private theorem ht_Pset_sum_bound {x : ℝ} (hx4 : 4 ≤ x) {ε m n : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 10) (hm : 0 ≤ m) (hn : 0 ≤ n) (hreg : max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775) {a b : ℝ → ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) : (∑ p ∈ Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ ((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12)))), |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ)) ≤ (3 * Real.log x) ^ (2 * 2 ^ ⌈B⌉₊ + 1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact le_trans Real.exp_one_lt_d9.le (by linarith)
  have hm55 : m ≤ 0.55 := by
    have h1 : max (0.45 : ℝ) m ≤ 0.775 - max (0.225 : ℝ) n := by linarith
    have h2 : (0.225 : ℝ) ≤ max (0.225 : ℝ) n := le_max_left _ _
    have h3 : m ≤ max (0.45 : ℝ) m := le_max_right _ _
    linarith
  have hn55 : n ≤ 0.325 := by
    have h1 : max (0.225 : ℝ) n ≤ 0.775 - max (0.45 : ℝ) m := by linarith
    have h2 : (0.45 : ℝ) ≤ max (0.45 : ℝ) m := le_max_left _ _
    have h3 : n ≤ max (0.225 : ℝ) n := le_max_right _ _
    linarith
  let Mset : Finset ℕ := Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊
  let Nset : Finset ℕ := Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊
  let Dset : Finset ℕ := (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12))
  let Pset : Finset (ℕ × ℕ × ℕ) := Mset ×ˢ (Nset ×ˢ Dset)
  have hposM : ∀ k ∈ Mset, 1 ≤ k := by
    intro k hk
    have := (Finset.mem_Ioc.mp hk).1
    omega
  have hposN : ∀ k ∈ Nset, 1 ≤ k := by
    intro k hk
    have := (Finset.mem_Ioc.mp hk).1
    omega
  have hposD : ∀ k ∈ Dset, 1 ≤ k := by
    intro k hk
    exact Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk).1
  have hterm : ∀ p ∈ Pset, |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) ≤ ((p.1.divisors.card : ℝ) ^ B / (p.1 : ℝ)) * ((p.2.1.divisors.card : ℝ) ^ B / (p.2.1 : ℝ)) * (1 / (p.2.2 : ℝ)) := by
    intro p hp
    have hp1 : p.1 ∈ Mset := (Finset.mem_product.mp hp).1
    have hp2 : p.2.1 ∈ Nset := (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1
    have hpd : p.2.2 ∈ Dset := (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2
    have h1 : |a x p.1| ≤ (p.1.divisors.card : ℝ) ^ B := ha x p.1
    have h2 : |b x p.2.1| ≤ (p.2.1.divisors.card : ℝ) ^ B := hb x p.2.1
    have hμ : |(ArithmeticFunction.moebius p.2.2 : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.2.2)
    have hp1pos : (0 : ℝ) < p.1 := by exact_mod_cast hposM p.1 hp1
    have hp2pos : (0 : ℝ) < p.2.1 := by exact_mod_cast hposN p.2.1 hp2
    have hpdpos : (0 : ℝ) < p.2.2 := by exact_mod_cast hposD p.2.2 hpd
    have hnum : |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| ≤ (p.1.divisors.card : ℝ) ^ B * (p.2.1.divisors.card : ℝ) ^ B := by
      calc |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| ≤ ((p.1.divisors.card : ℝ) ^ B * (p.2.1.divisors.card : ℝ) ^ B) * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) hμ (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hden : ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) = (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) := by
      push_cast; ring
    rw [hden]
    calc |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| / ((p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ)) ≤ ((p.1.divisors.card : ℝ) ^ B * (p.2.1.divisors.card : ℝ) ^ B) / ((p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ)) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((p.1.divisors.card : ℝ) ^ B / (p.1 : ℝ)) * ((p.2.1.divisors.card : ℝ) ^ B / (p.2.1 : ℝ)) * (1 / (p.2.2 : ℝ)) := by
          field_simp
  have hsum_le := Finset.sum_le_sum hterm
  have hfac : (∑ p ∈ Pset, ((p.1.divisors.card : ℝ) ^ B / (p.1 : ℝ)) * ((p.2.1.divisors.card : ℝ) ^ B / (p.2.1 : ℝ)) * (1 / (p.2.2 : ℝ))) = (∑ m' ∈ Mset, (m'.divisors.card : ℝ) ^ B / (m' : ℝ)) * (∑ n' ∈ Nset, (n'.divisors.card : ℝ) ^ B / (n' : ℝ)) * (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)) := by
    simp only [Pset, Finset.sum_product]
    calc ∑ m' ∈ Mset, ∑ n' ∈ Nset, ∑ d ∈ Dset, ((m'.divisors.card : ℝ) ^ B / (m' : ℝ)) * ((n'.divisors.card : ℝ) ^ B / (n' : ℝ)) * (1 / (d : ℝ)) = ∑ m' ∈ Mset, ((m'.divisors.card : ℝ) ^ B / (m' : ℝ)) * ((∑ n' ∈ Nset, (n'.divisors.card : ℝ) ^ B / (n' : ℝ)) * (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ))) := by
          apply Finset.sum_congr rfl
          intro m' hm'
          calc ∑ n' ∈ Nset, ∑ d ∈ Dset, ((m'.divisors.card : ℝ) ^ B / (m' : ℝ)) * ((n'.divisors.card : ℝ) ^ B / (n' : ℝ)) * (1 / (d : ℝ)) = ∑ n' ∈ Nset, ((m'.divisors.card : ℝ) ^ B / (m' : ℝ)) * ((n'.divisors.card : ℝ) ^ B / (n' : ℝ)) * (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)) := by
                  apply Finset.sum_congr rfl
                  intro n' hn'
                  rw [Finset.mul_sum]
            _ = (∑ n' ∈ Nset, ((m'.divisors.card : ℝ) ^ B / (m' : ℝ)) * ((n'.divisors.card : ℝ) ^ B / (n' : ℝ))) * (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)) := by
                  rw [Finset.sum_mul]
            _ = ((m'.divisors.card : ℝ) ^ B / (m' : ℝ)) * ((∑ n' ∈ Nset, (n'.divisors.card : ℝ) ^ B / (n' : ℝ)) * (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ))) := by
                  rw [← Finset.mul_sum]; ring
      _ = (∑ m' ∈ Mset, (m'.divisors.card : ℝ) ^ B / (m' : ℝ)) * ((∑ n' ∈ Nset, (n'.divisors.card : ℝ) ^ B / (n' : ℝ)) * (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ))) := by
          rw [← Finset.sum_mul]
      _ = (∑ m' ∈ Mset, (m'.divisors.card : ℝ) ^ B / (m' : ℝ)) * (∑ n' ∈ Nset, (n'.divisors.card : ℝ) ^ B / (n' : ℝ)) * (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)) := by ring
  have hM := ht_dyadic_factor_bound hx1 hL1 hm hm55 hB
  have hN := ht_dyadic_factor_bound hx1 hL1 hn (by linarith) hB
  have hD := ht_D_factor_bound hx4 hε0 hε
  have hM0 : 0 ≤ ∑ m' ∈ Mset, (m'.divisors.card : ℝ) ^ B / (m' : ℝ) := Finset.sum_nonneg (fun k hk => by
      exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
  have hN0 : 0 ≤ ∑ n' ∈ Nset, (n'.divisors.card : ℝ) ^ B / (n' : ℝ) := Finset.sum_nonneg (fun k hk => by
      exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
  have hD0 : 0 ≤ ∑ d ∈ Dset, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg (fun k hk => by positivity)
  have hL0 : 0 ≤ 3 * Real.log x := by linarith
  calc ∑ p ∈ Pset, |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| / ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) ≤ ∑ p ∈ Pset, ((p.1.divisors.card : ℝ) ^ B / (p.1 : ℝ)) * ((p.2.1.divisors.card : ℝ) ^ B / (p.2.1 : ℝ)) * (1 / (p.2.2 : ℝ)) := hsum_le
    _ = (∑ m' ∈ Mset, (m'.divisors.card : ℝ) ^ B / (m' : ℝ)) * (∑ n' ∈ Nset, (n'.divisors.card : ℝ) ^ B / (n' : ℝ)) * (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)) := hfac
    _ ≤ (3 * Real.log x) ^ (2 ^ ⌈B⌉₊) * ((3 * Real.log x) ^ (2 ^ ⌈B⌉₊) * (3 * Real.log x)) := by
        have hMN : (∑ m' ∈ Mset, (m'.divisors.card : ℝ) ^ B / (m' : ℝ)) * (∑ n' ∈ Nset, (n'.divisors.card : ℝ) ^ B / (n' : ℝ)) ≤ (3 * Real.log x) ^ (2 ^ ⌈B⌉₊) * (3 * Real.log x) ^ (2 ^ ⌈B⌉₊) := mul_le_mul hM hN hN0 (by positivity)
        have hD2 : (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)) ≤ 3 * Real.log x := by linarith
        have := mul_le_mul hMN hD2 hD0 (by positivity)
        simpa only [mul_assoc] using this
    _ = (3 * Real.log x) ^ (2 * 2 ^ ⌈B⌉₊ + 1) := by
        rw [← pow_succ]
        rw [← pow_add]
        congr 1
        omega
private theorem ht_sep_card_le {T : ℝ} (hT : 1 ≤ T) {S : Finset ℝ} (hS : ∀ t ∈ S, T / 2 ≤ t ∧ t ≤ T) (hsep : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) : (S.card : ℝ) ≤ T + 1 := by
  have hpos : ∀ t ∈ S, 0 ≤ t := fun t ht => by
    have h := (hS t ht).1
    linarith
  have himg : Set.MapsTo (fun t : ℝ => ⌊t⌋) (↑S : Set ℝ) (↑(Finset.Icc (0 : ℤ) ⌊T⌋) : Set ℤ) := by
    intro t ht
    have htS : t ∈ S := ht
    have h0 : 0 ≤ t := hpos t htS
    have hle : t ≤ T := (hS t htS).2
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨by rw [← Int.natCast_floor_eq_floor h0]; exact_mod_cast Nat.zero_le _, le_trans (Int.floor_le_floor hle) (by simp)⟩
  have hinj : Set.InjOn (fun t : ℝ => ⌊t⌋) (↑S : Set ℝ) := by
    intro t ht u hu heq
    by_contra hne
    have h1 := hsep t ht u hu hne
    have h2 : |t - u| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor heq
    linarith
  have hcard := Finset.card_le_card_of_injOn (fun t : ℝ => ⌊t⌋) himg hinj
  have hcard' : (S.card : ℝ) ≤ ((Finset.Icc (0 : ℤ) ⌊T⌋).card : ℝ) := by exact_mod_cast hcard
  have hIcc : (Finset.Icc (0 : ℤ) ⌊T⌋).card = (⌊T⌋ + 1).toNat := by
    rw [Int.card_Icc]; simp
  have hnn : (0 : ℤ) ≤ ⌊T⌋ + 1 := by
    have h := Int.floor_le_floor hT
    have h1 : (1 : ℤ) ≤ ⌊T⌋ := by simpa using h
    omega
  have htoNat : ((⌊T⌋ + 1).toNat : ℝ) ≤ T + 1 := by
    have hEq : ((⌊T⌋ + 1).toNat : ℝ) = (⌊T⌋ : ℝ) + 1 := by
      have h2 : (((⌊T⌋ + 1).toNat : ℤ) : ℝ) = ((⌊T⌋ + 1 : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hnn)
      have h3 : ((⌊T⌋ + 1 : ℤ) : ℝ) = (⌊T⌋ : ℝ) + 1 := by push_cast; ring
      exact h2.trans h3
    rw [hEq]
    have hle : (⌊T⌋ : ℝ) ≤ T := Int.floor_le T
    linarith
  calc (S.card : ℝ) ≤ ((Finset.Icc (0 : ℤ) ⌊T⌋).card : ℝ) := hcard'
    _ = ((⌊T⌋ + 1).toNat : ℝ) := by rw [hIcc]
    _ ≤ T + 1 := htoNat
private theorem ht_sep_sum_inv_sq_le {T : ℝ} (hT : 1 ≤ T) {S : Finset ℝ} (hS : ∀ t ∈ S, T / 2 ≤ t ∧ t ≤ T) (hsep : ∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) : (∑ t ∈ S, 1 / t ^ 2) ≤ 8 / T := by
  have hcard := ht_sep_card_le hT hS hsep
  have hT0 : 0 < T := by linarith
  have hterm : ∀ t ∈ S, 1 / t ^ 2 ≤ 4 / T ^ 2 := by
    intro t ht
    have ht1 : T / 2 ≤ t := (hS t ht).1
    have hsq : (T / 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht1 2
    have h1 : 1 / t ^ 2 ≤ 1 / (T / 2) ^ 2 := one_div_le_one_div_of_le (by positivity) hsq
    have h2 : (1 : ℝ) / (T / 2) ^ 2 = 4 / T ^ 2 := by field_simp; norm_num
    linarith
  calc (∑ t ∈ S, 1 / t ^ 2) ≤ ∑ t ∈ S, 4 / T ^ 2 := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (4 / T ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T + 1) * (4 / T ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 / T + 4 / T ^ 2 := by field_simp
    _ ≤ 8 / T := by
        have h1 : 4 / T ^ 2 ≤ 4 / T := by
          apply div_le_div_of_nonneg_left (by norm_num) hT0
          nlinarith
        have h2 : (4 : ℝ) / T + 4 / T = 8 / T := by ring
        linarith
private lemma ht_rpow_neg_half_mul_div_rpow_half {x e : ℝ} (hx : 0 < x) (he : 0 < e) : e ^ (-(1 / 2 : ℝ)) * (x / e) ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) / e := by
  have hsq : e ^ (1 / 2 : ℝ) * e ^ (1 / 2 : ℝ) = e := by
    rw [← Real.rpow_add he]; norm_num
  rw [Real.div_rpow hx.le he.le, Real.rpow_neg he.le]
  calc (e ^ (1 / 2 : ℝ))⁻¹ * (x ^ (1 / 2 : ℝ) / e ^ (1 / 2 : ℝ)) = x ^ (1 / 2 : ℝ) * (e ^ (1 / 2 : ℝ) * e ^ (1 / 2 : ℝ))⁻¹ := by
        rw [div_eq_mul_inv]; ring
    _ = x ^ (1 / 2 : ℝ) * e⁻¹ := by rw [hsq]
    _ = x ^ (1 / 2 : ℝ) / e := (div_eq_mul_inv _ _).symm
private lemma ht_twisted_factor {x e Y q t W : ℝ} {K : ℕ} (hx : 0 < x) (he : 0 < e) (hY : Y = x / e) : e ^ (-(1 / 2 : ℝ)) * ((q ^ K) * (8 * (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) * Y ^ ((1 / 2 : ℝ) - (K : ℝ))) = (x ^ (1 / 2 : ℝ) / e) * (8 * (2 : ℝ) ^ (2 * K + 1) * W) * ((K + 1 : ℝ) * q * (1 + |t|) * e / x) ^ K := by
  have hYpos : 0 < Y := by rw [hY]; positivity
  have h1 : Y ^ ((1 / 2 : ℝ) - (K : ℝ)) = Y ^ (1 / 2 : ℝ) / Y ^ K := by
    rw [Real.rpow_sub hYpos, Real.rpow_natCast]
  have h2 : e ^ (-(1 / 2 : ℝ)) * Y ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) / e := by
    rw [hY]; exact ht_rpow_neg_half_mul_div_rpow_half hx he
  have hbase : ((K + 1 : ℝ) * q * (1 + |t|)) / Y = (K + 1 : ℝ) * q * (1 + |t|) * e / x := by
    rw [hY, div_div_eq_mul_div]
  have h3 : (q ^ K) * ((K + 1 : ℝ) * (1 + |t|)) ^ K = ((K + 1 : ℝ) * q * (1 + |t|)) ^ K := by
    rw [← mul_pow]; congr 1; ring
  calc e ^ (-(1 / 2 : ℝ)) * ((q ^ K) * (8 * (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) * Y ^ ((1 / 2 : ℝ) - (K : ℝ))) = (e ^ (-(1 / 2 : ℝ)) * Y ^ (1 / 2 : ℝ)) * (8 * (2 : ℝ) ^ (2 * K + 1) * W) * (((q ^ K) * ((K + 1 : ℝ) * (1 + |t|)) ^ K) / Y ^ K) := by
        rw [h1]; ring
    _ = (x ^ (1 / 2 : ℝ) / e) * (8 * (2 : ℝ) ^ (2 * K + 1) * W) * (((K + 1 : ℝ) * q * (1 + |t|)) ^ K / Y ^ K) := by rw [h2, h3]
    _ = (x ^ (1 / 2 : ℝ) / e) * (8 * (2 : ℝ) ^ (2 * K + 1) * W) * (((K + 1 : ℝ) * q * (1 + |t|)) / Y) ^ K := by
        rw [div_pow]
    _ = (x ^ (1 / 2 : ℝ) / e) * (8 * (2 : ℝ) ^ (2 * K + 1) * W) * ((K + 1 : ℝ) * q * (1 + |t|) * e / x) ^ K := by rw [hbase]
private lemma ht_twisted_bound {x e Y q t W L ε A : ℝ} {K : ℕ} (hx : 0 < x) (he : 0 < e) (hY : Y = x / e) (hW : 0 ≤ W) (hL : 0 < L) (hx1 : 1 ≤ x) (hq0 : 0 ≤ q) (hgap : q * (1 + |t|) * e / x ≤ 8 * L ^ A * x ^ (-(ε / 4))) (hKeps : 2 ≤ (K : ℝ) * ε / 4) : e ^ (-(1 / 2 : ℝ)) * ((q ^ K) * (8 * (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) * Y ^ ((1 / 2 : ℝ) - (K : ℝ))) ≤ x ^ (1 / 2 : ℝ) / e * (8 * (2 : ℝ) ^ (2 * K + 1) * W * (8 * ((K : ℝ) + 1)) ^ K * L ^ ((K : ℝ) * A) * x ^ (-2 : ℝ)) := by
  rw [ht_twisted_factor hx he hY]
  have hbase0 : 0 ≤ (K + 1 : ℝ) * q * (1 + |t|) * e / x := by positivity
  have hstep : ((K + 1 : ℝ) * q * (1 + |t|) * e / x) ^ K ≤ (8 * ((K : ℝ) + 1) * L ^ A * x ^ (-(ε / 4))) ^ K := by
    apply pow_le_pow_left₀ hbase0
    calc (K + 1 : ℝ) * q * (1 + |t|) * e / x = ((K : ℝ) + 1) * (q * (1 + |t|) * e / x) := by ring
      _ ≤ ((K : ℝ) + 1) * (8 * L ^ A * x ^ (-(ε / 4))) := mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = 8 * ((K : ℝ) + 1) * L ^ A * x ^ (-(ε / 4)) := by ring
  have hstep2 : (8 * ((K : ℝ) + 1) * L ^ A * x ^ (-(ε / 4))) ^ K = (8 * ((K : ℝ) + 1)) ^ K * L ^ ((K : ℝ) * A) * x ^ ((-(ε / 4)) * (K : ℝ)) := by
    rw [mul_pow, mul_pow, mul_pow]
    congr 1
    · rw [← Real.rpow_natCast (L ^ A) K, ← Real.rpow_mul hL.le A (K : ℝ), mul_comm A (K : ℝ)]
    · rw [← Real.rpow_natCast (x ^ (-(ε / 4))) K, ← Real.rpow_mul hx.le (-(ε / 4)) (K : ℝ)]
  have hexp : x ^ ((-(ε / 4)) * (K : ℝ)) ≤ x ^ (-2 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have h2 : (K : ℝ) * ε / 4 = (ε / 4) * (K : ℝ) := by ring
    linarith
  calc (x ^ (1 / 2 : ℝ) / e) * (8 * (2 : ℝ) ^ (2 * K + 1) * W) * ((K + 1 : ℝ) * q * (1 + |t|) * e / x) ^ K ≤ (x ^ (1 / 2 : ℝ) / e) * (8 * (2 : ℝ) ^ (2 * K + 1) * W) * (8 * ((K : ℝ) + 1) * L ^ A * x ^ (-(ε / 4))) ^ K := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (x ^ (1 / 2 : ℝ) / e) * (8 * (2 : ℝ) ^ (2 * K + 1) * W) * ((8 * ((K : ℝ) + 1)) ^ K * L ^ ((K : ℝ) * A) * x ^ ((-(ε / 4)) * (K : ℝ))) := by rw [hstep2]
    _ ≤ (x ^ (1 / 2 : ℝ) / e) * (8 * (2 : ℝ) ^ (2 * K + 1) * W) * ((8 * ((K : ℝ) + 1)) ^ K * L ^ ((K : ℝ) * A) * x ^ (-2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = x ^ (1 / 2 : ℝ) / e * (8 * (2 : ℝ) ^ (2 * K + 1) * W * (8 * ((K : ℝ) + 1)) ^ K * L ^ ((K : ℝ) * A) * x ^ (-2 : ℝ)) := by ring
/-- LEAF: Lemma 10 for this block, the bound 3.9 over one dyadic shell of well spaced
heights. P0069 page 23 Lemma 10 with 3.37 and display 4.8, the grouping 3.38; page 12 display 3.9; page 27,
the block as `M1 N L` summed over dyadic `D`. For every `T` and every finite one
separated set `S` of heights in the parent range and in `[T/2, T]`, the sum over `S` of
the block polynomial norms at `1/2 - i t` is `O (x^(1/2) (log x)^(-A))`, with the
parent threshold, region, coefficient and modulus hypotheses. Smaller than the
parent: no integral and one shell only. Not vacuous: met by the zero family.
Class: HARD -/
theorem leaf_section4Block_mean_value_negative_large_lower_t_well_spaced_shell
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n →
      max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
          ∀ T : ℝ, ∀ S : Finset ℝ,
            (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧ t ≤ x ^ ((0.45 - 2 * ε / 3) / 2) ∧ T / 2 ≤ t ∧ t ≤ T) →
            (∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) →
            (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half (-t)‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro ε hε hε10 m n hm hn hreg a b ha hb A hA
  set K : ℕ := ⌈8 / ε⌉₊ with hKdef
  have hK80 : (80 : ℝ) ≤ 8 / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hK2 : 2 ≤ K := by
    have h80R : (80 : ℝ) ≤ (K : ℝ) := by
      rw [hKdef]
      exact hK80.trans (Nat.le_ceil (8 / ε))
    have h80 : 80 ≤ K := by exact_mod_cast h80R
    omega
  have hKge : (8 : ℝ) / ε ≤ (K : ℝ) := by
    rw [hKdef]
    exact Nat.le_ceil (8 / ε)
  have hKε : 2 ≤ (K : ℝ) * ε / 4 := by
    have h8 : (8 : ℝ) ≤ (K : ℝ) * ε := by
      rw [div_le_iff₀ hε] at hKge
      linarith
    linarith
  obtain ⟨W2, hW20, hW2⟩ := wt_iteratedDeriv_bounded 2
  obtain ⟨W, hW0, hW⟩ := wt_iteratedDeriv_bounded K
  set R : ℕ := ⌈B⌉₊ with hRdef
  set P0 : ℝ := (3 : ℝ) ^ (2 * 2 ^ R + 1) with hP0def
  have hP00 : 0 ≤ P0 := by rw [hP0def]; positivity
  set CK : ℝ := 8 * (2 : ℝ) ^ (2 * K + 1) * W * (8 * ((K : ℝ) + 1)) ^ K with hCKdef
  have hCK0 : 0 ≤ CK := by rw [hCKdef]; positivity
  have hev1 : ∀ᶠ x : ℝ in atTop, Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ) + A) * Real.exp (-(1 : ℝ) * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 := ht_eventually_log_rpow_mul_exp_neg 1 (by norm_num) (1 / 3) (by norm_num) _ 1 (by norm_num)
  have hev2 : ∀ᶠ x : ℝ in atTop, Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ) + (K : ℝ) * A + A) * Real.exp (-(1 : ℝ) * Real.log x ^ (1 : ℝ)) ≤ 1 := ht_eventually_log_rpow_mul_exp_neg 1 (by norm_num) 1 (by norm_num) _ 1 (by norm_num)
  rw [Filter.eventually_atTop] at hev1 hev2
  obtain ⟨X1, hX1⟩ := hev1
  obtain ⟨X2, hX2⟩ := hev2
  refine ⟨max 1 (P0 * (64 * W2 + 4 * CK)), max (max X1 X2) 4, ?_⟩
  intro x hx q hq hqlog χ T S hS hsep
  have hxX1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx4 : 4 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact le_trans Real.exp_one_lt_d9.le (by linarith)
  have hL0 : 0 < Real.log x := by linarith
  haveI : NeZero q := ⟨by omega⟩
  let Dset : Finset ℕ := (Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12))
  let Mset : Finset ℕ := Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊
  let Nset : Finset ℕ := Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊
  let Pset : Finset (ℕ × ℕ × ℕ) := Mset ×ˢ (Nset ×ˢ Dset)
  let sp : ℕ × ℕ × ℕ → ℕ := fun p => p.1 * p.2.1 * p.2.2
  have hbound : ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t → t ≤ x ^ ((0.45 - 2 * ε / 3) / 2) → ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖ ≤ x ^ (1 / 2 : ℝ) * (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ)) := by
    intro t htlo hthi
    have hexp1 : (1 : ℝ) ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg hL0.le _)
    have ht1R : (1 : ℝ) ≤ t := by linarith
    have htpos : 0 < t := by linarith
    have htabs : 1 ≤ |t| := by rw [abs_of_pos htpos]; linarith
    have htle : |t| ≤ x ^ ((0.45 - 2 * ε / 3) / 2) := by
      rw [abs_of_pos htpos]; exact hthi
    have hreindex := ht_block_sum_reindex (x := x) (by linarith : 1 < x) ε m n a b q χ (Thm4.half (-t))
    have hF : (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)) = ∑ p ∈ Pset, (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) * (χ (((sp p : ℕ) : ZMod q)) * (((sp p : ℕ) : ℂ) ^ (-(Thm4.half (-t))))) * (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-(Thm4.half (-t)))) := by
      have hstep : (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)) = ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-(Thm4.half (-t))) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [div_eq_mul_inv, ← Complex.cpow_neg]
      rw [hstep, hreindex]
    rw [hF]
    have hpb : ∀ p ∈ Pset, ‖(a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) * (χ (((sp p : ℕ) : ZMod q)) * (((sp p : ℕ) : ℂ) ^ (-(Thm4.half (-t))))) * (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-(Thm4.half (-t))))‖ ≤ |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| / ((sp p : ℕ) : ℝ) * (x ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ))) := by
      intro p hp
      have hpM : p.1 ∈ Mset := (Finset.mem_product.mp hp).1
      have hpND : p.2 ∈ Nset ×ˢ Dset := (Finset.mem_product.mp hp).2
      have hpN : p.2.1 ∈ Nset := (Finset.mem_product.mp hpND).1
      have hpD : p.2.2 ∈ Dset := (Finset.mem_product.mp hpND).2
      have hpMpos : 0 < p.1 := by
        have hx1m : (1 : ℝ) ≤ x ^ m := Real.one_le_rpow hx1 hm
        have hfl : 1 ≤ ⌊x ^ m⌋₊ := by
          have h : ((1 : ℕ) : ℝ) ≤ x ^ m := by simpa using hx1m
          exact Nat.le_floor h
        have hlt := (Finset.mem_Ioc.mp hpM).1
        omega
      have hpNpos : 0 < p.2.1 := by
        have hx1n : (1 : ℝ) ≤ x ^ n := Real.one_le_rpow hx1 hn
        have hfl : 1 ≤ ⌊x ^ n⌋₊ := by
          have h : ((1 : ℕ) : ℝ) ≤ x ^ n := by simpa using hx1n
          exact Nat.le_floor h
        have hlt := (Finset.mem_Ioc.mp hpN).1
        omega
      have hpDpos : 0 < p.2.2 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hpD).1
      have he1 : 1 ≤ sp p := by
        simp only [sp]
        exact Nat.mul_pos (Nat.mul_pos hpMpos hpNpos) hpDpos
      have hsp0 : (0 : ℝ) < ((sp p : ℕ) : ℝ) := by exact_mod_cast he1
      have hmx : ((p.1 : ℕ) : ℝ) ≤ 2 * x ^ m := by
        have h := (Finset.mem_Ioc.mp hpM).2
        calc ((p.1 : ℕ) : ℝ) ≤ (⌊2 * x ^ m⌋₊ : ℝ) := by exact_mod_cast h
          _ ≤ 2 * x ^ m := Nat.floor_le (by positivity)
      have hnx : ((p.2.1 : ℕ) : ℝ) ≤ 2 * x ^ n := by
        have h := (Finset.mem_Ioc.mp hpN).2
        calc ((p.2.1 : ℕ) : ℝ) ≤ (⌊2 * x ^ n⌋₊ : ℝ) := by exact_mod_cast h
          _ ≤ 2 * x ^ n := Nat.floor_le (by positivity)
      have hdx : ((p.2.2 : ℕ) : ℝ) ≤ x ^ (ε / 12) := (Finset.mem_filter.mp hpD).2
      have he_le : ((sp p : ℕ) : ℝ) ≤ 4 * x ^ (m + n + ε / 12) := by
        have hsp : ((sp p : ℕ) : ℝ) = (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) := by
          simp only [sp]; push_cast; ring
        rw [hsp]
        have h3 : (0 : ℝ) ≤ (p.2.2 : ℝ) := Nat.cast_nonneg _
        have h12 : (p.1 : ℝ) * (p.2.1 : ℝ) ≤ (2 * x ^ m) * (2 * x ^ n) := mul_le_mul hmx hnx (Nat.cast_nonneg _) (by positivity)
        calc (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ) ≤ (2 * x ^ m) * (2 * x ^ n) * x ^ (ε / 12) := mul_le_mul h12 hdx h3 (by positivity)
          _ = 4 * x ^ (m + n + ε / 12) := by
              rw [Real.rpow_add hx0 (m + n) (ε / 12), Real.rpow_add hx0 m n]
              ring
      have hgap : ((q : ℝ)) * (1 + |t|) * ((sp p : ℕ) : ℝ) / x ≤ 8 * Real.log x ^ A * x ^ (-(ε / 4)) := by
        have he1R : (1 : ℝ) ≤ ((sp p : ℕ) : ℝ) := by exact_mod_cast he1
        exact section4Block_gap_factors (ε := ε) (m := m) (n := n) (x := x) (q := (q : ℝ)) (t := t) (e := ((sp p : ℕ) : ℝ)) (A := A) hx1 hε10 hreg hqlog htle he1R he_le
      have hinner_eq : (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-(Thm4.half (-t)))) = ∑' l : ℤ, χ ((l : ℤ) : ZMod q) * ((l : ℂ) ^ (-(Thm4.half (-t))) * (taper 1 ((l : ℝ) / (x / ((sp p : ℕ) : ℝ))) : ℂ)) := ht_finite_sum_eq_tsum hx0 ε m n a b χ t (sp p) he1
      have hYpos : 0 < x / ((sp p : ℕ) : ℝ) := by positivity
      have hsmooth := smooth_sum_fY_bound q hq χ (x / ((sp p : ℕ) : ℝ)) hYpos t htabs K hK2 hW20 hW2 hW0 hW
      have ha_norm : ‖(a x p.1 : ℂ)‖ = |a x p.1| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hb_norm : ‖(b x p.2.1 : ℂ)‖ = |b x p.2.1| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hmu_norm : ‖(ArithmeticFunction.moebius p.2.2 : ℂ)‖ = |(ArithmeticFunction.moebius p.2.2 : ℝ)| := by
        have hcast : (ArithmeticFunction.moebius p.2.2 : ℂ) = ((ArithmeticFunction.moebius p.2.2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have hchi_norm : ‖χ (((sp p : ℕ) : ZMod q))‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hpow_norm : ‖(((sp p : ℕ) : ℂ)) ^ (-(Thm4.half (-t)))‖ = ((sp p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hcast : (((sp p : ℕ) : ℂ)) = ((((sp p : ℕ) : ℝ) : ℂ)) := by push_cast; ring
        rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
        congr 1
        simp [Thm4.half]
      have hinner_bound : ((sp p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ‖∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-(Thm4.half (-t)))‖ ≤ x ^ (1 / 2 : ℝ) / ((sp p : ℕ) : ℝ) * (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ)) := by
        rw [hinner_eq]
        have hs : ((sp p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ‖∑' l : ℤ, χ ((l : ℤ) : ZMod q) * ((l : ℂ) ^ (-(Thm4.half (-t))) * (taper 1 ((l : ℝ) / (x / ((sp p : ℕ) : ℝ))) : ℂ))‖ ≤ ((sp p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((x / ((sp p : ℕ) : ℝ)) ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2) + (q : ℝ) ^ K * (8 * (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) * (x / ((sp p : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) - (K : ℝ))) := mul_le_mul_of_nonneg_left hsmooth (Real.rpow_nonneg hsp0.le (-(1 / 2 : ℝ)))
        calc ((sp p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ‖∑' l : ℤ, χ ((l : ℤ) : ZMod q) * ((l : ℂ) ^ (-(Thm4.half (-t))) * (taper 1 ((l : ℝ) / (x / ((sp p : ℕ) : ℝ))) : ℂ))‖ ≤ ((sp p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((x / ((sp p : ℕ) : ℝ)) ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2) + (q : ℝ) ^ K * (8 * (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) * (x / ((sp p : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) - (K : ℝ))) := hs
          _ = ((sp p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((x / ((sp p : ℕ) : ℝ)) ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2)) + ((sp p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ((q : ℝ) ^ K * (8 * (2 : ℝ) ^ (2 * K + 1) * ((K + 1 : ℝ) * (1 + |t|)) ^ K * W) * (x / ((sp p : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) - (K : ℝ))) := by ring
          _ ≤ x ^ (1 / 2 : ℝ) / ((sp p : ℕ) : ℝ) * (8 * W2 / t ^ 2) + x ^ (1 / 2 : ℝ) / ((sp p : ℕ) : ℝ) * (CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ)) := by
              apply add_le_add
              · rw [← mul_assoc, ht_rpow_neg_half_mul_div_rpow_half hx0 hsp0]
              · exact ht_twisted_bound (x := x) (e := ((sp p : ℕ) : ℝ)) (Y := x / ((sp p : ℕ) : ℝ)) (q := (q : ℝ)) (t := t) (W := W) (L := Real.log x) (ε := ε) (A := A) (K := K)
                  hx0 hsp0 rfl hW0 hL0 hx1 (Nat.cast_nonneg q) hgap hKε
          _ = x ^ (1 / 2 : ℝ) / ((sp p : ℕ) : ℝ) * (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ)) := by ring
      have hcoef_chain :
          ‖(a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) * (χ (((sp p : ℕ) : ZMod q)) * (((sp p : ℕ) : ℂ) ^ (-(Thm4.half (-t))))) * (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-(Thm4.half (-t))))‖ ≤ |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| / ((sp p : ℕ) : ℝ) * (x ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ))) := by
        calc ‖(a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) * (χ (((sp p : ℕ) : ZMod q)) * (((sp p : ℕ) : ℂ) ^ (-(Thm4.half (-t))))) * (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-(Thm4.half (-t))))‖ = ‖(a x p.1 : ℂ)‖ * ‖(b x p.2.1 : ℂ)‖ * ‖(ArithmeticFunction.moebius p.2.2 : ℂ)‖ * (‖χ (((sp p : ℕ) : ZMod q))‖ * ‖(((sp p : ℕ) : ℂ) ^ (-(Thm4.half (-t))))‖) * ‖∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-(Thm4.half (-t)))‖ := by
              simp only [Complex.norm_mul]
          _ = |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| * (‖χ (((sp p : ℕ) : ZMod q))‖ * ((sp p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * ‖∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-(Thm4.half (-t)))‖ := by
              rw [ha_norm, hb_norm, hmu_norm, hpow_norm]
          _ ≤ |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| * (1 * ((sp p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * ‖∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-(Thm4.half (-t)))‖ := by
              have hχp : ‖χ (((sp p : ℕ) : ZMod q))‖ * ((sp p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 * ((sp p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hchi_norm (Real.rpow_nonneg hsp0.le _)
              have hcoef : 0 ≤ |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχp hcoef) (norm_nonneg _)
          _ = |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| * ((sp p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * ‖∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-(Thm4.half (-t)))‖ := by ring
          _ ≤ |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| * (x ^ (1 / 2 : ℝ) / ((sp p : ℕ) : ℝ) * (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ))) := by
              have := mul_le_mul_of_nonneg_left hinner_bound (by positivity : (0 : ℝ) ≤ |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)|)
              simpa only [mul_assoc] using this
          _ = |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| / ((sp p : ℕ) : ℝ) * (x ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ))) := by ring
      exact hcoef_chain
    calc ‖∑ p ∈ Pset, (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) * (χ (((sp p : ℕ) : ZMod q)) * (((sp p : ℕ) : ℂ) ^ (-(Thm4.half (-t))))) * (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-(Thm4.half (-t))))‖ ≤ ∑ p ∈ Pset, ‖(a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) * (χ (((sp p : ℕ) : ZMod q)) * (((sp p : ℕ) : ℂ) ^ (-(Thm4.half (-t))))) * (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-(Thm4.half (-t))))‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Pset, |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| / ((sp p : ℕ) : ℝ) * (x ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ))) := Finset.sum_le_sum hpb
      _ = (∑ p ∈ Pset, |a x p.1| * |b x p.2.1| * |(ArithmeticFunction.moebius p.2.2 : ℝ)| / ((sp p : ℕ) : ℝ)) * (x ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ))) := by
            rw [Finset.sum_mul]
      _ ≤ (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (x ^ (1 / 2 : ℝ) * (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hP := ht_Pset_sum_bound (x := x) (ε := ε) (m := m) (n := n) (B := B)
              hx4 hε hε10 hm hn hreg hB ha hb
            simpa only [Pset, Mset, Nset, Dset, sp, R] using hP
      _ = x ^ (1 / 2 : ℝ) * (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ)) := by ring
  by_cases hSne : S.Nonempty
  · obtain ⟨t0, ht0⟩ := hSne
    have hT1 : 1 ≤ T := by
      have h1 : (1 : ℝ) ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg hL0.le _)
      have h2 := (hS t0 ht0).2.2.2
      have h3 := (hS t0 ht0).1
      linarith
    have hTpos : 0 < T := by linarith
    have hTlo : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ T := by
      have h := (hS t0 ht0).2.2.2
      have h' := (hS t0 ht0).1
      linarith
    have hcardS := ht_sep_card_le hT1 (fun t ht => ⟨(hS t ht).2.2.1, (hS t ht).2.2.2⟩) (fun t ht u hu htu => hsep t ht u hu htu)
    have hsum_sq := ht_sep_sum_inv_sq_le hT1 (fun t ht => ⟨(hS t ht).2.2.1, (hS t ht).2.2.2⟩) (fun t ht u hu htu => hsep t ht u hu htu)
    have hinvT : 1 / T ≤ Real.exp (-(Real.log x ^ (1 / 3 : ℝ))) := by
      have h := one_div_le_one_div_of_le (Real.exp_pos (Real.log x ^ (1 / 3 : ℝ))) hTlo
      rw [Real.exp_neg]
      simpa only [one_div] using h
    have hTx : T ≤ 2 * x := by
      have h1 : T / 2 ≤ t0 := (hS t0 ht0).2.2.1
      have h2 : t0 ≤ x ^ ((0.45 - 2 * ε / 3) / 2) := (hS t0 ht0).2.1
      have h3 : x ^ ((0.45 - 2 * ε / 3) / 2) ≤ x := by
        have hle : (0.45 - 2 * ε / 3) / 2 ≤ 1 := by linarith
        calc x ^ ((0.45 - 2 * ε / 3) / 2) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hle
          _ = x := Real.rpow_one x
      linarith
    have hsum_bd : (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤ x ^ (1 / 2 : ℝ) * (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (64 * W2 * Real.exp (-(Real.log x ^ (1 / 3 : ℝ))) + 4 * CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-1 : ℝ)) := by
      calc (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤ ∑ t ∈ S, x ^ (1 / 2 : ℝ) * (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ)) := Finset.sum_le_sum (fun t ht => hbound t (hS t ht).1 (hS t ht).2.1)
        _ = x ^ (1 / 2 : ℝ) * (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (8 * W2 * (∑ t ∈ S, 1 / t ^ 2) + (S.card : ℝ) * (CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ))) := by
              have hfact : (∑ t ∈ S, x ^ (1 / 2 : ℝ) * (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ))) = x ^ (1 / 2 : ℝ) * (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (∑ t ∈ S, (8 * W2 / t ^ 2 + CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ))) := by
                rw [Finset.mul_sum]
              rw [hfact]
              congr 1
              rw [Finset.sum_add_distrib]
              congr 1
              · rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro t ht
                ring
              · rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ x ^ (1 / 2 : ℝ) * (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (8 * W2 * (8 / T) + (T + 1) * (CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply add_le_add
              · exact mul_le_mul_of_nonneg_left hsum_sq (by positivity)
              · exact mul_le_mul_of_nonneg_right hcardS (by positivity)
        _ ≤ x ^ (1 / 2 : ℝ) * (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (64 * W2 * Real.exp (-(Real.log x ^ (1 / 3 : ℝ))) + 4 * CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-1 : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hfirst : 8 * W2 * (8 / T) ≤ 64 * W2 * Real.exp (-(Real.log x ^ (1 / 3 : ℝ))) := by
                have h1 : 8 * W2 * (8 / T) = 64 * W2 * (1 / T) := by ring
                rw [h1]
                exact mul_le_mul_of_nonneg_left hinvT (by positivity)
              have h2nd : (T + 1) * (CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ)) ≤ 4 * CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-1 : ℝ) := by
                have hT1le : (0 : ℝ) ≤ CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ) := by positivity
                have hle1 : T + 1 ≤ 4 * x := by linarith
                have hxpow : x ^ (-2 : ℝ) * x = x ^ (-1 : ℝ) := by
                  calc x ^ (-2 : ℝ) * x = x ^ (-2 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
                    _ = x ^ ((-2 : ℝ) + 1) := (Real.rpow_add hx0 (-2) 1).symm
                    _ = x ^ (-1 : ℝ) := by norm_num
                calc (T + 1) * (CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ)) ≤ (4 * x) * (CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_right hle1 hT1le
                  _ = 4 * CK * Real.log x ^ ((K : ℝ) * A) * (x ^ (-2 : ℝ) * x) := by ring
                  _ = 4 * CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-1 : ℝ) := by rw [hxpow]
              linarith
    have hfin1 : (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (64 * W2 * Real.exp (-(Real.log x ^ (1 / 3 : ℝ)))) ≤ P0 * (64 * W2) * Real.log x ^ (-A) := by
      have h1 := hX1 x hxX1
      have hexp_eq : Real.exp (-(1 : ℝ) * Real.log x ^ (1 / 3 : ℝ)) = Real.exp (-(Real.log x ^ (1 / 3 : ℝ))) := by congr 1; ring
      rw [hexp_eq] at h1
      have hpow : Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ) + A) = Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ)) * Real.log x ^ A := Real.rpow_add hL0 _ _
      rw [hpow] at h1
      have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL0 A
      have h2 : Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ)) * Real.exp (-(Real.log x ^ (1 / 3 : ℝ))) ≤ Real.log x ^ (-A) := by
        have h4 : Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ)) * Real.exp (-(Real.log x ^ (1 / 3 : ℝ))) = (Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ)) * Real.log x ^ A * Real.exp (-(Real.log x ^ (1 / 3 : ℝ)))) * (Real.log x ^ A)⁻¹ := by
          field_simp [hLA.ne']
        rw [h4, Real.rpow_neg hL0.le A]
        have hres := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hLA.le)
        simpa only [one_mul] using hres
      have h5 : Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ)) = (Real.log x) ^ (2 * 2 ^ R + 1) := by
        rw [Real.rpow_natCast]
      have h6 : (3 * Real.log x) ^ (2 * 2 ^ R + 1) = P0 * (Real.log x) ^ (2 * 2 ^ R + 1) := by
        rw [hP0def, mul_pow]
      calc (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (64 * W2 * Real.exp (-(Real.log x ^ (1 / 3 : ℝ)))) = P0 * (64 * W2) * ((Real.log x) ^ (2 * 2 ^ R + 1) * Real.exp (-(Real.log x ^ (1 / 3 : ℝ)))) := by
              rw [h6]; ring
        _ ≤ P0 * (64 * W2) * Real.log x ^ (-A) := by
              apply mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← h5]; exact h2
    have hfin2 : (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (4 * CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-1 : ℝ)) ≤ 4 * (P0 * CK) * Real.log x ^ (-A) := by
      have h1 := hX2 x hxX2
      have hpow : Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ) + (K : ℝ) * A + A) = Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ)) * Real.log x ^ ((K : ℝ) * A) * Real.log x ^ A := by
        rw [Real.rpow_add hL0, Real.rpow_add hL0]
      have hexp_eq : Real.exp (-(1 : ℝ) * Real.log x ^ (1 : ℝ)) = x ^ (-1 : ℝ) := by
        rw [Real.rpow_one, show -(1 : ℝ) * Real.log x = -Real.log x by ring, Real.exp_neg, Real.exp_log hx0, Real.rpow_neg_one]
      rw [hpow, hexp_eq] at h1
      have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL0 A
      have h2 : Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ)) * Real.log x ^ ((K : ℝ) * A) * x ^ (-1 : ℝ) ≤ Real.log x ^ (-A) := by
        have h4 : Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ)) * Real.log x ^ ((K : ℝ) * A) * x ^ (-1 : ℝ) = (Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ)) * Real.log x ^ ((K : ℝ) * A) * Real.log x ^ A * x ^ (-1 : ℝ)) * (Real.log x ^ A)⁻¹ := by
          field_simp [hLA.ne']
        rw [h4, Real.rpow_neg hL0.le A]
        have hres := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hLA.le)
        simpa only [one_mul] using hres
      have h5 : Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ)) = (Real.log x) ^ (2 * 2 ^ R + 1) := by
        rw [Real.rpow_natCast]
      calc (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (4 * CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-1 : ℝ)) = P0 * (4 * CK) * (Real.log x ^ (((2 * 2 ^ R + 1 : ℕ) : ℝ)) * Real.log x ^ ((K : ℝ) * A) * x ^ (-1 : ℝ)) := by
              rw [hP0def, h5]; ring
        _ ≤ P0 * (4 * CK) * Real.log x ^ (-A) := by
              apply mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact h2
        _ = 4 * (P0 * CK) * Real.log x ^ (-A) := by ring
    calc (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤ x ^ (1 / 2 : ℝ) * (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (64 * W2 * Real.exp (-(Real.log x ^ (1 / 3 : ℝ))) + 4 * CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-1 : ℝ)) := hsum_bd
      _ = x ^ (1 / 2 : ℝ) * ((3 * Real.log x) ^ (2 * 2 ^ R + 1) * (64 * W2 * Real.exp (-(Real.log x ^ (1 / 3 : ℝ)))) + (3 * Real.log x) ^ (2 * 2 ^ R + 1) * (4 * CK * Real.log x ^ ((K : ℝ) * A) * x ^ (-1 : ℝ))) := by ring
      _ ≤ x ^ (1 / 2 : ℝ) * (P0 * (64 * W2) * Real.log x ^ (-A) + 4 * (P0 * CK) * Real.log x ^ (-A)) := by
            apply mul_le_mul_of_nonneg_left (add_le_add hfin1 hfin2) (by positivity)
      _ = (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) * (P0 * (64 * W2 + 4 * CK)) := by ring
      _ ≤ (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) * max 1 (P0 * (64 * W2 + 4 * CK)) := by
            apply mul_le_mul_of_nonneg_left (le_max_right _ _)
            exact mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hL0.le _)
      _ = max 1 (P0 * (64 * W2 + 4 * CK)) * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by ring
  · have hSemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    rw [hSemp]
    simp only [Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hx0.le _)) (Real.rpow_nonneg hL0.le _)

/-- Glue, PROVED. The integrand is continuous in the height: every index is a positive
integer, so `(k : ℂ) ^ Thm4.half (-t)` is a nonvanishing continuous function of `t`,
and the index set is finite. -/
private theorem leaf_section4Block_mean_value_negative_large_lower_t_summand_continuous (s : Finset ℕ) (c : ℕ → ℂ)
    (hc : ∀ k ∈ s, k ≠ 0) (q : ℕ) (χ : DirichletCharacter ℂ q) :
    Continuous fun t : ℝ =>
      ‖∑ k ∈ s, c k * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖ := by
  refine Continuous.norm (continuous_finsetSum _ ?_)
  intro k hk
  have hk0 : (k : ℂ) ≠ 0 := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hc k hk
    exact_mod_cast hk'
  have hbase : Continuous fun z : ℂ => (k : ℂ) ^ z := continuous_const_cpow' hk0
  have hhalf : Continuous fun t : ℝ => Thm4.half (-t) := by
    unfold Thm4.half
    fun_prop
  have hden : Continuous fun t : ℝ => (k : ℂ) ^ Thm4.half (-t) := hbase.comp hhalf
  have hne : ∀ t : ℝ, (k : ℂ) ^ Thm4.half (-t) ≠ 0 := fun t =>
    Complex.cpow_ne_zero_iff.mpr (Or.inl hk0)
  exact continuous_const.div hden hne

/-- Glue, PROVED from the dyadic glue. Shell bounds at exponent `A + 1` give the bound at
exponent `A` for a set of heights in `[lo, hi]` with `1 ≤ lo` and `1 ≤ hi ≤ x`: the
number of shells is at most `logb 2 hi + 2 ≤ 4 log x`. -/
private theorem leaf_section4Block_mean_value_negative_large_lower_t_shells_to_set (g : ℝ → ℝ) (hg : ∀ t, 0 ≤ g t)
    (x lo hi C A : ℝ) (hx1 : 1 ≤ x) (hlog1 : 1 ≤ Real.log x) (hlo1 : 1 ≤ lo)
    (hhi1 : 1 ≤ hi) (hhix : hi ≤ x) (S : Finset ℝ) (hS : ∀ t ∈ S, lo ≤ t ∧ t ≤ hi)
    (hshell : ∀ T : ℝ, ∀ S' ⊆ S, (∀ t ∈ S', T / 2 ≤ t ∧ t ≤ T) →
      ∑ t ∈ S', g t ≤ C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-(A + 1))) :
    ∑ t ∈ S, g t ≤ 4 * |C| * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  have hlogpos : 0 < Real.log x := by linarith
  have hP : 0 ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-(A + 1)) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hlogpos.le _)
  have hK : ∀ T : ℝ, ∀ S' ⊆ S, (∀ t ∈ S', T / 2 ≤ t ∧ t ≤ T) →
      ∑ t ∈ S', g t ≤ |C| * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-(A + 1))) := by
    intro T S' hS' hT
    refine (hshell T S' hS' hT).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hP
  have hd := leaf_section4Block_mean_value_negative_large_lower_t_dyadic g hg hi (|C| * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-(A + 1)))) hhi1 S
    (fun t ht => ⟨hlo1.trans (hS t ht).1, (hS t ht).2⟩) hK
  have hlb : 0 ≤ Real.logb 2 hi := Real.logb_nonneg (by norm_num) hhi1
  have hlb2 : Real.logb 2 hi ≤ 2 * Real.log x := by
    unfold Real.logb
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlh : Real.log hi ≤ Real.log x := Real.log_le_log (by linarith) hhix
    have hlh0 : 0 ≤ Real.log hi := Real.log_nonneg hhi1
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hrp : Real.log x * Real.log x ^ (-(A + 1)) = Real.log x ^ (-A) := by
    rw [show -A = 1 + (-(A + 1)) by ring, Real.rpow_add hlogpos, Real.rpow_one]
  calc ∑ t ∈ S, g t ≤ (Real.logb 2 hi + 2) *
        (|C| * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-(A + 1)))) := hd
    _ ≤ (4 * Real.log x) * (|C| * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-(A + 1)))) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) hP)
    _ = 4 * |C| * x ^ (1 / 2 : ℝ) * (Real.log x * Real.log x ^ (-(A + 1))) := by ring
    _ = 4 * |C| * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by rw [hrp]

/-- The assembly, with no sorry. The parent statement binder for binder, from the leaves
above and never from the parent. The threshold is the leaf threshold capped at one half,
so that both ends of the height range are at least one. For each `x, q, χ` the
discretization glue gives a one separated set of heights in the range, the shell leaf
at `A + 1` bounds every shell of it, the dyadic glue adds the shells, and the constant
of the conclusion is `8 |C|`. -/
theorem leaf_section4Block_mean_value_negative_large_lower_t_split
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∀ m n : ℝ, 0 ≤ m → 0 ≤ n →
      max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775 →
      ∀ a b : ℝ → ℕ → ℝ,
        (∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B) →
        (∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B) →
        ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
            (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..
                (x ^ ((0.45 - 2 * ε / 3) / 2)),
              ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
                (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
                  (k : ℂ) ^ Thm4.half (-t)‖) ≤
            C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  obtain ⟨η, hη, H⟩ := leaf_section4Block_mean_value_negative_large_lower_t_well_spaced_shell h4 B hB
  refine ⟨min η (1 / 2), lt_min hη (by norm_num), ?_⟩
  intro ε hε hεη m n hm0 hn0 hreg a b ha hb A hA
  have hεη' : ε < η := hεη.trans_le (min_le_left _ _)
  have hε2 : ε < 1 / 2 := hεη.trans_le (min_le_right _ _)
  obtain ⟨C, X, hC⟩ := H ε hε hεη' m n hm0 hn0 hreg a b ha hb (A + 1) (by linarith)
  refine ⟨8 * |C|, max X (Real.exp 1), ?_⟩
  intro x hx q hq hlog χ
  have hxX : X ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at h
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hxe
  have hq' : (q : ℝ) ≤ Real.log x ^ (A + 1) :=
    hlog.trans (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith))
  have he0 : (0 : ℝ) ≤ (0.45 - 2 * ε / 3) / 2 := by linarith
  have he1 : (0.45 - 2 * ε / 3) / 2 ≤ 1 := by linarith
  have hhi1 : 1 ≤ x ^ ((0.45 - 2 * ε / 3) / 2) := Real.one_le_rpow hx1 he0
  have hhix : x ^ ((0.45 - 2 * ε / 3) / 2) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx1 he1).trans_eq (Real.rpow_one x)
  have hlo1 : 1 ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  obtain ⟨S, hS, hsp, hint⟩ := leaf_section4Block_mean_value_negative_large_lower_t_discretize
    (fun t : ℝ => ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖)
    (leaf_section4Block_mean_value_negative_large_lower_t_summand_continuous _ _ (fun k hk => by
      have hk1 := (Finset.mem_Ioc.mp hk).1
      omega) q χ)
    (fun t => norm_nonneg _) (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ ((0.45 - 2 * ε / 3) / 2))
  have hsum := leaf_section4Block_mean_value_negative_large_lower_t_shells_to_set
    (fun t : ℝ => ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖)
    (fun t => norm_nonneg _) x (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ ((0.45 - 2 * ε / 3) / 2)) C A hx1 hlog1 hlo1 hhi1 hhix S hS
    (fun T S' hS' hT => hC x hxX q hq hq' χ T S'
      (fun t ht => ⟨(hS t (hS' ht)).1, (hS t (hS' ht)).2, (hT t ht).1, (hT t ht).2⟩)
      (fun t ht u hu htu => hsp t (hS' ht) u (hS' hu) htu))
  calc (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ ((0.45 - 2 * ε / 3) / 2)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (-t)‖)
      ≤ 2 * ∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half (-t)‖ := hint
    _ ≤ 2 * (4 * |C| * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 8 * |C| * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.Decomp528a
