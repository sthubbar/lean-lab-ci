/-
Split of `leaf_section4Block_positive_large_mean_square_n_high_small` in
LeanLab.BHP1997.SPLIT_LEAF_section4Block_mean_value_positive_large_n_high.

The sealed statement is the continuous squared-norm mean-square bound for the tapered block
at positive height, in the region where the second exponent is at least 0.225 and the first
exponent is at least 0.225, with 0 < epsilon < 27/40. The split follows the two steps of the
block mean-value argument. First, a pure real-variable discretization bounds the integral of
the square of a continuous function by the sum of its squared values over two finite one
separated subsets of the height range. Second, the mean value bound on a finite well spaced
set of heights in the stated range. The assembly takes the two sets from the first step and
applies the second step to each.

Each leaf is strictly easier than the sealed statement: the first mentions no block,
character or coefficient and is elementary analysis, and the second replaces the continuous
integral by a finite well spaced sum while keeping the same height range. Both are
non-vacuous, being met by the zero coefficient families, and the hypotheses are consistent.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_LEAF_section4Block_mean_value_positive_large_n_high

namespace LeanLab.BHP1997.Decomp528a

open Classical Filter DecompC165b Decomp312c
open scoped BigOperators

/-- LEAF 1 of 2. Step: the passage from the continuous squared-norm integral to well spaced
sums. For a continuous real function `f` and any real endpoints `a`, `b`, there are two
finite one separated subsets of the closed range between `a` and `b` whose squared values
sum to at least the integral of `f^2` over the range. When `b < a` both sets may be empty
because the oriented integral is nonpositive, and the inequality is elementary unit
subinterval maximization on each side of the range. -/
theorem leaf_section4Block_integral_sq_le_two_wellspaced_sums (f : ℝ → ℝ) (hf : Continuous f)
    (a b : ℝ) :
    ∃ S₁ S₂ : Finset ℝ,
      (∀ t ∈ S₁, a ≤ t ∧ t ≤ b) ∧ (∀ t ∈ S₂, a ≤ t ∧ t ≤ b) ∧
      (∀ s ∈ S₁, ∀ t ∈ S₁, s ≠ t → 1 ≤ |s - t|) ∧
      (∀ s ∈ S₂, ∀ t ∈ S₂, s ≠ t → 1 ≤ |s - t|) ∧
      (∫ t in a..b, f t ^ 2) ≤ ∑ t ∈ S₁, f t ^ 2 + ∑ t ∈ S₂, f t ^ 2 := by
  rcases le_total a b with hab | hba
  · -- `a ≤ b`: split `[a, b]` into unit intervals, take a maximiser of `f ^ 2` on each,
    -- and colour the maximisers by the parity of the interval index. Same-parity points are
    -- at distance at least one, and every interval has length at most one.
    let N : ℕ := ⌈b - a⌉₊
    let p : ℕ → ℝ := fun k => min (a + (k : ℝ)) b
    have hpsucc : ∀ k : ℕ, p (k + 1) = min (a + (k : ℝ) + 1) b := by
      intro k
      show min (a + ((k + 1 : ℕ) : ℝ)) b = min (a + (k : ℝ) + 1) b
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
    have hp0 : p 0 = a := by
      show min (a + ((0 : ℕ) : ℝ)) b = a
      rw [Nat.cast_zero, add_zero]
      exact min_eq_left hab
    have hceil : (b - a) ≤ (N : ℝ) := by
      show b - a ≤ ((⌈b - a⌉₊ : ℕ) : ℝ)
      exact Nat.le_ceil _
    have hNlt : (N : ℝ) < b - a + 1 := Nat.ceil_lt_add_one (by linarith)
    have hpN : p N = b := by
      show min (a + ((N : ℕ) : ℝ)) b = b
      exact min_eq_right (by linarith)
    have hpk0 : ∀ k : ℕ, p k ≤ p (k + 1) := by
      intro k
      rw [hpsucc]
      exact min_le_min (by have h : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k; linarith) le_rfl
    have hpmono : Monotone p := by
      intro i j hij
      unfold p
      have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      exact min_le_min (by linarith) le_rfl
    have hpk_lo : ∀ k : ℕ, a ≤ p k := by
      intro k
      show a ≤ min (a + (k : ℝ)) b
      exact le_min (by have h : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k; linarith) hab
    have hpk_hi : ∀ k : ℕ, p k ≤ b := fun k => min_le_right _ _
    have hlt : ∀ k ∈ Finset.range N, a + (k : ℝ) ≤ b := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h2 : k + 1 ≤ N := by omega
      have h2' : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h2
      have h3 : (N : ℝ) ≤ b - a + 1 := le_of_lt hNlt
      linarith
    have hpk_eq : ∀ k ∈ Finset.range N, p k = a + (k : ℝ) := by
      intro k hk
      show min (a + (k : ℝ)) b = a + (k : ℝ)
      exact min_eq_left (hlt k hk)
    have hlen : ∀ k : ℕ, p (k + 1) - p k ≤ 1 := by
      intro k
      rw [hpsucc]
      show min (a + (k : ℝ) + 1) b - min (a + (k : ℝ)) b ≤ 1
      by_cases h : a + (k : ℝ) ≤ b
      · rw [min_eq_left h]
        have h1 : min (a + (k : ℝ) + 1) b ≤ a + (k : ℝ) + 1 := min_le_left _ _
        linarith
      · push Not at h
        have h2 : min (a + (k : ℝ) + 1) b ≤ b := min_le_right _ _
        have h3 : min (a + (k : ℝ)) b = b := min_eq_right (le_of_lt h)
        linarith
    have hex : ∀ k : ℕ, ∃ t : ℝ, t ∈ Set.Icc (p k) (p (k + 1)) ∧
        ∀ s ∈ Set.Icc (p k) (p (k + 1)), f s ^ 2 ≤ f t ^ 2 := by
      intro k
      have hne : (Set.Icc (p k) (p (k + 1))).Nonempty :=
        ⟨p k, Set.left_mem_Icc.mpr (hpk0 k)⟩
      obtain ⟨t, htmem, hmax⟩ :=
        isCompact_Icc.exists_isMaxOn hne (hf.pow 2).continuousOn
      exact ⟨t, htmem, fun s hs => hmax hs⟩
    choose t ht using hex
    have htmem : ∀ k : ℕ, t k ∈ Set.Icc (p k) (p (k + 1)) := fun k => (ht k).1
    have htmax : ∀ k : ℕ, ∀ s ∈ Set.Icc (p k) (p (k + 1)), f s ^ 2 ≤ f (t k) ^ 2 :=
      fun k => (ht k).2
    have hadj : ∀ k < N, IntervalIntegrable (fun s => f s ^ 2) MeasureTheory.volume (p k) (p (k + 1)) :=
      fun k _ => (hf.pow 2).intervalIntegrable _ _
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := fun s => f s ^ 2) hadj
    rw [hp0, hpN] at hsum
    have hbound : ∀ k ∈ Finset.range N, ∫ s in p k..p (k + 1), f s ^ 2 ≤ f (t k) ^ 2 := by
      intro k hk
      have hle1 : p (k + 1) - p k ≤ 1 := hlen k
      have hle0 : (0:ℝ) ≤ f (t k) ^ 2 := sq_nonneg _
      have hmono_le : ∀ x ∈ Set.Icc (p k) (p (k + 1)), f x ^ 2 ≤ (fun _ => f (t k) ^ 2) x :=
        fun x hx => htmax k x hx
      have h1 := intervalIntegral.integral_mono_on (hpk0 k)
        ((hf.pow 2).intervalIntegrable _ _)
        (intervalIntegrable_const (c := f (t k) ^ 2) (μ := MeasureTheory.volume)) hmono_le
      calc ∫ s in p k..p (k + 1), f s ^ 2 ≤ ∫ _s in p k..p (k + 1), f (t k) ^ 2 := h1
        _ = (p (k + 1) - p k) * f (t k) ^ 2 := by
            rw [intervalIntegral.integral_const]
            simp [smul_eq_mul]
        _ ≤ 1 * f (t k) ^ 2 := mul_le_mul_of_nonneg_right hle1 hle0
        _ = f (t k) ^ 2 := one_mul _
    have htot : ∫ s in a..b, f s ^ 2 ≤ ∑ k ∈ Finset.range N, f (t k) ^ 2 := by
      rw [← hsum]
      exact Finset.sum_le_sum hbound
    have ht_lo : ∀ k ∈ Finset.range N, a + (k : ℝ) ≤ t k := by
      intro k hk
      have h1 := (htmem k).1
      rw [hpk_eq k hk] at h1
      exact h1
    have ht_hi : ∀ k : ℕ, t k ≤ a + (k : ℝ) + 1 := by
      intro k
      have h1 := (htmem k).2
      refine h1.trans ?_
      rw [hpsucc]
      exact min_le_left _ _
    have hsep : ∀ k j : ℕ, k < j → j < N → (Even k ↔ Even j) ∨ (¬ Even k ∧ ¬ Even j) →
        1 ≤ t j - t k := by
      intro k j hkj hjN hpar
      have hjk2 : k + 2 ≤ j := by
        rcases hpar with h | h
        · rcases Nat.even_or_odd k with hk | hk
          · have hj := h.mp hk
            obtain ⟨c, hc⟩ := hk
            obtain ⟨d, hd⟩ := hj
            omega
          · have hkne : ¬ Even k := Nat.not_even_iff_odd.mpr hk
            have hje : ¬ Even j := fun hje => hkne (h.mpr hje)
            rw [Nat.not_even_iff_odd] at hje
            obtain ⟨c, hc⟩ := hk
            obtain ⟨d, hd⟩ := hje
            omega
        · obtain ⟨hne, hje⟩ := h
          rw [Nat.not_even_iff_odd] at hne hje
          obtain ⟨c, hc⟩ := hne
          obtain ⟨d, hd⟩ := hje
          omega
      have h1 : a + (j : ℝ) ≤ t j := ht_lo j (Finset.mem_range.mpr hjN)
      have h2 : t k ≤ a + (k : ℝ) + 1 := ht_hi k
      have h3 : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hjk2
      linarith
    classical
    let E := (Finset.range N).filter (fun k => Even k)
    let O := (Finset.range N).filter (fun k => ¬ Even k)
    have hEmem : ∀ k, k ∈ E ↔ k ∈ Finset.range N ∧ Even k :=
      fun k => Finset.mem_filter
    have hOmem : ∀ k, k ∈ O ↔ k ∈ Finset.range N ∧ ¬ Even k :=
      fun k => Finset.mem_filter
    have hEcon : ∀ k ∈ E, ∀ j ∈ E, t k = t j → k = j := by
      intro k hk j hj hta
      by_contra hne
      obtain ⟨hkN, hkE⟩ := Finset.mem_filter.mp hk
      obtain ⟨hjN, hjE⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_range] at hkN hjN
      rcases lt_or_gt_of_ne hne with h | h
      · have h2 := hsep k j h hjN (Or.inl ⟨fun _ => hjE, fun _ => hkE⟩)
        linarith
      · have h2 := hsep j k h hkN (Or.inl ⟨fun _ => hkE, fun _ => hjE⟩)
        linarith
    have hOcon : ∀ k ∈ O, ∀ j ∈ O, t k = t j → k = j := by
      intro k hk j hj hta
      by_contra hne
      obtain ⟨hkN, hkE⟩ := Finset.mem_filter.mp hk
      obtain ⟨hjN, hjE⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_range] at hkN hjN
      rcases lt_or_gt_of_ne hne with h | h
      · have h2 := hsep k j h hjN (Or.inr ⟨hkE, hjE⟩)
        linarith
      · have h2 := hsep j k h hkN (Or.inr ⟨hjE, hkE⟩)
        linarith
    have hsumE : ∑ s ∈ E.image t, f s ^ 2 = ∑ k ∈ E, f (t k) ^ 2 :=
      Finset.sum_image (fun k hk j hj hta => hEcon k hk j hj hta)
    have hsumO : ∑ s ∈ O.image t, f s ^ 2 = ∑ k ∈ O, f (t k) ^ 2 :=
      Finset.sum_image (fun k hk j hj hta => hOcon k hk j hj hta)
    have hsplit : ∑ k ∈ Finset.range N, f (t k) ^ 2 =
        ∑ k ∈ E, f (t k) ^ 2 + ∑ k ∈ O, f (t k) ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k => Even k)
        (fun k => f (t k) ^ 2)).symm
    refine ⟨E.image t, O.image t, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hkN, _⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hkN
      obtain ⟨hpkt, htp⟩ := htmem k
      exact ⟨(hpk_lo k).trans hpkt, htp.trans (hpk_hi (k + 1))⟩
    · intro s hs
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hkN, _⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hkN
      obtain ⟨hpkt, htp⟩ := htmem k
      exact ⟨(hpk_lo k).trans hpkt, htp.trans (hpk_hi (k + 1))⟩
    · intro s hs t' ht' hst
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht'
      obtain ⟨hkN, hkE⟩ := Finset.mem_filter.mp hk
      obtain ⟨hjN, hjE⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_range] at hkN hjN
      by_cases hkk : k = j
      · subst hkk; exact absurd rfl hst
      · rcases lt_or_gt_of_ne hkk with h | h
        · have h2 := hsep k j h hjN (Or.inl ⟨fun _ => hjE, fun _ => hkE⟩)
          have hneg : t k - t j ≤ 0 := by linarith
          rw [abs_of_nonpos hneg]
          linarith
        · have h2 := hsep j k h hkN (Or.inl ⟨fun _ => hkE, fun _ => hjE⟩)
          have hnn : 0 ≤ t k - t j := by linarith
          rw [abs_of_nonneg hnn]
          linarith
    · intro s hs t' ht' hst
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht'
      obtain ⟨hkN, hkE⟩ := Finset.mem_filter.mp hk
      obtain ⟨hjN, hjE⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_range] at hkN hjN
      by_cases hkk : k = j
      · subst hkk; exact absurd rfl hst
      · rcases lt_or_gt_of_ne hkk with h | h
        · have h2 := hsep k j h hjN (Or.inr ⟨hkE, hjE⟩)
          have hneg : t k - t j ≤ 0 := by linarith
          rw [abs_of_nonpos hneg]
          linarith
        · have h2 := hsep j k h hkN (Or.inr ⟨hjE, hkE⟩)
          have hnn : 0 ≤ t k - t j := by linarith
          rw [abs_of_nonneg hnn]
          linarith
    · calc ∫ t in a..b, f t ^ 2 ≤ ∑ k ∈ Finset.range N, f (t k) ^ 2 := htot
        _ = ∑ k ∈ E, f (t k) ^ 2 + ∑ k ∈ O, f (t k) ^ 2 := hsplit
        _ = ∑ s ∈ E.image t, f s ^ 2 + ∑ s ∈ O.image t, f s ^ 2 := by rw [hsumE, hsumO]
  · rcases eq_or_lt_of_le hba with heq | hlt
    · -- `a = b`: the integral is zero; take both sets empty.
      subst heq
      refine ⟨∅, ∅, by simp, by simp, by simp, by simp, ?_⟩
      simp
    · -- `b < a`: the oriented integral is nonpositive; take both sets empty.
      refine ⟨∅, ∅, by simp, by simp, by simp, by simp, ?_⟩
      have h1 : 0 ≤ ∫ t in b..a, f t ^ 2 :=
        intervalIntegral.integral_nonneg (le_of_lt hlt) (fun u _ => sq_nonneg _)
      rw [intervalIntegral.integral_symm] at h1
      have h2 : ∫ t in a..b, f t ^ 2 ≤ 0 := neg_nonneg.mp h1
      simpa using h2

/-- LEAF 2 of 2. Step: the well spaced mean value for the block over the stated height
range in the high second-exponent region. For every finite set `S` of heights between
`exp (log x ^ (1/3))` and `x ^ (0.45 - 2 ε / 3)` whose distinct points are at distance at
least one, the sum over `S` of the squared norm of the twisted block polynomial at
`1/2 + i t` is at most the square of `C x^(1/4) (log x)^(-A)`, uniformly in `S`, in
`q ≤ (log x)^A` and in the character. Non-vacuous: the empty set and the zero coefficient
families meet the conclusion, and the range is nonempty eventually. -/
theorem leaf_section4Block_wellspaced_positive_large_n_high_small_l2
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (m n : ℝ) (hm0 : 0 ≤ m) (hn0 : 0 ≤ n)
    (hreg : max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775)
    (hn225 : 0.225 ≤ n)
    (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hεsmall : ε < 27 / 40) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        ∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t‖ ^ 2 ≤
        (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
  sorry

/-- The assembly, with no sorry beyond the two leaves above. The sealed statement is proved
by applying the discretization leaf to the norm of the block polynomial, using the proved
continuity of the twisted polynomial in the height, and then applying the well spaced leaf
to the two finite sets; the constant doubles. -/
theorem leaf_section4Block_positive_large_mean_square_n_high_small_split
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (m n : ℝ) (hm0 : 0 ≤ m) (hn0 : 0 ≤ n)
    (hreg : max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775)
    (hn225 : 0.225 ≤ n)
    (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hεsmall : ε < 27 / 40) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t‖ ^ 2) ≤
        (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
  obtain ⟨C, X, hC, H⟩ :=
    leaf_section4Block_wellspaced_positive_large_n_high_small_l2
      h4 B hB ε A hε hA m n hm0 hn0 hreg hn225 a b ha hb hεsmall
  refine ⟨2 * C, X, mul_nonneg (by norm_num) hC, ?_⟩
  intro x hx q hq hlog χ
  let f : ℝ → ℝ := fun t =>
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
        (k : ℂ) ^ Thm4.half t‖
  have hcont : Continuous f := by
    simpa only [f, one_mul] using
      Decomp312aSupplyAdd.integrand_continuous (section4Block ε m n a b) x 1 χ
  obtain ⟨S₁, S₂, hS₁, hS₂, hw₁, hw₂, hint⟩ :=
    leaf_section4Block_integral_sq_le_two_wellspaced_sums f hcont
      (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (0.45 - 2 * ε / 3))
  have hb₁ := H x hx q hq hlog χ S₁ hS₁ hw₁
  have hb₂ := H x hx q hq hlog χ S₂ hS₂ hw₂
  have hstep : (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖ ^ 2) ≤
      (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 +
        (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
    simpa only [f] using hint.trans (add_le_add hb₁ hb₂)
  have hsq : ((C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 +
        (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2) ≤
      ((2 * C) * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
    have hnonneg : 0 ≤ (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := sq_nonneg _
    have heq : ((2 * C) * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 =
        4 * (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by ring
    rw [heq]
    linarith
  exact hstep.trans hsq

end LeanLab.BHP1997.Decomp528a
